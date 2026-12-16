/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Branch  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.Lists
public import Computational.Proofs.WordRAM.Compile.Templates.Tables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListAppend  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-! # DSL → word-RAM expression compiler (`compileExpr`, `ExtCode`, `ExtOK`, `compileExpr_ok`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ExprCompile

open _root_.MainSecurity (RAMMacros RAMProgram RAMInstr RAMCond)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open RamLib.Spec (BlockAt BlockAt.left BlockAt.right BlockAt.singleton)
open Interface (numRegs Slots)
open Spec (ExprOK)
open Templates.Scalar (r2 r3 binFin unFin constFin boxFin projFin copyFin varSlot addOp subOp
  mulKOp divKOp modKOp ltOp eqOp notOp andOp ExprOK_add ExprOK_sub ExprOK_and ExprOK_lt ExprOK_eqN
  ExprOK_mulK ExprOK_divK ExprOK_modK ExprOK_not ExprOK_unit ExprOK_none ExprOK_bool ExprOK_nat
  ExprOK_var ExprOK_fst ExprOK_snd ExprOK_pair ExprOK_inl ExprOK_inr ExprOK_some copyFin_length)
open Templates.Lists (lenTail nilCode takeTail consTail len_ok nil_ok take_ok cons_ok)
open Templates.Tables (tconstTail tgetTail tconst_ok tget_ok tgetTail_length tsetTail tset_ok
  tsetTail_length)
open Templates.ListAppend (appendLTail appendL_ok appendLTail_length)
open Templates.Branch (iteHead sumHead payloadCopy iteHead_length sumHead_length payloadCopy_length
  ExprOK_ite ExprOK_letE ExprOK_caseOpt ExprOK_caseSum caseOptArm caseSumArm)

variable {S : Sig}

abbrev Gen : Type := Slots → Nat → Nat → List (RAMInstr numRegs)

@[expose] def GenOK {O : Ops S} (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (X : Env Γ → Nat)
    (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * e.cost + X ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ExprOK w M enc p o len e offs dst room time

structure ExtCode (O : Ops S) where
  findB : Nat → Gen → Nat → Gen → Nat → Gen
  findBLen : Nat → Nat → Nat → Nat
  findBReq : Nat → Nat → Nat → Nat
  anyB : Nat → Gen → Nat → Gen → Nat → Gen
  anyBLen : Nat → Nat → Nat → Nat
  anyBReq : Nat → Nat → Nat → Nat
  mapB : Nat → Gen → Nat → Gen → Nat → Gen
  mapBLen : Nat → Nat → Nat → Nat
  mapBReq : Nat → Nat → Nat → Nat
  foldrB : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  foldrBLen : Nat → Nat → Nat → Nat → Nat
  foldrBReq : Nat → Nat → Nat → Nat → Nat
  op : O.Op → Gen → Nat → Gen
  opLen : O.Op → Nat → Nat
  opReq : O.Op → Nat → Nat
  opX : (o : O.Op) → (O.dom o).denote → Nat

@[expose] def loopX {α : Type} (K : Nat) (xs : List α) (f : α → Nat) : Nat := ((xs.take K).map f).sum

@[expose] def foldrX {α β : Type} (f : α → β → β) (g : α → β → Nat) : List α → β → Nat
  | [], _ => 0
  | x :: xs, z => g x (xs.foldr f z) + foldrX f g xs z

structure ExtOK {O : Ops S} (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) (E : ExtCode O) : Prop where
  findB_ok : ∀ {Γ t} (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    gl ll rl Xl gq lq rq Xq,
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gq lq rq Xq q →
    GenOK w M enc B (E.findB K gl ll gq lq) (E.findBLen K ll lq) (E.findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q)
  anyB_ok : ∀ {Γ t} (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    gl ll rl Xl gq lq rq Xq,
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gq lq rq Xq q →
    GenOK w M enc B (E.anyB K gl ll gq lq) (E.anyBLen K ll lq) (E.anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)
  mapB_ok : ∀ {Γ t u} (K : Nat) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u)
    gl ll rl Xl gf lf rf Xf,
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gf lf rf Xf f →
    GenOK w M enc B (E.mapB K gl ll gf lf) (E.mapBLen K ll lf) (E.mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f)
  foldrB_ok : ∀ {Γ t u} (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
    (f : Expr O (t :: u :: Γ) u) gl ll rl Xl gz lz rz Xz gf lf rf Xf,
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gz lz rz Xz z →
    GenOK w M enc B gf lf rf Xf f →
    GenOK w M enc B (E.foldrB K gl ll gz lz gf lf) (E.foldrBLen K ll lz lf) (E.foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f)
  op_ok : ∀ {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) ga la ra Xa,
    GenOK w M enc B ga la ra Xa a →
    GenOK w M enc B (E.op o ga la) (E.opLen o la) (E.opReq o ra)
      (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (Expr.op o a)

section Compiler

variable {O : Ops S}

@[expose] def exprLen (E : ExtCode O) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .nil => 11
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => exprLen E a + exprLen E b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => exprLen E a + 8
  | _, _, .lt a b => exprLen E a + exprLen E b + 11
  | _, _, .eqN a b => exprLen E a + exprLen E b + 15
  | _, _, .ite c a b => exprLen E c + 4 + (exprLen E b + 2 + exprLen E a)
  | _, _, .pair a b => exprLen E a + exprLen E b + 18
  | _, _, .fst a | _, _, .snd a => exprLen E a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => exprLen E a + 16
  | _, _, .caseOpt e n s => exprLen E e + 4 + (exprLen E n + 2 + (9 + exprLen E s + 6))
  | _, _, .caseSum e l r => exprLen E e + 7 + ((9 + exprLen E l + 6) + 2 + (9 + exprLen E r + 6))
  | _, _, .letE x b => exprLen E x + exprLen E b + 6
  | _, _, .op o a => E.opLen o (exprLen E a)
  | _, _, .cons x l => exprLen E x + exprLen E l + 28
  | _, _, .len l => exprLen E l + 5
  | _, _, .take n l => exprLen E n + exprLen E l + 19
  | _, _, .appendL _ a b => exprLen E a + exprLen E b + 37
  | _, _, .findB K l q => E.findBLen K (exprLen E l) (exprLen E q)
  | _, _, .anyB K l q => E.anyBLen K (exprLen E l) (exprLen E q)
  | _, _, .mapB K l f => E.mapBLen K (exprLen E l) (exprLen E f)
  | _, _, .foldrB K l z f => E.foldrBLen K (exprLen E l) (exprLen E z) (exprLen E f)
  | _, _, .tconst a => exprLen E a + 13
  | _, _, .tget m i => exprLen E m + exprLen E i + 26
  | _, _, .tset m i a => exprLen E m + exprLen E i + exprLen E a + 52

@[expose] def exprReq (E : ExtCode O) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .appendL _ a b | _, _, .tget a b =>
      max 3 (max (exprReq E a + 1) (exprReq E b + 2))
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .tconst a =>
      max 2 (exprReq E a + 1)
  | _, _, .ite c a b => max 2 (max (exprReq E c + 1) (max (exprReq E a) (exprReq E b)))
  | _, _, .caseOpt e n s => max 4 (max (exprReq E e + 1) (max (exprReq E n) (exprReq E s + 3)))
  | _, _, .caseSum e l r => max 4 (max (exprReq E e + 1) (max (exprReq E l + 3) (exprReq E r + 3)))
  | _, _, .op o a => E.opReq o (exprReq E a)
  | _, _, .len l => max 1 (exprReq E l)
  | _, _, .take n l => max 2 (max (exprReq E n) (exprReq E l + 1))
  | _, _, .findB K l q => E.findBReq K (exprReq E l) (exprReq E q)
  | _, _, .anyB K l q => E.anyBReq K (exprReq E l) (exprReq E q)
  | _, _, .mapB K l f => E.mapBReq K (exprReq E l) (exprReq E f)
  | _, _, .foldrB K l z f => E.foldrBReq K (exprReq E l) (exprReq E z) (exprReq E f)
  | _, _, .tset m i a => max 4 (max (exprReq E m + 1) (max (exprReq E i + 2) (exprReq E a + 3)))

@[expose] def exprExtra (E : ExtCode O) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Nat
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => 0
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => exprExtra E a ρ + exprExtra E b ρ
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprExtra E a ρ
  | _, _, .ite c a b, ρ => exprExtra E c ρ + max (exprExtra E a ρ) (exprExtra E b ρ)
  | _, _, .caseOpt e n s, ρ =>
      exprExtra E e ρ + Option.elim (e.eval ρ) (exprExtra E n ρ) (fun v => exprExtra E s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => exprExtra E e ρ +
      Sum.elim (fun a => exprExtra E l (.cons a ρ)) (fun b => exprExtra E r (.cons b ρ)) (e.eval ρ)
  | _, _, .letE x b, ρ => exprExtra E x ρ + exprExtra E b (.cons (x.eval ρ) ρ)
  | _, _, .op o a, ρ => exprExtra E a ρ + E.opX o (a.eval ρ)
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exprExtra E q (.cons x ρ))
  | _, _, .foldrB K l z f, ρ => exprExtra E l ρ + exprExtra E z ρ +
      foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprExtra E f (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)
  | _, _, .tset m i a, ρ => exprExtra E m ρ + exprExtra E i ρ + exprExtra E a ρ

@[expose] def codeTern (ga gb gc : Gen) (la lb lc : Nat)
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) : Gen := fun offs dst o =>
  ga offs (dst + 1) o ++ gb offs (dst + 2) (o + la) ++ gc offs (dst + 3) (o + la + lb) ++
    fin offs dst (o + la + lb + lc)

@[expose] def codeBin (ga gb : Gen) (la lb : Nat)
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) : Gen := fun offs dst o =>
  ga offs (dst + 1) o ++ gb offs (dst + 2) (o + la) ++ fin offs dst (o + la + lb)

@[expose] def codeUn (ga : Gen) (la : Nat)
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) : Gen := fun offs dst o =>
  ga offs (dst + 1) o ++ fin offs dst (o + la)

@[expose] def codeIte (gc ga gb : Gen) (lc la lb : Nat) : Gen := fun offs dst o =>
  gc offs (dst + 1) o ++ iteHead dst ++ [.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)] ++
    gb offs dst (o + (lc + 4) + 1) ++ [.jump (o + (lc + 4) + (lb + 2 + la))] ++
    ga offs dst (o + (lc + 4) + lb + 2)

@[expose] def codeLet (gx gb : Gen) (lx _lb : Nat) : Gen := fun offs dst o =>
  gx offs (dst + 1) o ++ gb ((dst + 1) :: offs) (dst + 2) (o + lx) ++ copyFin (dst + 2) dst

@[expose] def codeCaseOpt (ge gn gs : Gen) (le ln ls : Nat) : Gen := fun offs dst o =>
  ge offs (dst + 1) o ++ iteHead dst ++ [.branch (.lt r3 r2) (o + (le + 4) + ln + 2)] ++
    gn offs dst (o + (le + 4) + 1) ++ [.jump (o + (le + 4) + (ln + 2 + (9 + ls + 6)))] ++
    payloadCopy dst 0 2 ++ gs ((dst + 2) :: offs) (dst + 3) (o + (le + 4) + ln + 2 + 9) ++
    copyFin (dst + 3) dst

@[expose] def codeCaseSum (ge gl gr : Gen) (le ll lr : Nat) : Gen := fun offs dst o =>
  ge offs (dst + 1) o ++ sumHead dst ++ [.branch (.lt r3 r2) (o + (le + 7) + (9 + ll + 6) + 2)] ++
    payloadCopy dst 1 2 ++ gl ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + 1 + 9) ++
    copyFin (dst + 3) dst ++ [.jump (o + (le + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))] ++
    payloadCopy dst 1 2 ++ gr ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9) ++
    copyFin (dst + 3) dst

@[expose] def compileExpr (w : Nat) (E : ExtCode O) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Gen
  | _, _, .var v => fun offs dst _ => copyFin (varSlot offs v) dst
  | _, _, .unit | _, _, .none => fun _ dst _ => constFin 0 dst
  | _, _, .bool b => fun _ dst _ => constFin (if b then 1 else 0) dst
  | _, _, .nat n => fun _ dst _ => constFin n dst
  | _, _, .add a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst _ => binFin (addOp w) dst)
  | _, _, .sub a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst _ => binFin (subOp w) dst)
  | _, _, .mulK k a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => unFin (mulKOp w k) dst)
  | _, _, .divK k a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => unFin (divKOp w k) dst)
  | _, _, .modK k a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => unFin (modKOp w k) dst)
  | _, _, .lt a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst _ => binFin (ltOp w) dst)
  | _, _, .eqN a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst _ => binFin (eqOp w) dst)
  | _, _, .not a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => unFin (notOp w) dst)
  | _, _, .and a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst _ => binFin (andOp w) dst)
  | _, _, .ite c a b => codeIte (compileExpr w E c) (compileExpr w E a) (compileExpr w E b) (exprLen E c) (exprLen E a) (exprLen E b)
  | _, _, .pair a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst _ => boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst)
  | _, _, .fst a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => projFin 0 dst)
  | _, _, .snd a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => projFin 1 dst)
  | _, _, .inl a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => boxFin (.const 0) (.slot (dst + 1)) dst)
  | _, _, .inr a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => boxFin (.const 1) (.slot (dst + 1)) dst)
  | _, _, .some a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => boxFin (.slot (dst + 1)) (.const 0) dst)
  | _, _, .caseOpt e n s => codeCaseOpt (compileExpr w E e) (compileExpr w E n) (compileExpr w E s) (exprLen E e) (exprLen E n) (exprLen E s)
  | _, _, .caseSum e l r => codeCaseSum (compileExpr w E e) (compileExpr w E l) (compileExpr w E r) (exprLen E e) (exprLen E l) (exprLen E r)
  | _, _, .letE x b => codeLet (compileExpr w E x) (compileExpr w E b) (exprLen E x) (exprLen E b)
  | _, _, .op o a => E.op o (compileExpr w E a) (exprLen E a)
  | _, _, .nil => fun _ dst _ => nilCode dst
  | _, _, .cons x l => codeBin (compileExpr w E x) (compileExpr w E l) (exprLen E x) (exprLen E l) (fun _ dst _ => consTail dst)
  | _, _, .len l => fun offs dst o => compileExpr w E l offs dst o ++ lenTail dst
  | _, _, .take n l => fun offs dst o => compileExpr w E n offs dst o ++ compileExpr w E l offs (dst + 1) (o + exprLen E n) ++ takeTail dst
  | _, _, .appendL K a b => codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) (fun _ dst o => appendLTail K dst o)
  | _, _, .findB K l q => E.findB K (compileExpr w E l) (exprLen E l) (compileExpr w E q) (exprLen E q)
  | _, _, .anyB K l q => E.anyB K (compileExpr w E l) (exprLen E l) (compileExpr w E q) (exprLen E q)
  | _, _, .mapB K l f => E.mapB K (compileExpr w E l) (exprLen E l) (compileExpr w E f) (exprLen E f)
  | _, _, .foldrB K l z f => E.foldrB K (compileExpr w E l) (exprLen E l) (compileExpr w E z) (exprLen E z) (compileExpr w E f) (exprLen E f)
  | _, _, .tconst a => codeUn (compileExpr w E a) (exprLen E a) (fun _ dst _ => tconstTail dst)
  | _, _, .tget m i => codeBin (compileExpr w E m) (compileExpr w E i) (exprLen E m) (exprLen E i) (fun _ dst o => tgetTail w dst o)
  | _, _, .tset m i a => codeTern (compileExpr w E m) (compileExpr w E i) (compileExpr w E a) (exprLen E m) (exprLen E i) (exprLen E a) (fun _ dst o => tsetTail w dst o)

end Compiler

section Generic

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {B : Nat} {Γ : List (Ty S)}

theorem blockAt_cast {p : RAMProgram numRegs} {o : Nat} (o' : Nat) {blk : List (RAMInstr numRegs)}
    (h : BlockAt p o blk) (he : o = o') : BlockAt p o' blk := he ▸ h

theorem bits_pos (n : Nat) : 1 ≤ bits n := by unfold bits; omega

theorem gen_leaf {t : Ty S} (e : Expr O Γ t) (fin : Slots → Nat → List (RAMInstr numRegs))
    (k tk : Nat) (hk : tk ≤ B * e.cost) (hlen : ∀ offs dst, (fin offs dst).length = k)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o, 1 ≤ room → BlockAt p o (fin offs dst) →
      ExprOK w M enc p o k e offs dst room (fun _ => tk)) :
    GenOK w M enc B (fun offs dst _ => fin offs dst) k 1 (fun _ => 0) e :=
  ⟨fun _ _ _ => hlen _ _, fun _ => tk, fun _ => hk, fun p offs dst room o hr hb => hok p offs dst room o hr hb⟩

theorem gen_tset {t : Ty S} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) (a : Expr O Γ t)
    {gm gi ga : Gen} {lm li la rm ri ra : Nat} {Xm Xi Xa : Env Γ → Nat}
    (hM : GenOK w M enc B gm lm rm Xm m) (hI : GenOK w M enc B gi li ri Xi i)
    (hA : GenOK w M enc B ga la ra Xa a)
    (hcost : B * m.cost + B * i.cost + B * a.cost + (23 * w + 30) ≤ B * (Expr.tset m i a).cost) :
    GenOK w M enc B (codeTern gm gi ga lm li la (fun _ dst o => tsetTail w dst o))
      (lm + li + la + 52) (max 4 (max (rm + 1) (max (ri + 2) (ra + 3))))
      (fun ρ => Xm ρ + Xi ρ + Xa ρ) (Expr.tset m i a) := by
  obtain ⟨hlM, tM, hbM, okM⟩ := hM; obtain ⟨hlI, tI, hbI, okI⟩ := hI; obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst o => by simp [codeTern, hlM, hlI, hlA, tsetTail_length]; try omega,
    fun ρ => tM ρ + tI ρ + tA ρ + (23 * w + 30),
    fun ρ => by have := hbM ρ; have := hbI ρ; have := hbA ρ; beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeTern] at hblk
  exact tset_ok (by omega)
    (okM p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (okI p offs (dst + 2) (room - 2) (o + lm) (by omega) (by blk_get hblk))
    (okA p offs (dst + 3) (room - 3) (o + lm + li) (by omega) (by blk_get hblk)) (by blk_get hblk)

theorem gen_bin {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat} (fin : Slots → Nat → Nat → List (RAMInstr numRegs))
    (k tk : Nat) (hA : GenOK w M enc B ga la ra Xa a) (hB : GenOK w M enc B gb lb rb Xb b)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : B * a.cost + B * b.cost + tk ≤ B * e.cost)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA tB, 3 ≤ room →
      ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA →
      ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      ExprOK w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk)) :
    GenOK w M enc B (codeBin ga gb la lb fin) (la + lb + k) (max 3 (max (ra + 1) (rb + 2)))
      (fun ρ => Xa ρ + Xb ρ) e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeBin, hlA, hlB, hlen]; try omega, fun ρ => tA ρ + tB ρ + tk,
    fun ρ => by have := hbA ρ; have := hbB ρ; beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeBin] at hblk
  exact hok p offs dst room o tA tB (by omega)
    (okA p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (okB p offs (dst + 2) (room - 2) (o + la) (by omega) (by blk_get hblk)) (by blk_get hblk)

theorem gen_un {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k tk : Nat)
    (hA : GenOK w M enc B ga la ra Xa a) (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : B * a.cost + tk ≤ B * e.cost)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA, 2 ≤ room →
      ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + la) (fin offs dst (o + la)) →
      ExprOK w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + tk)) :
    GenOK w M enc B (codeUn ga la fin) (la + k) (max 2 (ra + 1)) Xa e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst o => by simp [codeUn, hlA, hlen], fun ρ => tA ρ + tk,
    fun ρ => by have := hbA ρ; beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeUn] at hblk
  exact hok p offs dst room o tA (by omega) (okA p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)) (by blk_get hblk)

theorem gen_ite {t : Ty S} (c : Expr O Γ .bool) (a b : Expr O Γ t) {gc ga gb : Gen}
    {lc la lb rc ra rb : Nat} {Xc Xa Xb : Env Γ → Nat} (hC : GenOK w M enc B gc lc rc Xc c)
    (hA : GenOK w M enc B ga la ra Xa a) (hB : GenOK w M enc B gb lb rb Xb b) (hB6 : 6 ≤ B) :
    GenOK w M enc B (codeIte gc ga gb lc la lb) (lc + 4 + (lb + 2 + la))
      (max 2 (max (rc + 1) (max ra rb))) (fun ρ => Xc ρ + max (Xa ρ) (Xb ρ)) (Expr.ite c a b) := by
  obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlA, tA, hbA, okA⟩ := hA; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIte, hlC, hlA, hlB, iteHead_length]; try omega,
    fun ρ => tC ρ + max (tA ρ) (tB ρ) + 6, fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left a.cost b.cost)
      have := Nat.mul_le_mul_left B (le_max_right a.cost b.cost)
      have := le_max_left (Xa ρ) (Xb ρ); have := le_max_right (Xa ρ) (Xb ρ)
      have := hbC ρ; have := hbA ρ; have := hbB ρ; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeIte] at hblk
  exact ExprOK_ite c a b offs dst room o lc la lb tC tA tB (by omega)
    (okC p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iteHead_length])
    (okB p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))
    (by blk_get hblk [iteHead_length])
    (okA p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))

theorem gen_letE {t u : Ty S} (x : Expr O Γ t) (b : Expr O (t :: Γ) u) {gx gb : Gen}
    {lx lb rx rb : Nat} {Xx : Env Γ → Nat} {Xb : Env (t :: Γ) → Nat} (hX : GenOK w M enc B gx lx rx Xx x)
    (hB : GenOK w M enc B gb lb rb Xb b) (hB6 : 6 ≤ B) :
    GenOK w M enc B (codeLet gx gb lx lb) (lx + lb + 6) (max 3 (max (rx + 1) (rb + 2)))
      (fun ρ => Xx ρ + Xb (.cons (x.eval ρ) ρ)) (Expr.letE x b) := by
  obtain ⟨hlX, tX, hbX, okX⟩ := hX; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeLet, hlX, hlB, copyFin_length]; try omega,
    fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6,
    fun ρ => by have := hbX ρ; have := hbB (.cons (x.eval ρ) ρ); simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeLet] at hblk
  exact ExprOK_letE x b offs dst room o lx lb tX tB (by omega)
    (okX p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (okB p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lx) (by omega) (by blk_get hblk)) (by blk_get hblk)

theorem gen_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Xe Xn : Env Γ → Nat}
    {Xs : Env (t :: Γ) → Nat} (hE : GenOK w M enc B ge le re Xe e)
    (hN : GenOK w M enc B gn ln rn Xn n) (hS : GenOK w M enc B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenOK w M enc B (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))) (Expr.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
      have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
      have := hbE ρ; simp only [Expr.cost, caseOptArm, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseOpt] at hblk
  exact ExprOK_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iteHead_length])
    (okN p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))
    (by blk_get hblk [iteHead_length]) (by blk_get hblk [iteHead_length])
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [iteHead_length, payloadCopy_length]))
    (by blk_get hblk [iteHead_length, payloadCopy_length])

theorem gen_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Expr O (t :: Γ) v)
    (r : Expr O (u :: Γ) v) {ge gl gr : Gen} {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Xl : Env (t :: Γ) → Nat} {Xr : Env (u :: Γ) → Nat} (hE : GenOK w M enc B ge le re Xe e)
    (hL : GenOK w M enc B gl ll rl Xl l) (hR : GenOK w M enc B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenOK w M enc B (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Expr.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
      have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
      have := hbE ρ; simp only [Expr.cost, caseSumArm, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseSum] at hblk
  exact ExprOK_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [sumHead_length]) (by blk_get hblk [sumHead_length])
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length]))
    (by blk_get hblk [sumHead_length, payloadCopy_length])
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length]))
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])

theorem gen_len {t : Ty S} (l : Expr O Γ (.list t)) {gl : Gen} {ll rl : Nat} {Xl : Env Γ → Nat}
    (hL : GenOK w M enc B gl ll rl Xl l) (hB5 : 5 ≤ B) :
    GenOK w M enc B (fun offs dst o => gl offs dst o ++ lenTail dst) (ll + 5) (max 1 rl) Xl (Expr.len l) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  exact ⟨fun _ _ _ => by simp only [List.length_append, hlL]; rfl, fun ρ => tL ρ + 5,
    fun ρ => by have := hbL ρ; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega,
    fun p offs dst room o hr hblk => len_ok (by omega) (okL p offs dst room o (by omega) hblk.left) (by blk_get hblk)⟩

theorem gen_take {t : Ty S} (n : Expr O Γ .nat) (l : Expr O Γ (.list t)) {gn gl : Gen}
    {ln ll rn rl : Nat} {Xn Xl : Env Γ → Nat} (hN : GenOK w M enc B gn ln rn Xn n)
    (hL : GenOK w M enc B gl ll rl Xl l) (hB19 : 19 ≤ B) :
    GenOK w M enc B (fun offs dst o => gn offs dst o ++ gl offs (dst + 1) (o + ln) ++ takeTail dst)
      (ln + ll + 19) (max 2 (max rn (rl + 1))) (fun ρ => Xn ρ + Xl ρ) (Expr.take n l) := by
  obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlL, tL, hbL, okL⟩ := hL
  exact ⟨fun _ _ _ => by simp only [List.length_append, hlN, hlL]; rfl, fun ρ => tN ρ + tL ρ + 19,
    fun ρ => by have := hbN ρ; have := hbL ρ; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega,
    fun p offs dst room o hr hblk => take_ok (by omega)
      (okN p offs dst room o (by omega) (by blk_get hblk))
      (okL p offs (dst + 1) (room - 1) (o + ln) (by omega) (by blk_get hblk)) (by blk_get hblk)⟩

end Generic

section Main

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {B : Nat}

/-- Op predicate closure on expressions (shared by `compileExpr_ok` and `ExprCompileOn.compileExpr_okOn`). -/
@[expose] def exprHasOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op o a => P o ∧ exprHasOps P a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprHasOps P a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprHasOps P a ∧ exprHasOps P b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprHasOps P a ∧ exprHasOps P b ∧ exprHasOps P c

theorem compileExpr_ok_gen {P : O.Op → Prop} (E : ExtCode O) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B)
    (hFind : ∀ {Γ t} (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) gl ll rl Xl gq lq rq Xq,
      GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gq lq rq Xq q →
      GenOK w M enc B (E.findB K gl ll gq lq) (E.findBLen K ll lq) (E.findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAny : ∀ {Γ t} (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) gl ll rl Xl gq lq rq Xq,
      GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gq lq rq Xq q →
      GenOK w M enc B (E.anyB K gl ll gq lq) (E.anyBLen K ll lq) (E.anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q))
    (hMap : ∀ {Γ t u} (K : Nat) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) gl ll rl Xl gf lf rf Xf,
      GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gf lf rf Xf f →
      GenOK w M enc B (E.mapB K gl ll gf lf) (E.mapBLen K ll lf) (E.mapBReq K rl rf)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f))
    (hFold : ∀ {Γ t u} (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
      (f : Expr O (t :: u :: Γ) u) gl ll rl Xl gz lz rz Xz gf lf rf Xf,
      GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gz lz rz Xz z →
      GenOK w M enc B gf lf rf Xf f →
      GenOK w M enc B (E.foldrB K gl ll gz lz gf lf) (E.foldrBLen K ll lz lf) (E.foldrBReq K rl rz rf)
        (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
        (Expr.foldrB K l z f))
    (hOp : ∀ {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) ga la ra Xa, P o →
      GenOK w M enc B ga la ra Xa a →
      GenOK w M enc B (E.op o ga la) (E.opLen o la) (E.opReq o ra)
        (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (Expr.op o a)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprHasOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e := by
  let rec go : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprHasOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e
    | _, _, .var v, _ => gen_leaf _ _ 6 6 (by simp [Expr.cost]; omega)
        (fun _ _ => rfl) (fun _ _ _ _ _ => ExprOK_var v _ _ _ _)
    | _, _, .unit, _ => gen_leaf _ _ 4 4 (by simp [Expr.cost]; omega)
        (fun _ _ => rfl) (fun _ _ _ _ _ => ExprOK_unit _ _ _ _)
    | _, _, .bool b, _ => gen_leaf _ _ 4 4 (by simp [Expr.cost]; omega)
        (fun _ _ => rfl) (fun _ _ _ _ _ => ExprOK_bool b _ _ _ _)
    | _, _, .nat n, _ => gen_leaf _ _ 4 4
        (by have := Nat.mul_le_mul_left B (bits_pos n); simp [Expr.cost]; omega)
        (fun _ _ => rfl) (fun _ _ _ _ _ => ExprOK_nat n _ _ _ _)
    | _, _, .none, _ => gen_leaf _ _ 4 4 (by simp [Expr.cost]; omega)
        (fun _ _ => rfl) (fun _ _ _ _ _ => ExprOK_none _ _ _ _)
    | _, _, .nil, _ => gen_leaf _ _ 11 11 (by simp [Expr.cost]; omega)
        (fun _ _ => rfl) (fun _ _ _ _ _ => nil_ok)
    | _, _, .add a b, h => gen_bin _ a b _ 10 10 (go a h.1) (go b h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => ExprOK_add a b _ _ _ _ _ _ _ _)
    | _, _, .sub a b, h => gen_bin _ a b _ 10 10 (go a h.1) (go b h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => ExprOK_sub a b _ _ _ _ _ _ _ _)
    | _, _, .lt a b, h => gen_bin _ a b _ 11 11 (go a h.1) (go b h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => ExprOK_lt a b _ _ _ _ _ _ _ _)
    | _, _, .eqN a b, h => gen_bin _ a b _ 15 15 (go a h.1) (go b h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => ExprOK_eqN a b _ _ _ _ _ _ _ _)
    | _, _, .and a b, h => gen_bin _ a b _ 10 10 (go a h.1) (go b h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => ExprOK_and a b _ _ _ _ _ _ _ _)
    | _, _, .pair a b, h => gen_bin _ a b _ 18 18 (go a h.1) (go b h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => ExprOK_pair a b _ _ _ _ _ _ _ _)
    | _, _, .cons x l, h => gen_bin _ x l _ 28 28 (go x h.1) (go l h.2)
        (fun _ _ _ => rfl) (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ _ => cons_ok)
    | _, _, .tget m i, h => gen_bin _ m i _ 26 (9 * w + 18) (go m h.1) (go i h.2)
        (fun _ dst o => tgetTail_length w dst o) (by simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => tget_ok)
    | _, _, .mulK k a, h => gen_un _ a _ 8 8 (go a h) (fun _ _ _ => rfl)
        (by have := Nat.mul_le_mul_left B (bits_pos k); simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ => ExprOK_mulK k a _ _ _ _ _ _)
    | _, _, .divK k a, h => gen_un _ a _ 8 8 (go a h) (fun _ _ _ => rfl)
        (by have := Nat.mul_le_mul_left B (bits_pos k); simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ => ExprOK_divK k a _ _ _ _ _ _)
    | _, _, .modK k a, h => gen_un _ a _ 8 8 (go a h) (fun _ _ _ => rfl)
        (by have := Nat.mul_le_mul_left B (bits_pos k); simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ => ExprOK_modK k a _ _ _ _ _ _)
    | _, _, .not a, h => gen_un _ a _ 8 8 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => ExprOK_not a _ _ _ _ _ _)
    | _, _, .fst a, h => gen_un _ a _ 9 9 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => ExprOK_fst a _ _ _ _ _ _)
    | _, _, .snd a, h => gen_un _ a _ 9 9 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => ExprOK_snd a _ _ _ _ _ _)
    | _, _, .inl a, h => gen_un _ a _ 16 16 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => ExprOK_inl a _ _ _ _ _ _)
    | _, _, .inr a, h => gen_un _ a _ 16 16 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => ExprOK_inr a _ _ _ _ _ _)
    | _, _, .some a, h => gen_un _ a _ 16 16 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => ExprOK_some a _ _ _ _ _ _)
    | _, _, .tconst a, h => gen_un _ a _ 13 13 (go a h) (fun _ _ _ => rfl)
        (by simp [Expr.cost, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => tconst_ok)
    | _, _, .ite c a b, h => gen_ite c a b (go c h.1) (go a h.2.1) (go b h.2.2) (by omega)
    | _, _, .letE x b, h => gen_letE x b (go x h.1) (go b h.2) (by omega)
    | _, _, .caseOpt e n s, h => gen_caseOpt e n s (go e h.1) (go n h.2.1) (go s h.2.2) (by omega)
    | _, _, .caseSum e l r, h => gen_caseSum e l r (go e h.1) (go l h.2.1) (go r h.2.2) (by omega)
    | _, _, .len l, h => gen_len l (go l h) (by omega)
    | _, _, .take n l, h => gen_take n l (go n h.1) (go l h.2) (by omega)
    | _, _, .op o a, h => hOp o a _ _ _ _ h.1 (go a h.2)
    | _, _, .appendL K a b, h => gen_bin _ a b _ 37 (10 * K + 28) (go a h.1) (go b h.2)
        (fun _ dst o => appendLTail_length K dst o)
        (by have := Nat.mul_le_mul_right K hB; simp [Expr.cost, Nat.mul_add]; omega)
        (fun _ _ _ _ _ _ _ => appendL_ok)
    | _, _, .findB K l q, h => hFind K l q _ _ _ _ _ _ _ _ (go l h.1) (go q h.2)
    | _, _, .anyB K l q, h => hAny K l q _ _ _ _ _ _ _ _ (go l h.1) (go q h.2)
    | _, _, .mapB K l f, h => hMap K l f _ _ _ _ _ _ _ _ (go l h.1) (go f h.2)
    | _, _, .foldrB K l z f, h =>
        hFold K l z f _ _ _ _ _ _ _ _ _ _ _ _ (go l h.1) (go z h.2.1) (go f h.2.2)
    | _, _, .tset m i a, h => gen_tset m i a (go m h.1) (go i h.2.1) (go a h.2.2)
        (by simp [Expr.cost, Nat.mul_add]; omega)
  exact @go

private theorem exprHasOps_true {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprHasOps (fun _ => True) e := by induction e <;> simp_all [exprHasOps]

theorem compileExpr_ok (E : ExtCode O) (hE : ExtOK w M enc B E) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
  compileExpr_ok_gen E hB hw hE.findB_ok hE.anyB_ok hE.mapB_ok hE.foldrB_ok
    (fun o a ga la ra Xa _ ha => hE.op_ok o a ga la ra Xa ha) e (exprHasOps_true e)

theorem compileExpr_ok' (E : ExtCode O) (hE : ExtOK w M enc (w + 28) E)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    GenOK w M enc (w + 28) (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
  compileExpr_ok E hE (by omega) (by omega) e

end Main

end Computational.Proofs.WordRAM.Compile.ExprCompile
