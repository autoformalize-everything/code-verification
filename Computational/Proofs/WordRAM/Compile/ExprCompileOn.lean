/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import

/-! # Op-relativized expression compiler (`ExtOKOn`, `compileExpr_okOn`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ExprCompileOn

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open ExprCompile (Gen GenOK ExtCode ExtOK loopX foldrX compileExpr exprLen exprReq exprExtra
  exprHasOps compileExpr_ok_gen)
open CodeSizeDepth (ExprOps)

variable {S : Sig}

structure ExtOKOn {O : Ops S} (P : O.Op → Prop) (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) (E : ExtCode O) : Prop where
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
  op_ok : ∀ {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) ga la ra Xa, P o →
    GenOK w M enc B ga la ra Xa a →
    GenOK w M enc B (E.op o ga la) (E.opLen o la) (E.opReq o ra)
      (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (Expr.op o a)

theorem ExtOK.toOn {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {B : Nat} {E : ExtCode O} (P : O.Op → Prop) (h : ExtOK w M enc B E) : ExtOKOn P w M enc B E where
  findB_ok := h.findB_ok
  anyB_ok := h.anyB_ok
  mapB_ok := h.mapB_ok
  foldrB_ok := h.foldrB_ok
  op_ok o a ga la ra Xa _ ha := h.op_ok o a ga la ra Xa ha

instance ExtOK.coeOn {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {B : Nat} {E : ExtCode O} {P : O.Op → Prop} :
    Coe (ExtOK w M enc B E) (ExtOKOn P w M enc B E) := ⟨ExtOK.toOn P⟩

private theorem exprOps_to_hasOps {O : Ops S} {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ t} (h : ExprOps P e) : exprHasOps P e := by
  induction e <;> simp_all [ExprOps, exprHasOps]

theorem compileExpr_okOn {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {B : Nat} {P : O.Op → Prop}
    (E : ExtCode O) (hE : ExtOKOn P w M enc B E) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (he : ExprOps P e) :
    GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
  compileExpr_ok_gen E hB hw hE.findB_ok hE.anyB_ok hE.mapB_ok hE.foldrB_ok hE.op_ok e
    (exprOps_to_hasOps he)

end Computational.Proofs.WordRAM.Compile.ExprCompileOn
