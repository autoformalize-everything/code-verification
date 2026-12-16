/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK  -- proof-setup: allow-public-import

/-!
# Query-Local Static Byte-Length Bound Shapes (`KiSigDdhArgLenB`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB

open _root_.ReductionDsl (AtomicPureOp Env Expr Ty Var pqAtomicOps pqAtomicSig)

inductive LB where
  | top
  | len (n : ℕ)
  | pair (a b : LB)
  deriving Repr, Inhabited

@[expose] def LB.join : LB → LB → LB
  | .len m, .len n => .len (max m n)
  | .pair a b, .pair c d => .pair (a.join c) (b.join d)
  | _, _ => .top

@[expose] def LB.fst : LB → LB
  | .pair a _ => a
  | _ => .top

@[expose] def LB.snd : LB → LB
  | .pair _ b => b
  | _ => .top

@[expose] def LBOK : LB → (t : Ty pqAtomicSig) → t.denote → Prop
  | .top => fun _ _ => True
  | .len n => fun t => match t with
    | .base (.pbytes _) | .base (.bytes _) => fun x => List.length x ≤ n
    | _ => fun _ => True
  | .pair a b => fun t => match t with
    | .prod s u => fun v => LBOK a s v.1 ∧ LBOK b u v.2
    | _ => fun _ => True

private theorem LB.join_comm : ∀ a b : LB, a.join b = b.join a
  | .len m, .len n => congrArg LB.len (Nat.max_comm m n)
  | .pair a b, .pair c d => congrArg₂ LB.pair (LB.join_comm a c) (LB.join_comm b d)
  | .top, .top | .top, .len _ | .top, .pair _ _ | .len _, .top | .len _, .pair _ _
  | .pair _ _, .top | .pair _ _, .len _ => rfl

theorem LBOK_join_left (a b : LB) (t : Ty pqAtomicSig) (v : t.denote)
    (h : LBOK a t v) : LBOK (a.join b) t v := by
  induction a generalizing b t with
  | top => cases b <;> trivial
  | len m =>
    rcases b with _ | n | ⟨_, _⟩ <;> try trivial
    cases t with
    | base s => cases s <;> first | exact le_trans h (Nat.le_max_left m n) | trivial
    | _ => trivial
  | pair _ _ ih1 ih2 =>
    rcases b with _ | _ | ⟨b1, b2⟩ <;> try trivial
    cases t with
    | prod s u => exact ⟨ih1 b1 s v.1 h.1, ih2 b2 u v.2 h.2⟩
    | _ => trivial

theorem LBOK_join_right (a b : LB) (t : Ty pqAtomicSig) (v : t.denote)
    (h : LBOK b t v) : LBOK (a.join b) t v :=
  LB.join_comm a b ▸ LBOK_join_left b a t v h

theorem LBOK_fst : (b : LB) → (t u : Ty pqAtomicSig) → (v : (Ty.prod t u).denote) →
    LBOK b (.prod t u) v → LBOK b.fst t v.1
  | .pair _ _, _, _, _, h => h.1
  | .top, _, _, _, _ | .len _, _, _, _, _ => trivial

theorem LBOK_snd : (b : LB) → (t u : Ty pqAtomicSig) → (v : (Ty.prod t u).denote) →
    LBOK b (.prod t u) v → LBOK b.snd u v.2
  | .pair _ _, _, _, _, h => h.2
  | .top, _, _, _, _ | .len _, _, _, _, _ => trivial

@[expose] def opLB : AtomicPureOp → LB → LB
  | .pbytesTakeK _ k | .bytesTakeK _ k => fun _ => .len k
  | .pbytesLit _ v | .bytesLit _ v => fun _ => .len v.length
  | .pbytesCons _ _ | .bytesCons _ _ => fun
    | .len n => .len (n + 1)
    | _ => .top
  | .pbytesCat _ _ | .bytesCat _ _ => fun
    | .pair (.len m) (.len n) => .len (m + n)
    | _ => .top
  | .pbytesWiden _ _ | .bytesWiden _ _ => fun b => b
  | _ => fun _ => .top

theorem opLB_sound (o : AtomicPureOp) (b : LB) (v : (pqAtomicOps.dom o).denote)
    (h : LBOK b (pqAtomicOps.dom o) v) :
    LBOK (opLB o b) (pqAtomicOps.cod o) (pqAtomicOps.eval o v) := by
  cases o with
  | pbytesTakeK _ _ | bytesTakeK _ _ => exact List.length_take_le _ _
  | pbytesLit _ _ | bytesLit _ _ => exact Nat.le_refl _
  | pbytesCons _ _ | bytesCons _ _ =>
    rcases b with _ | _ | ⟨_, _⟩ <;> first | exact Nat.succ_le_succ h | trivial
  | pbytesCat _ _ | bytesCat _ _ =>
    rcases b with _ | _ | ⟨_ | _ | _, _ | _ | _⟩ <;> try trivial
    show (v.1 ++ v.2).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add h.1 h.2
  | pbytesWiden _ _ | bytesWiden _ _ => cases b <;> exact h
  | _ => trivial

@[expose] def varIdx : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

@[expose] def exprLB : ∀ {Γ t}, List LB → Expr pqAtomicOps Γ t → LB
  | _, _, ctx, .var x => ctx.getD (varIdx x) .top
  | _, _, ctx, .op o a => opLB o (exprLB ctx a)
  | _, _, ctx, .pair a b => .pair (exprLB ctx a) (exprLB ctx b)
  | _, _, ctx, .fst a => (exprLB ctx a).fst
  | _, _, ctx, .snd a => (exprLB ctx a).snd
  | _, _, ctx, .ite _ a b => (exprLB ctx a).join (exprLB ctx b)
  | _, _, ctx, .letE a b => exprLB (exprLB ctx a :: ctx) b
  | _, _, ctx, .caseOpt _ n s => (exprLB ctx n).join (exprLB (.top :: ctx) s)
  | _, _, ctx, .caseSum _ l r => (exprLB (.top :: ctx) l).join (exprLB (.top :: ctx) r)
  | _, _, _, _ => .top

@[expose] def EnvOK {Γ : List (Ty pqAtomicSig)} (ctx : List LB) (ρ : Env Γ) : Prop :=
  ∀ (t : Ty pqAtomicSig) (x : Var Γ t), LBOK (ctx.getD (varIdx x) .top) t (ρ.get x)

theorem envOK_nil {Γ} (ρ : Env Γ) : EnvOK [] ρ := fun _ _ => trivial

theorem envOK_cons {Γ u} {ctx : List LB} {ρ : Env Γ} (h : EnvOK ctx ρ) (b : LB) (y : u.denote)
    (hy : LBOK b u y) : EnvOK (b :: ctx) (Env.cons y ρ) := fun t => fun
  | .zero => hy
  | .succ x => h t x

theorem exprLB_sound {Γ t} (e : Expr pqAtomicOps Γ t) :
    ∀ (ctx : List LB) (ρ : Env Γ), EnvOK ctx ρ → LBOK (exprLB ctx e) t (e.eval ρ) := by
  induction e with
  | var x => exact fun _ _ h => h _ x
  | op o _ ih => exact fun ctx ρ h => opLB_sound o _ _ (ih ctx ρ h)
  | pair _ _ iha ihb => exact fun ctx ρ h => ⟨iha ctx ρ h, ihb ctx ρ h⟩
  | fst _ ih => exact fun ctx ρ h => LBOK_fst _ _ _ _ (ih ctx ρ h)
  | snd _ ih => exact fun ctx ρ h => LBOK_snd _ _ _ _ (ih ctx ρ h)
  | letE _ _ iha ihb => exact fun ctx ρ h => ihb _ _ (envOK_cons h _ _ (iha ctx ρ h))
  | ite c _ _ _ iha ihb =>
    intro ctx ρ h
    show LBOK _ _ (if c.eval ρ then _ else _)
    split
    · exact LBOK_join_left _ _ _ _ (iha ctx ρ h)
    · exact LBOK_join_right _ _ _ _ (ihb ctx ρ h)
  | caseOpt _ _ _ _ ihn ihs =>
    intro ctx ρ h
    simp only [exprLB, Expr.eval]
    split
    · exact LBOK_join_left _ _ _ _ (ihn ctx ρ h)
    · exact LBOK_join_right _ _ _ _ (ihs _ _ (envOK_cons h .top _ trivial))
  | caseSum _ _ _ _ ihl ihr =>
    intro ctx ρ h
    simp only [exprLB, Expr.eval]
    split
    · exact LBOK_join_left _ _ _ _ (ihl _ _ (envOK_cons h .top _ trivial))
    · exact LBOK_join_right _ _ _ _ (ihr _ _ (envOK_cons h .top _ trivial))
  | _ => exact fun _ _ _ => trivial

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB
