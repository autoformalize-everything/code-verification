/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmulP -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine -- proof-setup: allow-public-import

/-!
# Shadow-reading hoisted `Auth` helpers refine the originals (E8 Auth refine)

The hoisted `Auth` programs (lane A2) keep a shadow `sh : idealShadowTy` of the ideal-session list
`ahsIdealSessions`: entry `i` is `(raw entry i, p8 peer triple)`. The only reader is
`matchIdealHC`, at the scan sites of `prepareAuthHybridRecvHC` (and the `cpa`/`hm` recv-prep).

Two shadow invariants:

* **query side** (`ShEmulInv`): `map fst sh = idealS` and the stored one-time-key slot has the same
  shape (`isSome`) as the raw one. No pow8 values are constrained: `Emul`'s `right` rule lets the
  source's per-entry `pow8` query be answered by the stored value.
* **advantage side** (`ShElimInv P`): `sh = map (p8e P) idealS`, the stored triple being the
  `P.pow8` images of the raw peer slots.

This file proves the atoms `matchIdeal_emul` / `matchIdeal_elim` and the scan lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B PTag)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext v bindV letV caseOptV findMV
  idealAuthSessionTy handshakeHdrTy queryPrim matchIdealHC matchIdealAuthHandshakeC p8PeerTy
  idealShadowTy iasIkAPk iasEkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasPeerPqspkPk iasKemCt
  hdrIkAPk hdrEkAPk hdrKemCt)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (simulateQ_findML
  qPow8_eval_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine (pow8Q
  skipOnly_pow8)

/-! ## Values -/

/-- The shadow entry of a raw ideal session: its `P.pow8` peer-slot images. -/
@[expose] def p8e (P : Primitives) (e : idealAuthSessionTy.denote) :
    (Ty.prod idealAuthSessionTy p8PeerTy : Ty pqSig).denote :=
  (e, (P.pow8 e.2.2.1, (P.pow8 e.2.2.2.1, e.2.2.2.2.1.map P.pow8)))

/-- Query-side entry relation: same raw entry, same one-time-key slot shape. -/
@[expose] def shEntryRel (x : (Ty.prod idealAuthSessionTy p8PeerTy : Ty pqSig).denote)
    (e : idealAuthSessionTy.denote) : Prop :=
  x.1 = e ∧ x.2.2.2.isSome = e.2.2.2.2.1.isSome

/-- Query-side shadow invariant. -/
@[expose] def ShEmulInv (sh : idealShadowTy.denote) (idealS : (Ty.list idealAuthSessionTy :
    Ty pqSig).denote) : Prop :=
  List.Forall₂ shEntryRel sh idealS

/-- Advantage-side shadow invariant. -/
@[expose] def ShElimInv (P : Primitives) (sh : idealShadowTy.denote)
    (idealS : (Ty.list idealAuthSessionTy : Ty pqSig).denote) : Prop :=
  sh = idealS.map (p8e P)

theorem shElimInv_emulInv (P : Primitives) {sh : idealShadowTy.denote}
    {idealS : (Ty.list idealAuthSessionTy : Ty pqSig).denote} (h : ShElimInv P sh idealS) :
    ShEmulInv sh idealS := by
  rw [ShElimInv] at h
  subst h
  induction idealS with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl, by simp [p8e]⟩ ih

/-! ## `Ext`/`v` evaluation -/

@[simp] theorem v_eval_cons {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} [Ext Γ Δ] (x : Var Γ τ) (a : σ.denote)
    (env : Env Δ) :
    (@v Γ (σ :: Δ) τ Ext.step x).eval (.cons a env) = (v x).eval env := rfl
@[simp] theorem v_zero_eval {Γ : List (Ty pqSig)} {τ : Ty pqSig} (a : τ.denote) (env : Env Γ) :
    (@v (τ :: Γ) (τ :: Γ) τ Ext.refl .zero).eval (.cons a env) = a := rfl
theorem get_cons_succ {Γ : List (Ty pqSig)} {σ τ : Ty pqSig} (a : σ.denote) (ρ : Env Γ) (w : Var Γ τ) :
    (Env.cons a ρ).get (.succ w) = ρ.get w := rfl
theorem get_cons_zero {Γ : List (Ty pqSig)} {σ : Ty pqSig} (a : σ.denote) (ρ : Env Γ) :
    (Env.cons a ρ).get .zero = a := rfl
theorem ext_refl_wk {Γ : List (Ty pqSig)} {τ : Ty pqSig} (x : Var Γ τ) :
    @Ext.wk Γ Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl τ x = x := rfl

/-! ## `pow8` queries -/

theorem mem_support_pow8 {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ PTag.pow8.dom) (env : Env Γ)
    (u : (B 32 : Ty pqSig).denote) : u ∈ support ((queryPrim PTag.pow8 e).eval env) := by
  simp [queryPrim, Comp.eval, pqPrimIface, PTag.dec, PTag.enc]

@[simp] theorem pow8_elim (P : Primitives) {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ PTag.pow8.dom) (env : Env Γ) :
    simulateQ (primElim0 P) ((queryPrim PTag.pow8 e).eval env) = pure (P.pow8 (e.eval env)) := by
  simp [queryPrim, Comp.eval, pqPrimIface, PTag.enc, PTag.dec, primElim0,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim.primVal]

/-- Equal evaluations emulate each other. -/
theorem emul_of_eq {α : Type} {x y : OracleComp _root_.SignalPqxdh.PrimBaseSpec α}
    (h : x = y) : Emul pow8Q (· = ·) x y := h ▸ Emul.rfl' x

/-- Bind of equal prefixes. -/
theorem emul_bind_eq {α β : Type} {x y : OracleComp _root_.SignalPqxdh.PrimBaseSpec α}
    (h : x = y) {f' f : α → OracleComp _root_.SignalPqxdh.PrimBaseSpec β}
    (hf : ∀ a, Emul pow8Q (· = ·) (f' a) (f a)) : Emul pow8Q (· = ·) (x >>= f') (y >>= f) :=
  (emul_of_eq h).bind fun a _ h' => h' ▸ hf a

/-- `findML` along a mapped list (pointwise-related predicates). -/
theorem findML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool) (hp : ∀ x, p₂ (g x) = p₁ x) :
    ∀ xs : List α₁, _root_.ReductionDsl.findML p₂ (xs.map g) = Option.map g <$> _root_.ReductionDsl.findML p₁ xs
  | [] => by
    simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [List.map_cons, _root_.ReductionDsl.findML, hp x, map_bind]
    exact bind_congr fun b => by
      cases b
      exact findML_map_hom g p₁ p₂ hp xs
      simp

/-! ## `matchIdealHC` -/

section Match

/-- Canonical context of `matchIdealAuthHandshakeC`. -/
abbrev CtxO : List (Ty pqSig) :=
  [B 32, B 32, .opt (B 32), B 1568, handshakeHdrTy, idealAuthSessionTy]

/-- Canonical context of `matchIdealHC`. -/
abbrev CtxH : List (Ty pqSig) :=
  [B 32, B 32, .opt (B 32), B 1568, handshakeHdrTy, .prod idealAuthSessionTy p8PeerTy]

/-- `matchIdealAuthHandshakeC` as a function of its argument values. -/
@[expose] def semO (ik spk : (B 32 : Ty pqSig).denote) (opk : (Ty.opt (B 32) : Ty pqSig).denote)
    (pq : (B 1568 : Ty pqSig).denote) (hdr : handshakeHdrTy.denote)
    (s : idealAuthSessionTy.denote) : OracleComp _root_.SignalPqxdh.PrimBaseSpec Bool :=
  (matchIdealAuthHandshakeC (Δ := CtxO) (Γ₁ := CtxO) (Γ₂ := CtxO) (Γ₃ := CtxO) (Γ₄ := CtxO)
    (Γ₅ := CtxO) (Γ₆ := CtxO)
    .zero (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))
    (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ (.succ .zero)))))).eval
    (.cons ik (.cons spk (.cons opk (.cons pq (.cons hdr (.cons s .nil))))))

/-- `matchIdealHC` as a function of its argument values. -/
@[expose] def semH (ik spk : (B 32 : Ty pqSig).denote) (opk : (Ty.opt (B 32) : Ty pqSig).denote)
    (pq : (B 1568 : Ty pqSig).denote) (hdr : handshakeHdrTy.denote)
    (s : (Ty.prod idealAuthSessionTy p8PeerTy : Ty pqSig).denote) :
    OracleComp _root_.SignalPqxdh.PrimBaseSpec Bool :=
  (matchIdealHC (Δ := CtxH) (Γ₁ := CtxH) (Γ₂ := CtxH) (Γ₃ := CtxH) (Γ₄ := CtxH)
    (Γ₅ := CtxH) (Γ₆ := CtxH)
    .zero (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))
    (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ (.succ .zero)))))).eval
    (.cons ik (.cons spk (.cons opk (.cons pq (.cons hdr (.cons s .nil))))))

variable {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List (Ty pqSig)}

theorem matchIdealAuthHandshakeC_eval (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32))
    (opkB? : Var Γ₃ (.opt (B 32))) (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ idealAuthSessionTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] (env : Env Δ) :
    (matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s).eval env =
      semO ((v ikB).eval env) ((v spkB).eval env) ((v opkB?).eval env) ((v pqspkB).eval env) ((v hdr).eval env)
        ((v s).eval env) := rfl

theorem matchIdealHC_eval (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32))
    (opkB? : Var Γ₃ (.opt (B 32))) (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ (.prod idealAuthSessionTy p8PeerTy)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
      (env : Env Δ) :
    (matchIdealHC ikB spkB opkB? pqspkB hdr s).eval env =
      semH ((v ikB).eval env) ((v spkB).eval env) ((v opkB?).eval env) ((v pqspkB).eval env) ((v hdr).eval env)
        ((v s).eval env) := rfl

/-- **Query side.** On a related shadow entry the hoisted matcher emulates the original: the
original's extra `pow8` queries on the peer slots are answered by the stored images. -/
theorem semMatch_emul (ik spk : (B 32 : Ty pqSig).denote) (opk : (Ty.opt (B 32) : Ty pqSig).denote)
    (pq : (B 1568 : Ty pqSig).denote) (hdr : handshakeHdrTy.denote)
    (x : (Ty.prod idealAuthSessionTy p8PeerTy : Ty pqSig).denote) (s : idealAuthSessionTy.denote)
    (h : shEntryRel x s) :
    Emul pow8Q (· = ·) (semH ik spk opk pq hdr x) (semO ik spk opk pq hdr s) := by
  obtain ⟨⟨_, _, _, _, o, _⟩, t1, t2, t3⟩ := x
  obtain ⟨rfl, hsome⟩ := h
  simp only [semH, semO, matchIdealHC, matchIdealAuthHandshakeC, bindV, caseOptV, Comp.eval]
  refine emul_bind_eq rfl fun _ => emul_bind_eq rfl fun _ => emul_bind_eq rfl fun _ =>
    Emul.right_bind (skipOnly_pow8 _ _) t1 (mem_support_pow8 _ _ _)
      (emul_bind_eq rfl fun _ => Emul.right_bind (skipOnly_pow8 _ _) t2 (mem_support_pow8 _ _ _)
        (Emul.bind (r := (· = ·)) ?_ fun _ _ ha => ha ▸ emul_bind_eq rfl fun _ => emul_bind_eq rfl fun _ =>
          Emul.pure rfl))
  dsimp only [Expr.eval, v, Env.get, Ext.step, Ext.refl]
  rcases opk with _ | _ <;> rcases t3 with _ | pk2' <;> rcases o with _ | _ <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Bool.true_eq_false] at hsome
  · exact Emul.pure rfl
  · exact Emul.pure rfl
  · exact Emul.pure rfl
  · exact emul_bind_eq rfl fun _ => Emul.right_bind (skipOnly_pow8 _ _) pk2' (mem_support_pow8 _ _ _) (Emul.pure rfl)

set_option linter.unusedSimpArgs false in
/-- **Advantage side.** On the `p8e P` image of an entry, eliminating `pow8` by `P` makes the two
matchers equal. -/
theorem semMatch_elim (P : Primitives) (ik spk : (B 32 : Ty pqSig).denote)
    (opk : (Ty.opt (B 32) : Ty pqSig).denote) (pq : (B 1568 : Ty pqSig).denote)
    (hdr : handshakeHdrTy.denote) (s : idealAuthSessionTy.denote) :
    simulateQ (primElim0 P) (semH ik spk opk pq hdr (p8e P s)) =
      simulateQ (primElim0 P) (semO ik spk opk pq hdr s) := by
  obtain ⟨_, _, _, _, o, _⟩ := s
  simp only [semH, semO, matchIdealHC, matchIdealAuthHandshakeC, bindV, caseOptV, Comp.eval, simulateQ_bind]
  repeat (first | rw [pow8_elim] | rw [pure_bind])
  dsimp only [v, Expr.eval, Env.get, get_cons_succ, get_cons_zero, ext_refl_wk, Ext.refl, p8e,
    iasIkAPk, iasEkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasPeerPqspkPk, iasKemCt, hdrIkAPk, hdrEkAPk,
      hdrKemCt]
  rcases opk with _ | _ <;> rcases o with _ | _ <;>
    (simp only [simulateQ_bind, simulateQ_pure, pure_bind]
     repeat (first | rw [pow8_elim] | rw [pure_bind])
     try dsimp only [v, Expr.eval, Env.get, get_cons_succ, get_cons_zero, ext_refl_wk, Ext.refl,
       iasIkAPk, iasEkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasPeerPqspkPk, iasKemCt, hdrIkAPk, hdrEkAPk,
         hdrKemCt]
     rfl)

theorem matchIdeal_emul (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy) (s : Var Γ₆ idealAuthSessionTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    {Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Γ₆' Δ' : List (Ty pqSig)}
    (ikB' : Var Γ₁' (B 32)) (spkB' : Var Γ₂' (B 32)) (opkB?' : Var Γ₃' (.opt (B 32)))
    (pqspkB' : Var Γ₄' (B 1568)) (hdr' : Var Γ₅' handshakeHdrTy) (s' : Var Γ₆' (.prod idealAuthSessionTy p8PeerTy))
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅' Δ'] [Ext Γ₆' Δ'] (env : Env Δ) (env' : Env Δ')
    (hik : (v ikB').eval env' = (v ikB).eval env) (hspk : (v spkB').eval env' = (v spkB).eval env)
    (hopk : (v opkB?').eval env' = (v opkB?).eval env) (hpq : (v pqspkB').eval env' = (v pqspkB).eval env)
    (hhdr : (v hdr').eval env' = (v hdr).eval env) (hs : shEntryRel ((v s').eval env') ((v s).eval env)) :
    Emul pow8Q (· = ·) ((matchIdealHC ikB' spkB' opkB?' pqspkB' hdr' s').eval env')
      ((matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s).eval env) := by
  rw [matchIdealHC_eval, matchIdealAuthHandshakeC_eval, hik, hspk, hopk, hpq, hhdr]
  exact semMatch_emul _ _ _ _ _ _ _ hs

theorem matchIdeal_elim (P : Primitives) (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy) (s : Var Γ₆ idealAuthSessionTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    {Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Γ₆' Δ' : List (Ty pqSig)}
    (ikB' : Var Γ₁' (B 32)) (spkB' : Var Γ₂' (B 32)) (opkB?' : Var Γ₃' (.opt (B 32)))
    (pqspkB' : Var Γ₄' (B 1568)) (hdr' : Var Γ₅' handshakeHdrTy) (s' : Var Γ₆' (.prod idealAuthSessionTy p8PeerTy))
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅' Δ'] [Ext Γ₆' Δ'] (env : Env Δ) (env' : Env Δ')
    (hik : (v ikB').eval env' = (v ikB).eval env) (hspk : (v spkB').eval env' = (v spkB).eval env)
    (hopk : (v opkB?').eval env' = (v opkB?).eval env) (hpq : (v pqspkB').eval env' = (v pqspkB).eval env)
    (hhdr : (v hdr').eval env' = (v hdr).eval env) (hs : (v s').eval env' = p8e P ((v s).eval env)) :
    simulateQ (primElim0 P) ((matchIdealHC ikB' spkB' opkB?' pqspkB' hdr' s').eval env') =
      simulateQ (primElim0 P) ((matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s).eval env) := by
  rw [matchIdealHC_eval, matchIdealAuthHandshakeC_eval, hik, hspk, hopk, hpq, hhdr, hs]
  exact semMatch_elim P _ _ _ _ _ _

/-! ## Scans over the shadow vs. over the ideal sessions -/

/-- The shadow scan of the recv-prep, as a value-level `findML`. -/
theorem scanHC_eval (n : Nat) (L : Expr pqxdhOps Δ idealShadowTy)
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (env : Env Δ) :
    (findMV n L fun s => matchIdealHC ikB spkB opkB? pqspkB hdr s).eval env =
      _root_.ReductionDsl.findML (semH ((v ikB).eval env) ((v spkB).eval env)
        ((v opkB?).eval env) ((v pqspkB).eval env) ((v hdr).eval env)) ((L.eval env).take n) := rfl

/-- The original ideal-session scan of the recv-prep, as a value-level `findML`. -/
theorem scanO_eval (n : Nat) (L : Expr pqxdhOps Δ (.list idealAuthSessionTy))
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (env : Env Δ) :
    (findMV n L fun s => matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s).eval env =
      _root_.ReductionDsl.findML (semO ((v ikB).eval env) ((v spkB).eval env)
        ((v opkB?).eval env) ((v pqspkB).eval env) ((v hdr).eval env)) ((L.eval env).take n) := rfl

/-- **Query side, scan.** Under `ShEmulInv`, the shadow scan emulates the ideal-session scan; the
found entries are related by `shEntryRel` (so `.fst` of the shadow hit is the original hit). -/
theorem scan_emul (n : Nat) (ik spk : (B 32 : Ty pqSig).denote) (opk : (Ty.opt (B 32) : Ty pqSig).denote)
    (pq : (B 1568 : Ty pqSig).denote) (hdr : handshakeHdrTy.denote) {sh : idealShadowTy.denote}
    {idealS : (Ty.list idealAuthSessionTy : Ty pqSig).denote} (hl : ShEmulInv sh idealS) :
    Emul pow8Q (Option.Rel shEntryRel)
      (_root_.ReductionDsl.findML (semH ik spk opk pq hdr) (sh.take n))
      (_root_.ReductionDsl.findML (semO ik spk opk pq hdr) (idealS.take n)) :=
  Emul.findML (fun x s h => semMatch_emul ik spk opk pq hdr x s h) (List.forall₂_take n hl)

/-- **Advantage side, scan.** Under `ShElimInv P`, the eliminated shadow scan is the `p8e P` image
of the eliminated ideal-session scan. -/
theorem scan_elim (P : Primitives) (n : Nat) (ik spk : (B 32 : Ty pqSig).denote)
    (opk : (Ty.opt (B 32) : Ty pqSig).denote) (pq : (B 1568 : Ty pqSig).denote)
    (hdr : handshakeHdrTy.denote) {sh : idealShadowTy.denote}
    {idealS : (Ty.list idealAuthSessionTy : Ty pqSig).denote} (hl : ShElimInv P sh idealS) :
    simulateQ (primElim0 P) (_root_.ReductionDsl.findML (semH ik spk opk pq hdr) (sh.take n)) =
      Option.map (p8e P) <$> simulateQ (primElim0 P)
    (_root_.ReductionDsl.findML (semO ik spk opk pq hdr) (idealS.take n)) := by
  rw [ShElimInv] at hl
  subst hl
  rw [← List.map_take, simulateQ_findML, simulateQ_findML]
  exact findML_map_hom (p8e P) _ _ (fun s => semMatch_elim P ik spk opk pq hdr s) _

end Match

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine
