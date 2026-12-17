/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb

/-!
# `BaseKeysInv` & Key-Independence Step Preservation (`HaltedPrefixGuardedBaseKeysKi`, #67)

Untrusted, proofs only (`Computational/Proofs/`). `BaseKeysInv`, `koskBundleOkCFuel = pure false`
on malformed non-32-byte bundle public keys (`initiateCFuel_eval_bad`), and preservation across
`pqxdh1KeyRealStepClampedC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi

open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var anyML findML)
open CryptoVerification.E2E.Costed (E2EPureOp e2eCryptoOps e2eOps e2eSig)
open Computational.Proofs.E2E.Dsl.ClampsLossless (e2eCryptoOps_eval_x25519Base_lossless)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel natEqE
  registerB revealBFuel revealDh1KeyRealB revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext anyML_pure anyMV beSetRevE beSpkPk bindV bndIkB
  bndOpkB bndSpkB caseOptV e2eKeyIndStateTy eFind eLet eMap env_get_succ env_get_zero eval_v_cons
  eval_v_refl findHonestCFuel findML_pure findMV finValE isAdvRegC isGameOpkCFuel isGameSpkCFuel
  isSomeE koskBundleOkCFuel letV mkStepAPqxdhHooks oePk oeSetConsE orE peIkPk peSetCorrE rNoneE
  recordRespCFuel rsE setAcceptNoOpkE setAcceptOpkE setAdvE setOpkE setPrinE setRespE setSessE
  setSpkE stAdv stOpk stPrin stResp stRo stSecb stSess stSpk stUsedOpk v)
open Computational.Proofs.E2E.Dsl.TablesHonest (eval_e2eCryptoOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal
  (of_mem_support_bind_eval of_mem_support_caseOpt_eval of_mem_support_ite_eval
    of_mem_support_ret_bind_eval of_mem_support_ret_eval)

section GuardedQueryBoundsAndSim

namespace Internal

@[expose] def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

theorem unliftVal_liftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftVal (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

theorem unliftVal_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).1 = unliftVal (Pt := Pt) (t := a) p.1 := by
  have h := congrArg (fun x => unliftVal (Pt := Pt) (t := a) x.1) (liftVal_unliftVal (t := .prod a b) p)
  simpa only [liftVal, unliftVal_liftVal] using h

theorem unliftVal_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).2 = unliftVal (Pt := Pt) (t := b) p.2 := by
  have h := congrArg (fun x => unliftVal (Pt := Pt) (t := b) x.2) (liftVal_unliftVal (t := .prod a b) p)
  simpa only [liftVal, unliftVal_liftVal] using h

end Internal

open Internal

/-- Raw-state invariant stating every EC public key stored in `stPrin`, `stSpk`, `stOpk`, and
`stAdv` is of the form `P.x25519Base sk` for some scalar `sk`. -/
@[expose] def BaseKeysInv {ℓ : ℕ} {S : Setup} (P : Primitives)
    (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, ∃ sk, e.2.2.1 = P.x25519Base sk) ∧
  (∀ b ∈ st.2.2.1, ∃ sk, b.2.2.1 = P.x25519Base sk) ∧
  (∀ o ∈ st.2.2.2.1, ∃ sk, o.2.2.1 = P.x25519Base sk) ∧
  (∀ a ∈ st.2.2.2.2.2.2.2.2.2.2, ∃ sk, a.2 = P.x25519Base sk)

namespace Internal

theorem baseKeysInv_empty {ℓ : ℕ} {S : Setup} (P : Primitives) {b : Bool} :
    BaseKeysInv (ℓ := ℓ) (S := S) P
      (b, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))) :=
  ⟨by simp, by simp, by simp, by simp⟩

end Internal

open Internal

private theorem pow8_beq_false_of_ne32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk ent : SignalPqxdh.Bytes} (hpk : pk.length ≠ 32) (hent : ∃ sk, ent = P.x25519Base sk) :
    ((P.pow8 pk).take 32 == (P.pow8 ent).take 32) = false ∧
    ((P.pow8 ent).take 32 == (P.pow8 pk).take 32) = false := by
  obtain ⟨sk, rfl⟩ := hent
  rw [List.take_of_length_le (hP.toWellFormedPrimitivesδ.pow8_len pk).le,
    List.take_of_length_le (hP.toWellFormedPrimitivesδ.pow8_len _).le]
  have hne : P.pow8 pk ≠ P.pow8 (P.x25519Base sk) := fun hEq => hpk (hP.pow8_base_len pk sk hEq)
  exact ⟨beq_false_of_ne hne, beq_false_of_ne hne.symm⟩

private theorem baseKeysInv_setSessE {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)} {P : Primitives}
    {Γ : List (Ty (e2eSig ℓ))} {st : Expr O Γ (e2eKeyIndStateTy ℓ S)}
    {ss : Expr O Γ (.list (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy ℓ S))}
    {ρ : Env Γ} (h : BaseKeysInv P (st.eval ρ)) : BaseKeysInv P ((setSessE st ss).eval ρ) := by
  simp only [BaseKeysInv, setSessE, eLet, stSecb, stPrin, stSpk, stOpk, v, Ext.wk, Expr.eval,
    env_get_zero]
  exact h

private theorem baseKeysInv_setRespE {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)} {P : Primitives}
    {Γ : List (Ty (e2eSig ℓ))} {st : Expr O Γ (e2eKeyIndStateTy ℓ S)}
    {rs : Expr O Γ (.list (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S))}
    {ρ : Env Γ} (h : BaseKeysInv P (st.eval ρ)) : BaseKeysInv P ((setRespE st rs).eval ρ) := by
  simp only [BaseKeysInv, setRespE, eLet, stSecb, stPrin, stSpk, stOpk, stSess, v, Ext.wk, Expr.eval,
    env_get_zero]
  exact h

private theorem baseKeysInv_setAcceptNoOpkE {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)} {P : Primitives}
    {Γ : List (Ty (e2eSig ℓ))} {st : Expr O Γ (e2eKeyIndStateTy ℓ S)}
    {u : Expr O Γ (.list (.prod .nat (.prod .nat .nat)))}
    {s : Expr O Γ (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
      (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)))))}
    {ρ : Env Γ} (h : BaseKeysInv P (st.eval ρ)) :
    BaseKeysInv P ((setAcceptNoOpkE st u s).eval ρ) := by
  simp only [BaseKeysInv, setAcceptNoOpkE, eLet, stSecb, stPrin, stSpk, stOpk, stSess, stResp,
    stUsedOpk, stRo, stAdv, v, Ext.wk, Expr.eval, env_get_zero]
  exact h

private theorem of_mem_support_caseSum_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b c : Ty S₀}
    {sumE : Expr O Γ (.sum a b)} {lC : Comp O I₀ (a :: Γ) c} {rC : Comp O I₀ (b :: Γ) c}
    {ρ : Env Γ} {v : c.denote} {R : Prop}
    (hv : v ∈ support ((Comp.caseSum sumE lC rC).eval ρ))
    (h1 : ∀ x, v ∈ support (lC.eval (.cons x ρ)) → R)
    (h2 : ∀ y, v ∈ support (rC.eval (.cons y ρ)) → R) : R := by
  dsimp only [Comp.eval] at hv; generalize sumE.eval ρ = s at hv
  cases s with | inl x => exact h1 x hv | inr y => exact h2 y hv

private theorem x25519Base_of_mem_support {ℓ : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {C : Crypto} {K : MlKem} {ι : Type} {T : OracleSpec ι}
    {pk sk : SignalPqxdh.Bytes}
    (hpk : pk ∈ support (pure (f := OracleComp T)
      ((e2eCryptoOps ℓ P C K).eval .x25519Base sk))) :
    pk = P.x25519Base sk := by
  rw [support_pure, Set.mem_singleton_iff] at hpk
  exact hpk.trans (e2eCryptoOps_eval_x25519Base_lossless ℓ hP.toWellFormedPrimitivesδ C K sk)

private theorem anyML_pow8_eval_pure {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {ι : Type} {T : OracleSpec ι} {α : Type} (key : α → SignalPqxdh.Bytes) (flip : Bool)
    (xs : List α) (pk : SignalPqxdh.Bytes) (hInv : ∀ x ∈ xs, ∃ sk, key x = P.x25519Base sk) :
    ∃ r : Bool,
      anyML (m := OracleComp T) (fun x => pure (if flip then ((P.pow8 (key x)).take 32 == (P.pow8 pk).take 32)
        else ((P.pow8 pk).take 32 == (P.pow8 (key x)).take 32))) xs = pure r ∧
      (pk.length ≠ 32 → r = false) := by
  refine ⟨xs.any fun x => if flip then ((P.pow8 (key x)).take 32 == (P.pow8 pk).take 32)
      else ((P.pow8 pk).take 32 == (P.pow8 (key x)).take 32), anyML_pure _ xs, fun hne => ?_⟩
  rw [List.any_eq_false]; intro x hx
  have h := pow8_beq_false_of_ne32 hP hne (hInv x hx)
  cases flip <;> simp [h.1, h.2]

private theorem mem_map_take_pres_baseKeys {α : Type} {P : Primitives}
    (key : α → SignalPqxdh.Bytes) (f : α → α) (hf : ∀ x, key (f x) = key x)
    (xs : List α) (n : ℕ) (hInv : ∀ x ∈ xs, ∃ sk, key x = P.x25519Base sk) :
    ∀ y ∈ (xs.take n).map f, ∃ sk, key y = P.x25519Base sk := by
  intro y hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
  rw [hf x]; exact hInv x (List.mem_of_mem_take hx)

local macro "p_ret" h:ident hInv:ident : tactic => `(tactic|
  exact of_mem_support_ret_eval $h fun hEq => by
    rw [hEq]; dsimp only [rsE, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
      env_get_succ]
    exact $hInv)

local macro "p_setS" h:ident hInv:ident : tactic => `(tactic|
  exact of_mem_support_ret_eval $h fun hEq => by
    rw [hEq]; dsimp only [rsE, Expr.eval]
    exact baseKeysInv_setSessE (by
      dsimp only [v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]
      exact $hInv))

local macro "p_setR" h:ident hInv:ident : tactic => `(tactic|
  exact of_mem_support_ret_eval $h fun hEq => by
    rw [hEq]; dsimp only [rsE, Expr.eval]
    exact baseKeysInv_setRespE (by
      dsimp only [v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]
      exact $hInv))

local macro "p_rb" h:ident : tactic => `(tactic| refine of_mem_support_ret_bind_eval $h fun $h => ?_)
local macro "p_b" h:ident : tactic => `(tactic| refine of_mem_support_bind_eval $h fun _ _ $h => ?_)
local macro "p_i" h:ident hInv:ident : tactic =>
  `(tactic| refine of_mem_support_ite_eval $h (fun h' => by p_ret h' $hInv) fun $h => ?_)
local macro "p_o" h:ident hInv:ident : tactic =>
  `(tactic| refine of_mem_support_caseOpt_eval $h (fun h' => by p_ret h' $hInv) fun _ $h => ?_)

section StepBaseKeys

variable {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}

private abbrev Hooks (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) := mkStepAPqxdhHooks ℓ P C K decT encT I₀

set_option linter.unusedSimpArgs false in
private theorem findHonestCFuel_eval_pure (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (psE : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy)))
    (ikE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)) (ρ : Env Γ)
    (hInv : ∀ e ∈ psE.eval ρ, ∃ sk, e.2.2.1 = P.x25519Base sk) :
    ∃ r?, (findHonestCFuel (S := S) (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel psE ikE).eval ρ = pure r? ∧ ((ikE.eval ρ).length ≠ 32 → r? = none) := by
  simp only [findHonestCFuel, letV, bindV, findMV, Hooks, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind]
  refine ⟨((psE.eval ρ).take (min nFuel S.N_id)).find? fun e => (P.pow8 (ikE.eval ρ)).take 32 == (P.pow8 e.2.2.1).take 32,
    findML_pure _ _, fun hne => List.find?_eq_none.mpr fun e he =>
      (pow8_beq_false_of_ne32 hP hne (hInv e (List.mem_of_mem_take he))).1 ▸ Bool.false_ne_true⟩

set_option linter.unusedSimpArgs false in
private theorem isAdvRegC_eval_pure (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (asE : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32))))
    (pkE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)) (ρ : Env Γ)
    (hInv : ∀ a ∈ asE.eval ρ, ∃ sk, a.2 = P.x25519Base sk) :
    ∃ r : Bool, (isAdvRegC (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel asE pkE).eval ρ = pure r ∧ ((pkE.eval ρ).length ≠ 32 → r = false) := by
  simp only [isAdvRegC, letV, bindV, anyMV, Hooks, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind]
  exact anyML_pow8_eval_pure hP (fun a => a.2) false _ _ fun a ha => hInv a (List.mem_of_mem_take ha)

set_option linter.unusedSimpArgs false in
private theorem isGameSpkCFuel_eval_pure (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (bsE : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod (.prod .nat .nat) Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy)))
    (pkE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)) (ρ : Env Γ)
    (hInv : ∀ b ∈ bsE.eval ρ, ∃ sk, b.2.2.1 = P.x25519Base sk) :
    ∃ r : Bool, (isGameSpkCFuel (S := S) (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel bsE pkE).eval ρ = pure r ∧ ((pkE.eval ρ).length ≠ 32 → r = false) := by
  simp only [isGameSpkCFuel, letV, bindV, anyMV, Hooks, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind, beSpkPk]
  exact anyML_pow8_eval_pure hP (fun b => b.2.2.1) true _ _ fun b hb => hInv b (List.mem_of_mem_take hb)

set_option linter.unusedSimpArgs false in
private theorem isGameOpkCFuel_eval_pure (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (osE : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod (.prod .nat (.prod .nat .nat)) Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy)))
    (pkE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)) (ρ : Env Γ)
    (hInv : ∀ o ∈ osE.eval ρ, ∃ sk, o.2.2.1 = P.x25519Base sk) :
    ∃ r : Bool, (isGameOpkCFuel (S := S) (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel osE pkE).eval ρ = pure r ∧ ((pkE.eval ρ).length ≠ 32 → r = false) := by
  simp only [isGameOpkCFuel, letV, bindV, anyMV, Hooks, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind, oePk]
  exact anyML_pow8_eval_pure hP (fun o => o.2.2.1) true _ _ fun o ho => hInv o (List.mem_of_mem_take ho)

set_option linter.unusedSimpArgs false in
private theorem koskBundleOkCFuel_eval_false_of_bad (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
    (hInv : BaseKeysInv P (stE.eval ρ))
    (hBad : ¬ ((bndE.eval ρ).1.length = 32 ∧ (bndE.eval ρ).2.2.1.length = 32 ∧
      ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32)) :
    (koskBundleOkCFuel (S := S) (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stE bndE).eval ρ = pure false := by
  dsimp only [koskBundleOkCFuel, letV, bindV, Comp.eval, Expr.eval, env_get_zero, env_get_succ]
  rw [pure_bind]
  let τ0 : Ty (e2eSig ℓ) := .prod (e2eKeyIndStateTy ℓ S) CryptoVerification.E2E.Costed.bundleT
  let sb : Var (τ0 :: Γ) τ0 := .zero
  let ρ0 : Env (τ0 :: Γ) := .cons (t := τ0) (stE.eval ρ, bndE.eval ρ) ρ
  let τIk : Ty (e2eSig ℓ) := .opt (.prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy)
  obtain ⟨hIk?, hhIk, hhIkBad⟩ := findHonestCFuel_eval_pure (S := S) (I₀ := I₀) hP nFuel
    (stPrin (.fst (v sb))) (bndIkB (.snd (v sb))) ρ0
    (by simp only [stPrin, eval_v_refl, Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.1)
  rw [hhIk, pure_bind]
  obtain ⟨aIk, haIk, haIkBad⟩ := isAdvRegC_eval_pure (I₀ := I₀) hP nFuel
    (stAdv (.fst (v sb))) (bndIkB (.snd (v sb))) (.cons (t := τIk) hIk? ρ0)
    (by simp only [stAdv, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.2.2.2)
  rw [haIk, pure_bind]
  obtain ⟨gSpk, hgSpk, hgSpkBad⟩ := isGameSpkCFuel_eval_pure (S := S) (I₀ := I₀) hP nFuel
    (stSpk (.fst (v sb))) (bndSpkB (.snd (v sb))) (.cons (t := .bool) aIk (.cons (t := τIk) hIk? ρ0))
    (by simp only [stSpk, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.2.1)
  rw [hgSpk, pure_bind]
  obtain ⟨aSpk, haSpk, haSpkBad⟩ := isAdvRegC_eval_pure (I₀ := I₀) hP nFuel
    (stAdv (.fst (v sb))) (bndSpkB (.snd (v sb)))
    (.cons (t := .bool) gSpk (.cons (t := .bool) aIk (.cons (t := τIk) hIk? ρ0)))
    (by simp only [stAdv, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.2.2.2)
  rw [haSpk, pure_bind]
  let ρ4 := Env.cons (t := .bool) aSpk (.cons (t := .bool) gSpk (.cons (t := .bool) aIk (.cons (t := τIk) hIk? ρ0)))
  have hOpk : ∃ okOpk : Bool,
      (caseOptV (bndOpkB (.snd (v sb))) (.ret (.bool true)) (fun opk =>
        bindV (isGameOpkCFuel (S := S) (Hooks ℓ P C K decT encT I₀) nFuel (stOpk (.fst (v sb))) (.snd (v opk))) fun gOpk =>
        bindV (isAdvRegC (Hooks ℓ P C K decT encT I₀) nFuel (stAdv (.fst (v sb))) (.snd (v opk))) fun aOpk =>
          .ret (orE (v gOpk) (v aOpk)))).eval ρ4 = pure okOpk ∧
      ((¬ ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32) → okOpk = false) := by
    simp only [caseOptV, Comp.eval, Expr.eval, bndOpkB, eval_v_cons, eval_v_refl, Env.get, env_get_zero, ρ4, ρ0, sb]
    rcases (bndE.eval ρ).2.2.2.2.1 with _ | ⟨oid, opkPk⟩
    · exact ⟨true, rfl, fun h => absurd (by simp) h⟩
    · dsimp only [bindV, Comp.eval]
      let τOpk : Ty (e2eSig ℓ) := .prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)
      let vOpk : Var (τOpk :: .bool :: .bool :: .bool :: τIk :: τ0 :: Γ) τOpk := .zero
      obtain ⟨gOpk, hgOpk, hgOpkBad⟩ := isGameOpkCFuel_eval_pure (S := S) (I₀ := I₀) hP nFuel
        (stOpk (.fst (v sb))) (.snd (v vOpk)) (.cons (t := τOpk) (oid, opkPk) ρ4)
        (by simp only [stOpk, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, ρ4, ρ0, sb]; exact hInv.2.2.1)
      rw [hgOpk, pure_bind]
      obtain ⟨aOpk, haOpk, haOpkBad⟩ := isAdvRegC_eval_pure (I₀ := I₀) hP nFuel
        (stAdv (.fst (v sb))) (.snd (v vOpk)) (.cons (t := .bool) gOpk (.cons (t := τOpk) (oid, opkPk) ρ4))
        (by simp only [stAdv, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, ρ4, ρ0, sb]; exact hInv.2.2.2)
      rw [haOpk, pure_bind]
      simp only [orE, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, env_get_succ]
      refine ⟨!(!gOpk && !aOpk), rfl, fun hNotAll => ?_⟩
      have hne : opkPk.length ≠ 32 := fun h32 => hNotAll fun o ho => by simp at ho; subst ho; exact h32
      rw [hgOpkBad hne, haOpkBad hne]; rfl
  obtain ⟨okOpk, hOpkEval, hOpkBad⟩ := hOpk
  dsimp only [bindV, sb, ρ4, ρ0] at hOpkEval; rw [hOpkEval, pure_bind]
  simp only [orE, isSomeE, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, env_get_succ]
  by_cases hik : (bndE.eval ρ).1.length = 32
  · by_cases hspk : (bndE.eval ρ).2.2.1.length = 32
    · rw [hOpkBad fun hall => hBad ⟨hik, hspk, hall⟩, Bool.and_false]
    · rw [hgSpkBad hspk, haSpkBad hspk]; simp
  · rw [hhIkBad hik, haIkBad hik]; simp

namespace Internal

set_option linter.unusedSimpArgs false in
theorem initiateCFuel_eval_bad (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
    (hInv : BaseKeysInv P (ρ.get stV))
    (hBad : ¬ ((bndE.eval ρ).1.length = 32 ∧ (bndE.eval ρ).2.2.1.length = 32 ∧
      ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32)) :
    (initiateCFuel (S := S) (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE uE bndE).eval ρ =
      pure (.inl (), ρ.get stV) := by
  unfold initiateCFuel; dsimp only [letV, Comp.eval, Expr.eval, env_get_zero, env_get_succ]; rw [pure_bind]
  split_ifs
  · simp only [rsE, rNoneE, eval_v_cons, eval_v_refl, Expr.eval]
  · dsimp only [caseOptV, Comp.eval, Expr.eval]
    rcases (eFind (min nFuel S.N_id) (stPrin (v stV)) fun p => natEqE (.fst (v p)) (.fst (.snd (v .zero)))).eval _ with _ | uFound
    · simp only [rsE, rNoneE, eval_v_cons, eval_v_refl, Expr.eval]
    · dsimp only [bindV, Comp.eval]
      let τSub : Ty (e2eSig ℓ) := .prod (CryptoVerification.E2E.Costed.sidT S) (.prod .nat CryptoVerification.E2E.Costed.bundleT)
      let sub : Var (τSub :: Γ) τSub := .zero
      let τPrin : Ty (e2eSig ℓ) := .prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy
      let ρ2 : Env (τPrin :: τSub :: Γ) :=
        .cons uFound (.cons (sidE.eval ρ, ((finValE (mkStepAPqxdhHooks ℓ P C K decT encT I₀) uE).eval ρ, bndE.eval ρ)) ρ)
      have hK := koskBundleOkCFuel_eval_false_of_bad (S := S) (C := C) (K := K) (Pt := Pt)
        (decT := decT) (encT := encT) (I₀ := I₀) hP nFuel (v stV) (.snd (.snd (v sub))) ρ2
        (by simp only [eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, env_get_succ, ρ2]; exact hInv)
        (by simp only [eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero, env_get_succ, ρ2, sub]; exact hBad)
      rw [hK, pure_bind]
      simp only [rsE, rNoneE, eval_v_cons, eval_v_refl, Expr.eval, Env.get, env_get_zero,
        Bool.not_false, ↓reduceIte, Comp.eval]

end Internal

private theorem recordRespCFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (rE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S))
    (ρ : Env Γ) {st'} (hInv : BaseKeysInv P (stE.eval ρ))
    (hst' : st' ∈ support ((recordRespCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stE rE).eval ρ)) : BaseKeysInv P st' := by
  unfold recordRespCFuel letV bindV at hst'
  p_rb hst'; p_b hst'; p_b hst'; p_setR hst' hInv

private theorem initPrin1KeyBFuel_pres_baseKeys (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((initPrin1KeyBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV uE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold initPrin1KeyBFuel letV bindV at hout
  p_rb hout; p_i hout hInv
  refine of_mem_support_bind_eval hout fun sec _ hout => ?_
  refine of_mem_support_bind_eval hout fun pk hpk hout => ?_
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  have hpk := x25519Base_of_mem_support hP (by
    simpa only [Hooks, mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
      eval_e2eCryptoOp, env_get_zero, env_get_succ] using hpk)
  refine ⟨fun e he => ?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  dsimp only [rsE, setPrinE, eLet, v, Ext.wk, Ext.refl, Ext.step, stPrin, Expr.eval, Env.get, env_get_zero, env_get_succ] at he
  exact (List.mem_cons.mp he).elim (fun h => h ▸ ⟨sec, hpk⟩) (hInv.1 e)

private theorem corruptBFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((corruptBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV uE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold corruptBFuel letV caseOptV at hout
  p_rb hout; p_o hout hInv
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  refine ⟨fun e he => ?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  dsimp only [rsE, setPrinE, eMap, peSetCorrE, peIkPk, eLet, v, Ext.wk, Ext.refl, Ext.step, stPrin,
    Expr.eval, env_get_zero, env_get_succ] at he
  exact mem_map_take_pres_baseKeys (fun p => p.2.2.1) _ (fun p => by split_ifs <;> rfl) _ _ hInv.1 e he

private theorem genSpkBFuel_pres_baseKeys (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((genSpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV uE jE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold genSpkBFuel letV caseOptV bindV at hout
  p_rb hout; p_i hout hInv; p_o hout hInv
  refine of_mem_support_bind_eval hout fun spkSk _ hout => ?_
  refine of_mem_support_bind_eval hout fun spkPk hspkPk hout => ?_
  p_b hout; p_b hout; p_b hout; p_b hout; p_b hout
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  have hpk := x25519Base_of_mem_support hP (by
    simpa only [Hooks, mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
      eval_e2eCryptoOp, env_get_zero, env_get_succ] using hspkPk)
  refine ⟨hInv.1, fun b hb => ?_, hInv.2.2.1, hInv.2.2.2⟩
  dsimp only [rsE, setSpkE, eLet, v, Ext.wk, Ext.refl, Ext.step, stSpk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hb
  exact (List.mem_cons.mp hb).elim (fun h => h ▸ ⟨spkSk, hpk⟩) (hInv.2.1 b)

private theorem genOpkBFuel_pres_baseKeys (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (oE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_opk))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((genOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV uE jE oE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold genOpkBFuel letV bindV at hout
  p_rb hout; p_i hout hInv
  refine of_mem_support_bind_eval hout fun opkSk _ hout => ?_
  refine of_mem_support_bind_eval hout fun opkPk hopkPk hout => ?_
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  have hpk := x25519Base_of_mem_support hP (by
    simpa only [Hooks, mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
      eval_e2eCryptoOp, env_get_zero, env_get_succ] using hopkPk)
  refine ⟨hInv.1, hInv.2.1, fun o ho => ?_, hInv.2.2.2⟩
  dsimp only [rsE, setOpkE, eLet, v, Ext.wk, Ext.refl, Ext.step, stOpk, Expr.eval, Env.get, env_get_zero, env_get_succ] at ho
  exact (List.mem_cons.mp ho).elim (fun h => h ▸ ⟨opkSk, hpk⟩) (hInv.2.2.1 o)

private theorem initiateCFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT)
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((initiateCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV sidE uE bndE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold initiateCFuel letV caseOptV bindV at hout
  p_rb hout; p_i hout hInv; p_o hout hInv; p_b hout; p_i hout hInv
  p_b hout; p_b hout; p_b hout; p_b hout; p_b hout; p_i hout hInv; p_b hout; p_o hout hInv
  p_b hout; p_b hout; p_b hout; p_b hout; p_b hout; p_b hout; p_b hout; p_b hout
  p_rb hout; p_rb hout; p_b hout; p_b hout; p_b hout; p_setS hout hInv

private theorem acceptOpkBFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (oE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_opk))
    (hdrE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((acceptOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV kE jE oE hdrE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold acceptOpkBFuel letV caseOptV bindV at hout
  p_rb hout; p_i hout hInv; p_i hout hInv; p_b hout; p_i hout hInv
  p_o hout hInv; p_o hout hInv; p_o hout hInv; p_i hout hInv; p_rb hout; p_b hout; p_o hout hInv; p_b hout
  refine of_mem_support_bind_eval hout fun st2 hst2 hout => ?_
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  refine recordRespCFuel_pres_baseKeys (I₀ := I₀) nFuel _ _ _ ?_ hst2
  refine ⟨hInv.1, hInv.2.1, fun o ho => ?_, hInv.2.2.2⟩
  dsimp only [setAcceptOpkE, eMap, oeSetConsE, oePk, eLet, v, Ext.wk, Ext.refl, Ext.step, stOpk,
    Expr.eval, env_get_zero, env_get_succ] at ho
  exact mem_map_take_pres_baseKeys (fun o => o.2.2.1) _ (fun o => by split_ifs <;> rfl) _ _ hInv.2.2.1 o ho

private theorem acceptNoOpkBFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (lE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_no_opk))
    (hdrE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((acceptNoOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV kE jE lE hdrE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold acceptNoOpkBFuel letV caseOptV bindV at hout
  p_rb hout; p_i hout hInv; p_i hout hInv; p_b hout; p_i hout hInv
  p_o hout hInv; p_o hout hInv; p_rb hout; p_b hout; p_o hout hInv; p_b hout
  refine of_mem_support_bind_eval hout fun st2 hst2 hout => ?_
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  refine recordRespCFuel_pres_baseKeys (I₀ := I₀) nFuel _ _ _ ?_ hst2
  exact baseKeysInv_setAcceptNoOpkE (by
    dsimp only [v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]; exact hInv)

namespace Internal

theorem testBFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((testBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold testBFuel letV caseOptV at hout; p_rb hout; p_i hout hInv
  refine of_mem_support_caseOpt_eval hout
    (fun hout => by p_o hout hInv; p_setR hout hInv)
    fun _ hout => by p_setS hout hInv

end Internal

private theorem revealBFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((revealBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) nFuel stV sidE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold revealBFuel letV caseOptV at hout; p_rb hout
  refine of_mem_support_caseOpt_eval hout
    (fun hout => by p_o hout hInv; p_i hout hInv; p_setR hout hInv)
    fun _ hout => by p_i hout hInv; p_setS hout hInv

private theorem registerB_pres_baseKeys (hP : CryptoWellFormedPrimitivesδ P)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (skE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((registerB (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (Hooks ℓ P C K decT encT I₀) stV skE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold registerB letV bindV at hout
  p_rb hout; p_i hout hInv
  refine of_mem_support_bind_eval hout fun pk hpk hout => ?_
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  have hpk := x25519Base_of_mem_support hP (by
    simpa only [Hooks, mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
      eval_e2eCryptoOp, env_get_zero, env_get_succ] using hpk)
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun a ha => ?_⟩
  dsimp only [rsE, setAdvE, eLet, v, Ext.wk, Ext.refl, Ext.step, stAdv, Expr.eval, Env.get, env_get_zero, env_get_succ] at ha
  exact (List.mem_cons.mp ha).elim (fun h => h ▸ ⟨skE.eval ρ, hpk⟩) (hInv.2.2.2 a)

namespace Internal

theorem revealSpkBFuel_pres_baseKeys (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((revealSpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE).eval ρ)) : BaseKeysInv P out.2 := by
  unfold revealSpkBFuel letV caseOptV at hout
  p_rb hout; p_o hout hInv
  refine of_mem_support_ret_eval hout fun hEq => ?_; rw [hEq]
  refine ⟨hInv.1, fun b hb => ?_, hInv.2.2.1, hInv.2.2.2⟩
  dsimp only [rsE, setSpkE, eMap, beSetRevE, beSpkPk, eLet, v, Ext.wk, Ext.refl, Ext.step, stSpk,
    Expr.eval, env_get_zero, env_get_succ] at hb
  exact mem_map_take_pres_baseKeys (fun b => b.2.2.1) _ (fun b => by split_ifs <;> rfl) _ _ hInv.2.1 b hb

theorem pqxdh1KeyRealStepClampedC_pres_baseKeys (hP : CryptoWellFormedPrimitivesδ P) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) {out} (hInv : BaseKeysInv P (stE.eval ρ))
    (hout : out ∈ support ((pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT I₀ nAdv stE qE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG pqxdh1KeyRealBodyClampedG at hout
  p_rb hout; p_rb hout
  have hS : ∀ {Γ' : List (Ty (e2eSig ℓ))} {stV : Var Γ' (e2eKeyIndStateTy ℓ S)} {ρ' : Env Γ'},
      ρ'.get stV = stE.eval ρ → BaseKeysInv P (ρ'.get stV) := fun h => h ▸ hInv
  refine of_mem_support_caseSum_eval hout (fun _ hout => initPrin1KeyBFuel_pres_baseKeys hP nAdv _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => corruptBFuel_pres_baseKeys nAdv _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => genSpkBFuel_pres_baseKeys hP nAdv _ _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => genOpkBFuel_pres_baseKeys hP nAdv _ _ _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => by
    unfold initiateOpkBFuel at hout
    exact of_mem_support_ite_eval hout (fun h => by p_ret h hInv)
      (fun h => initiateCFuel_pres_baseKeys nAdv _ _ _ _ _ (hS rfl) h)) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => by
    unfold initiateNoOpkBFuel at hout
    exact of_mem_support_ite_eval hout (fun h => by p_ret h hInv)
      (fun h => initiateCFuel_pres_baseKeys nAdv _ _ _ _ _ (hS rfl) h)) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => acceptOpkBFuel_pres_baseKeys nAdv _ _ _ _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => acceptNoOpkBFuel_pres_baseKeys nAdv _ _ _ _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => testBFuel_pres_baseKeys nAdv _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => by unfold ro1KeyRealB bindV at hout; p_b hout; p_ret hout hInv) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => by unfold revealDh1KeyRealB at hout; p_ret hout hInv) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => revealBFuel_pres_baseKeys nAdv _ _ _ (hS rfl) hout) fun _ hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => registerB_pres_baseKeys hP _ _ _ (hS rfl) hout) fun _ hout => ?_
  exact revealSpkBFuel_pres_baseKeys nAdv _ _ _ _ (hS rfl) hout

end Internal

end StepBaseKeys

end GuardedQueryBoundsAndSim

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi
