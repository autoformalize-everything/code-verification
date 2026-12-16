/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmul -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist -- proof-setup: allow-public-import

/-!
# Refinement of the Hoisted `AuthHs` Helpers (E8 Auth refine)

Each hoisted helper of `AuthHandshakeHoist` (A2) is related to its `AuthHs` original in two ways,
on the same state and the same arguments:

* **Advantage side** (`*_elim`): equal under pure primitive elimination `primElim0 P` (A1's
  `KeyIndPrimElim`); there `pow8` is a pure function, so hoisting is invisible.
* **Query-bound side** (`*_emul`): the hoisted helper is trace-emulated (`QueryEmul.Emul`) by the
  original up to `pow8` primitive queries (`pow8Q`). The hoisted `pow8 pk` is matched by `left`; each
  of the original's per-iteration `pow8 pk` re-queries is answered (`right`) with the hoisted value.
  Hence every query bound of the original on queries other than `pow8` transfers
  (`Emul.isQueryBoundP`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives PrimBaseSpec PrimQuery Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PTag B)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy preKeyBundleTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext v bindV letV caseOptV findMV anyMV
  findHonestC findHonestHC isGameSpkC isGameSpkHC isGameOpkC isGameOpkHC
  koskBundleOkPowsC koskBundleOkPowsHC resolveSigPkC resolveSigPkHC honestPeerC honestPeerHC
  bundleLenOkE natEq buIkB buSpkB buPqspkB buSpkSig buPqspkSig encEC encKEM eCaseOpt eAny
  stSpks sbSpkPk sbPqspkPk extractC extractB5C extractHC)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul)
open Computational.Proofs.ReductionDsl.QueryEmul.Emul (SkipOnly)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  simulateQ_findML simulateQ_anyML findML_congr anyML_congr qPow8_eval_elim)

/-- `pow8` primitive queries of `PrimBaseSpec`. -/
@[expose] def pow8Q : ℕ ⊕ PrimQuery → Prop
  | .inr (.pow8 _) => True
  | _ => False

section Atoms

variable {Γ : List (Ty pqSig)}

theorem skipOnly_pow8 (e : Expr pqxdhOps Γ PTag.pow8.dom) (env : Env Γ) :
    SkipOnly pow8Q ((Comp.queryPrim PTag.pow8 e).eval env) := by
  simp only [Comp.queryPrim, Comp.eval]
  exact SkipOnly.query _ trivial _

theorem queryPrim_pow8_elim (P : Primitives) (e : Expr pqxdhOps Γ PTag.pow8.dom) (env : Env Γ) :
    simulateQ (primElim0 P) ((Comp.queryPrim PTag.pow8 e).eval env) = pure (P.pow8 (e.eval env)) :=
  qPow8_eval_elim P e env

end Atoms

section Helpers

variable (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)}

theorem findHonest_emul (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((findHonestHC S K st ik).eval env) ((findHonestC S K st ik).eval env) := by
  simp only [findHonestC, findHonestHC, letV, findMV, bindV, Comp.findBoundedM, Comp.eval, Comp.eval_letC]
  exact Emul.hoist_findML (skipOnly_pow8 _ _) (fun b hb _ =>
    Emul.right_bind (skipOnly_pow8 _ _) b hb (Emul.rfl' _)) fun _ => rfl

theorem findHonest_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((findHonestHC S K st ik).eval env) =
      simulateQ (primElim0 P) ((findHonestC S K st ik).eval env) := by
  simp only [findHonestC, findHonestHC, letV, findMV, bindV, Comp.findBoundedM, Comp.eval,
    Comp.eval_letC, simulateQ_bind, simulateQ_findML]; rfl

theorem isGameSpk_emul (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((isGameSpkHC S K st pk).eval env) ((isGameSpkC S K st pk).eval env) := by
  simp only [isGameSpkC, isGameSpkHC, letV, anyMV, bindV, Comp.anyBoundedM, Comp.eval, Comp.eval_letC]
  refine Emul.hoist_anyML (skipOnly_pow8 _ _) (fun b hb _ => ?_) fun _ => rfl
  exact Emul.right_bind_after (skipOnly_pow8 _ _) b hb fun _ => Emul.rfl' _

theorem isGameSpk_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((isGameSpkHC S K st pk).eval env) =
      simulateQ (primElim0 P) ((isGameSpkC S K st pk).eval env) := by
  simp only [isGameSpkC, isGameSpkHC, letV, anyMV, bindV, Comp.anyBoundedM, Comp.eval,
    Comp.eval_letC, simulateQ_bind, simulateQ_anyML]; rfl

theorem isGameOpk_emul (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((isGameOpkHC S K st pk).eval env) ((isGameOpkC S K st pk).eval env) := by
  simp only [isGameOpkC, isGameOpkHC, letV, anyMV, bindV, Comp.anyBoundedM, Comp.eval, Comp.eval_letC]
  refine Emul.hoist_anyML (skipOnly_pow8 _ _) (fun b hb _ => ?_) fun _ => rfl
  exact Emul.right_bind_after (skipOnly_pow8 _ _) b hb fun _ => Emul.rfl' _

theorem isGameOpk_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((isGameOpkHC S K st pk).eval env) =
      simulateQ (primElim0 P) ((isGameOpkC S K st pk).eval env) := by
  simp only [isGameOpkC, isGameOpkHC, letV, anyMV, bindV, Comp.anyBoundedM, Comp.eval,
    Comp.eval_letC, simulateQ_bind, simulateQ_anyML]; rfl

theorem resolveSigPk_emul (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((resolveSigPkHC S K st ik).eval env) ((resolveSigPkC S K st ik).eval env) := by
  simp only [resolveSigPkC, resolveSigPkHC, letV, bindV, Comp.eval, Comp.eval_letC]
  exact (findHonest_emul S K st _ _).bind fun _ _ h => h ▸ Emul.rfl' _

theorem resolveSigPk_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((resolveSigPkHC S K st ik).eval env) =
      simulateQ (primElim0 P) ((resolveSigPkC S K st ik).eval env) := by
  simp only [resolveSigPkC, resolveSigPkHC, letV, bindV, Comp.eval, Comp.eval_letC, simulateQ_bind]
  rw [findHonest_elim S K P st]

theorem honestPeer_emul (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((honestPeerHC S K st ik).eval env) ((honestPeerC S K st ik).eval env) := by
  simp only [honestPeerC, honestPeerHC, bindV, Comp.eval]
  exact (findHonest_emul S K st _ _).bind fun _ _ h => h ▸ Emul.rfl' _

theorem honestPeer_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((honestPeerHC S K st ik).eval env) =
      simulateQ (primElim0 P) ((honestPeerC S K st ik).eval env) := by
  simp only [honestPeerC, honestPeerHC, bindV, Comp.eval, simulateQ_bind]
  rw [findHonest_elim S K P st]

section Multi

variable {Γ₁ Γ₂ Γ₃ Γ₄ : List (Ty pqSig)}

theorem koskBundleOkPows_emul (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ) :
    Emul pow8Q (· = ·) ((koskBundleOkPowsHC S K st pows bu).eval env)
      ((koskBundleOkPowsC S K st pows bu).eval env) := by
  simp only [koskBundleOkPowsC, koskBundleOkPowsHC, bindV, caseOptV, Comp.caseOptC, Comp.eval]
  refine (findHonest_emul S K st _ _).bind fun _ _ hf => hf ▸ (Emul.rfl' _).bind fun _ _ ha => ha ▸
    (isGameSpk_emul S K st _ _).bind fun _ _ hg => hg ▸ (Emul.rfl' _).bind fun _ _ hc => hc ▸ ?_
  split
  next ho =>
    split
    · exact Emul.rfl' _
    · next ho' => exact absurd (ho.symm.trans ho') (by simp)
  next o ho =>
    split
    · next ho' => exact absurd (ho.symm.trans ho') (by simp)
    · next o' ho' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      exact (isGameOpk_emul S K st _ _).bind fun _ _ hg => hg ▸ Emul.rfl' _

theorem koskBundleOkPows_elim (P : Primitives) (st : Var Γ₁ authStateTy)
    (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ) :
    simulateQ (primElim0 P) ((koskBundleOkPowsHC S K st pows bu).eval env) =
      simulateQ (primElim0 P) ((koskBundleOkPowsC S K st pows bu).eval env) := by
  simp only [koskBundleOkPowsC, koskBundleOkPowsHC, bindV, caseOptV, Comp.caseOptC, Comp.eval, simulateQ_bind]
  rw [findHonest_elim S K P st]
  refine bind_congr fun _ => bind_congr fun _ => ?_
  rw [isGameSpk_elim S K P st]
  refine bind_congr fun _ => bind_congr fun _ => ?_
  split
  next ho =>
    split
    · rfl
    · next ho' => exact absurd (ho.symm.trans ho') (by simp)
  next o ho =>
    split
    · next ho' => exact absurd (ho.symm.trans ho') (by simp)
    · next o' ho' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      simp only [simulateQ_bind]
      rw [isGameOpk_elim S K P st]

private theorem bundleLenOkE_eval_true {Γ₀ : List (Ty pqSig)}
    (bu : Expr pqxdhOps Γ₀ preKeyBundleTy) (ρ : Env Γ₀) (h : (bundleLenOkE bu).eval ρ = true) :
    (bu.eval ρ).1.length = 32 ∧ (bu.eval ρ).2.2.1.length = 32 ∧
      (bu.eval ρ).2.2.2.2.2.2.1.length = 1568 ∧ (bu.eval ρ).2.2.2.1.length = 64 ∧
      (bu.eval ρ).2.2.2.2.2.2.2.length = 64 := by
  simp only [bundleLenOkE, natEq, Expr.boolAnd, Expr.bytesLen, Expr.litNat,
    buIkB, buSpkB, buPqspkB, buSpkSig, buPqspkSig, Expr.eval,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim_inl,
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1, of_decide_eq_true h.1.1.1.2,
    of_decide_eq_true h.1.1.2, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩

private theorem eval_bytesTakeK_eq {w k : ℕ+} {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B w)) (ρ : Env Γ₀) (h : (e.eval ρ).length = k) :
    (Expr.bytesTakeK k e).eval ρ = e.eval ρ := List.take_of_length_le h.le

private theorem eval_encEC_take32 {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 32) :
    (encEC (.bytesTakeK 32 e)).eval ρ = (encEC e).eval ρ :=
  congrArg (SignalPqxdh.TAG_EC_DJB :: ·) (List.take_of_length_le h.le)

private theorem eval_encKEM_take1568 {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 1568)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 1568) :
    (encKEM (.bytesTakeK 1568 e)).eval ρ = (encKEM e).eval ρ :=
  congrArg (SignalPqxdh.TAG_KYBER_1024 :: ·) (List.take_of_length_le h.le)

private theorem eval_widen_encEC_take32 {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 32) :
    (Expr.bytesWiden 33 1536 (encEC (.bytesTakeK 32 e))).eval ρ =
      (Expr.bytesWiden 33 1536 (encEC e)).eval ρ :=
  congrArg (SignalPqxdh.TAG_EC_DJB :: ·) (List.take_of_length_le h.le)

private theorem env_get_cons_step {τ σ : Ty pqSig} {Γ₀ Δ₀ : List (Ty pqSig)} [h : Ext Γ₀ Δ₀]
    (x : Var Γ₀ τ) (a : σ.denote) (ρ : Env Δ₀) :
    Env.get (.cons a ρ) ((@Ext.step Γ₀ Δ₀ σ h).wk x) = Env.get ρ (h.wk x) := rfl

private theorem extract_v1_eq (tpk : Var Γ₂ (B 32)) (bu : Var Γ₄ preKeyBundleTy)
    [Ext Γ₂ Δ] [Ext Γ₄ Δ] (env : Env Δ) (p₁ : (Ty.opt .nat).denote)
    (hSpk : ((v bu).eval env).2.2.1.length = 32) (hS1 : ((v bu).eval env).2.2.2.1.length = 64) :
    (Comp.queryPrim (.sigVerify 33) (.pair (v tpk) (.pair (encEC (.bytesTakeK 32 (buSpkB (v bu))))
      (.bytesTakeK 64 (buSpkSig (v bu)))))).eval (.cons p₁ env) =
    (Comp.queryPrim (.sigVerify 33) (.pair (v tpk) (.pair (encEC (buSpkB (v bu))) (buSpkSig (v bu))))).eval
    (.cons p₁ env) := by
  rw [Comp.queryPrim, Comp.queryPrim]
  dsimp only [Comp.eval, Expr.eval]
  rw [eval_encEC_take32 (buSpkB (v bu)) _ (by simpa [buSpkB, v, Expr.eval, env_get_cons_step] using hSpk),
    eval_bytesTakeK_eq (buSpkSig (v bu)) _ (by simpa [buSpkSig, v, Expr.eval, env_get_cons_step] using hS1)]
  rfl

private theorem extract_v2_eq (tpk : Var Γ₂ (B 32)) (bu : Var Γ₄ preKeyBundleTy)
    [Ext Γ₂ Δ] [Ext Γ₄ Δ] (env : Env Δ) (p₁ : (Ty.opt .nat).denote) (v1₁ : (PTag.sigVerify 33).cod.denote)
    (hPq : ((v bu).eval env).2.2.2.2.2.2.1.length = 1568) (hS2 : ((v bu).eval env).2.2.2.2.2.2.2.length = 64) :
    (Comp.queryPrim (.sigVerify 1569) (.pair (v tpk) (.pair (encKEM (.bytesTakeK 1568 (buPqspkB (v bu))))
      (.bytesTakeK 64 (buPqspkSig (v bu)))))).eval (.cons v1₁ (.cons p₁ env)) =
    (Comp.queryPrim (.sigVerify 1569) (.pair (v tpk) (.pair (encKEM (buPqspkB (v bu))) (buPqspkSig (v bu))))).eval
    (.cons v1₁ (.cons p₁ env)) := by
  rw [Comp.queryPrim, Comp.queryPrim]
  dsimp only [Comp.eval, Expr.eval]
  rw [eval_encKEM_take1568 (buPqspkB (v bu)) _ (by simpa [buPqspkB, v, Expr.eval, env_get_cons_step] using hPq),
    eval_bytesTakeK_eq (buPqspkSig (v bu)) _ (by simpa [buPqspkSig, v, Expr.eval, env_get_cons_step] using hS2)]
  rfl

theorem extract_emul (tp : Var Γ₁ .nat) (tpk : Var Γ₂ (B 32)) (st : Var Γ₃ authStateTy)
    (bu : Var Γ₄ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) :
    Emul pow8Q (· = ·) ((extractHC S K tp tpk st bu).eval env)
      ((extractB5C S K tp tpk st bu).eval env) := by
  simp only [extractB5C, extractC, extractHC, Comp.iteC, bindV, Comp.eval]
  split_ifs with hOk
  swap
  · exact Emul.rfl' _
  obtain ⟨_, hSpk, hPq, hS1, hS2⟩ := bundleLenOkE_eval_true (v bu) env hOk
  refine (honestPeer_emul S K st _ _).bind fun p₁ _ hp => hp ▸ ?_
  rw [extract_v1_eq tpk bu env p₁ hSpk hS1]
  refine (Emul.rfl' _).bind fun v1₁ _ hv1 => hv1 ▸ ?_
  rw [extract_v2_eq tpk bu env p₁ v1₁ hPq hS2]
  refine (Emul.rfl' _).bind fun v2₁ _ hv2 => hv2 ▸ Emul.pure ?_
  cases p₁ with
  | none => rfl
  | some k =>
    change (if _ then if _ then _ else if _ then _ else none else none) =
      (if _ then if _ then _ else if _ then _ else none else none)
    split_ifs
    · exact congrArg some (Prod.ext (eval_widen_encEC_take32 (buSpkB (v bu)) _ (by
        simpa [buSpkB, v, Expr.eval, env_get_cons_step] using hSpk))
        (eval_bytesTakeK_eq (buSpkSig (v bu)) _ (by simpa [buSpkSig, v, Expr.eval, env_get_cons_step] using hS1)))
    · exact congrArg some (Prod.ext (eval_encKEM_take1568 (buPqspkB (v bu)) _ (by
        simpa [buPqspkB, v, Expr.eval, env_get_cons_step] using hPq))
        (eval_bytesTakeK_eq (buPqspkSig (v bu)) _ (by simpa [buPqspkSig, v, Expr.eval, env_get_cons_step] using hS2)))
    · rfl
    · rfl

theorem extract_elim (P : Primitives) (tp : Var Γ₁ .nat) (tpk : Var Γ₂ (B 32))
    (st : Var Γ₃ authStateTy) (bu : Var Γ₄ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) :
    simulateQ (primElim0 P) ((extractHC S K tp tpk st bu).eval env) =
      simulateQ (primElim0 P) ((extractB5C S K tp tpk st bu).eval env) := by
  simp only [extractB5C, extractC, extractHC, Comp.iteC, bindV, Comp.eval]
  split_ifs with hOk
  swap
  · rfl
  obtain ⟨_, hSpk, hPq, hS1, hS2⟩ := bundleLenOkE_eval_true (v bu) env hOk
  simp only [simulateQ_bind]
  rw [honestPeer_elim S K P st]
  refine bind_congr fun p₁ => ?_
  rw [extract_v1_eq tpk bu env p₁ hSpk hS1]
  refine bind_congr fun v1₁ => ?_
  rw [extract_v2_eq tpk bu env p₁ v1₁ hPq hS2]
  refine bind_congr fun v2₁ => ?_
  congr 1
  congr 1
  cases p₁ with
  | none => rfl
  | some k =>
    change (if _ then if _ then _ else if _ then _ else none else none) =
      (if _ then if _ then _ else if _ then _ else none else none)
    split_ifs
    · exact congrArg some (Prod.ext (eval_widen_encEC_take32 (buSpkB (v bu)) _ (by
        simpa [buSpkB, v, Expr.eval, env_get_cons_step] using hSpk))
        (eval_bytesTakeK_eq (buSpkSig (v bu)) _ (by simpa [buSpkSig, v, Expr.eval, env_get_cons_step] using hS1)))
    · exact congrArg some (Prod.ext (eval_encKEM_take1568 (buPqspkB (v bu)) _ (by
        simpa [buPqspkB, v, Expr.eval, env_get_cons_step] using hPq))
        (eval_bytesTakeK_eq (buPqspkSig (v bu)) _ (by simpa [buPqspkSig, v, Expr.eval, env_get_cons_step] using hS2)))
    · rfl
    · rfl

end Multi

end Helpers

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
