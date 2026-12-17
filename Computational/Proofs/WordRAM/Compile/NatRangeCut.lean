/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compRename` in the statement of `sok_rename`)
public import Computational.Proofs.SignalPqxdh.AtomicLift
-- proof-setup: allow-public-import (`runAt2` in the statement of `sok_runAt2`)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
-- proof-setup: allow-public-import (`AEnv`, `Shp`, `NatReach` in the statements)
public import Computational.Proofs.WordRAM.Compile.NatRangeReach
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-! # Semantic value-range obligations with cuts (`NatRangeCut`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCut

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAtomicOps)
open Interface (exprFitsW wireEval AnsPred gsupp)
open Spec (compFitsW)
open GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open NatRange (aComp aComp_sound AEnv aExpr aExpr_sound Caps EnvSat envSat_cons IfHooks OpHooks
  Sat sat_mono Shp valFitsW_of_sat)
open Computational.Proofs.SignalPqxdh.AtomicLift (liftRen exprRename compRename exprRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2 ren2)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)

/-- Semantic value-range obligation: from `EnvSat ε`, `compFitsW` and outputs in `U`. -/
@[expose] def SOK {Γ : List (Ty S)} {t : Ty S} (ε : AEnv Γ) (c : Comp O I Γ t) (U : Shp t) : Prop :=
  ∀ ρ : Env Γ, EnvSat enc ε ρ →
    compFitsW w enc A c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Sat enc t U y

variable {w enc A}

theorem sok_of_aok (H : OpHooks O) (Gh : IfHooks I) (hH : H.Sound enc) (hS : Gh.SmpSound enc)
    (hA : Gh.AnsSound enc A) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ t}
    {U : Shp t} (hok : (aComp w H Gh ε c).2) (hle : Shp.Le t (aComp w H Gh ε c).1 U) :
    SOK w enc A ε c U := fun ρ hρ =>
  have h := aComp_sound w enc A H Gh hH hS hA c ε ρ hρ hok
  ⟨h.1, fun y hy => sat_mono enc t _ _ y hle (h.2 y hy)⟩

/-- Cut: a `bind` with a chosen intermediate shape `U₁` satisfying `Caps`. -/
theorem sok_bind {Γ : List (Ty S)} {a t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) t} {U : Shp t} (U₁ : Shp a) (hc : SOK w enc A ε c U₁)
    (hcap : Caps w a U₁) (hk : SOK w enc A (.cons U₁ ε) k U) : SOK w enc A ε (.bind c k) U :=
  fun ρ hρ => by
    obtain ⟨fc, sc⟩ := hc ρ hρ
    refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat enc w _ _ _ hcap (sc x hx),
      (hk _ (envSat_cons enc (sc x hx) hρ)).1⟩⟩, fun y hy => ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy; exact (hk _ (envSat_cons enc (sc x hx) hρ)).2 y hy

theorem sok_ite (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : Shp t} (hb : (aExpr w H ε b).2)
    (hc : SOK w enc A ε c U) (hd : SOK w enc A ε d U) : SOK w enc A ε (.ite b c d) U :=
  fun ρ hρ => by
    obtain ⟨fb, _⟩ := aExpr_sound w enc H hH b ε ρ hρ hb
    refine ⟨⟨fb, by split <;> [exact (hc ρ hρ).1; exact (hd ρ hρ).1]⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy; split at hy <;> [exact (hc ρ hρ).2 y hy; exact (hd ρ hρ).2 y hy]

theorem sok_caseSum (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a b t : Ty S}
    {ε : AEnv Γ} {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {U : Shp t} (he : (aExpr w H ε e).2)
    (hl : SOK w enc A (.cons (aExpr w H ε e).1.1 ε) l U)
    (hr : SOK w enc A (.cons (aExpr w H ε e).1.2 ε) r U) : SOK w enc A ε (.caseSum e l r) U :=
  fun ρ hρ => by
    obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
    refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
    · rcases hx : e.eval ρ with x | x <;> rw [hx] at se
      · exact (hl _ (envSat_cons enc se hρ)).1
      · exact (hr _ (envSat_cons enc se hρ)).1
    · simp only [wireEval] at hy; rcases hx : e.eval ρ with x | x <;> rw [hx] at se hy
      · exact (hl _ (envSat_cons enc se hρ)).2 y hy
      · exact (hr _ (envSat_cons enc se hρ)).2 y hy

theorem sok_caseOpt (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a t : Ty S}
    {ε : AEnv Γ} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {U : Shp t} (he : (aExpr w H ε e).2) (hn : SOK w enc A ε n U)
    (hs : SOK w enc A (.cons (show Shp a from (aExpr w H ε e).1) ε) s U) :
    SOK w enc A ε (.caseOpt e n s) U := fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with _ | x
    · exact (hn ρ hρ).1
    · rw [hx] at se; exact (hs _ (envSat_cons enc se hρ)).1
  · simp only [wireEval] at hy; rcases hx : e.eval ρ with _ | x
    · rw [hx] at hy; exact (hn ρ hρ).2 y hy
    · rw [hx] at se hy; exact (hs _ (envSat_cons enc se hρ)).2 y hy

theorem sok_ret (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {e : Expr O Γ t} {U : Shp t} (he : (aExpr w H ε e).2) (hle : Shp.Le t (aExpr w H ε e).1 U) :
    SOK w enc A ε (.ret e : Comp O I Γ t) U := fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  exact ⟨fe, fun _ hy => (mem_gsupp_pure hy) ▸ sat_mono enc t _ _ _ hle se⟩

theorem sok_findM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a : Ty S} {ε : AEnv Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {U : Shp (.opt a)}
    (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2)
    (hp : SOK w enc A (.cons (show Shp a from (aExpr w H ε l).1.2) ε) p ())
    (hle : Shp.Le a (aExpr w H ε l).1.2 U) : SOK w enc A ε (.findM K l p) U := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)).1⟩,
    fun y hy => ?_⟩
  simp only [wireEval] at hy; rcases y with _ | v
  · trivial
  · exact sat_mono enc a _ _ v hle (sl.2 v (List.mem_of_mem_take (GsuppFits.gsupp_findML_mem A _ _ v hy)))

theorem sok_anyM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a : Ty S} {ε : AEnv Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2)
    (hp : SOK w enc A (.cons (show Shp a from (aExpr w H ε l).1.2) ε) p ()) :
    SOK w enc A ε (.anyM K l p) () := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  exact ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)).1⟩,
    fun _ _ => trivial⟩

theorem sok_mapM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a b : Ty S}
    {ε : AEnv Γ} {K : Nat} {l : Expr O Γ (.list a)} {f : Comp O I (a :: Γ) b} {Uf : Shp b}
    {U : Shp (.list b)} (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2)
    (hf : SOK w enc A (.cons (show Shp a from (aExpr w H ε l).1.2) ε) f Uf)
    (hle : Shp.Le (.list b) ((min K (aExpr w H ε l).1.1 : Nat), Uf) U) :
    SOK w enc A ε (.mapM K l f) U := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  have hf' := fun x (hx : x ∈ (l.eval ρ).take K) => hf (.cons x ρ) (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
  refine ⟨⟨hK, fl, fun x hx => (hf' x hx).1⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy; obtain ⟨hlen, hm⟩ := GsuppFits.gsupp_mapML_mem A _ _ y hy
  exact sat_mono enc (.list b) _ _ y hle ⟨by rw [hlen, List.length_take]; exact min_le_min le_rfl sl.1,
    fun z hz => let ⟨x, hx, hz⟩ := hm z hz; (hf' x hx).2 z hz⟩

theorem sok_iter (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} {U : Shp t} (sh : Nat → Shp t)
    (hn : MainSecurity.Fits w n) (he : (aExpr w H ε e).2) (h0 : Shp.Le t (aExpr w H ε e).1 (sh 0))
    (hb : ∀ j, j < n → SOK w enc A (.cons (sh j) ε) body (sh (j + 1)))
    (hcap : ∀ j, j < n → Caps w t (sh j)) (hout : Shp.Le t (sh n) U) :
    SOK w enc A ε (.iter n e body) U := fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  have hinv : ∀ j ≤ n, ∀ y ∈ gsupp I A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      Sat enc t (sh j) y := fun j hj y hy => by
    have := GsuppFits.gsupp_iterM_fits A (fun B a => B ≤ n → Sat enc t (sh B) a) 1
      (fun a => wireEval body (.cons a ρ))
      (fun B a ha y hy hB => (hb B (by omega) _ (envSat_cons enc (ha (by omega)) hρ)).2 y hy)
      j 0 (e.eval ρ) (fun _ => sat_mono enc _ _ _ _ h0 se) y hy
    simpa using this (by simpa using hj)
  exact ⟨⟨hn, fe, fun j hj a ha => have hsa := hinv j (Nat.le_of_lt hj) a ha
      ⟨valFitsW_of_sat enc w _ _ _ (hcap j hj) hsa, (hb j hj _ (envSat_cons enc hsa hρ)).1⟩⟩,
    fun y hy => sat_mono enc _ _ _ _ hout (hinv n le_rfl y hy)⟩

theorem sok_foldM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t u : Ty S}
    {ε : AEnv Γ} {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u}
    {f : Comp O I (t :: u :: Γ) u} {U : Shp u} (sh : Nat → Shp u)
    (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2) (hz : (aExpr w H ε z).2)
    (h0 : Shp.Le u (aExpr w H ε z).1 (sh 0))
    (hb : ∀ j, j < min K (aExpr w H ε l).1.1 →
      SOK w enc A (.cons (show Shp t from (aExpr w H ε l).1.2) (.cons (sh j) ε)) f (sh (j + 1)))
    (hcap : ∀ j, j < min K (aExpr w H ε l).1.1 → Caps w u (sh j))
    (hout : ∀ j, j ≤ min K (aExpr w H ε l).1.1 → Shp.Le u (sh j) U) :
    SOK w enc A ε (.foldM K l z f) U := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  obtain ⟨fz, sz⟩ := aExpr_sound w enc H hH z ε ρ hρ hz
  have hstep := fun j x acc (hj : j < min K (aExpr w H ε l).1.1) hx hacc =>
    hb j hj (.cons x (.cons acc ρ)) (envSat_cons enc hx (envSat_cons enc hacc hρ))
  have hinv : ∀ xs, (∀ x ∈ xs, Sat enc _ (aExpr w H ε l).1.2 x) → xs.length ≤ min K (aExpr w H ε l).1.1 →
      ∀ y ∈ gsupp I A (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
        Sat enc _ (sh xs.length) y := fun xs hxs hl' y hy => by
    have := GsuppFits.gsupp_foldML_fits A (fun B b => B ≤ min K (aExpr w H ε l).1.1 → Sat enc _ (sh B) b)
      (fun x => Sat enc _ (aExpr w H ε l).1.2 x) 1 (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun B x b hx hb' b' hb'' hB => (hstep B x b (by omega) hx (hb' (by omega))).2 b' hb'')
      xs 0 (z.eval ρ) hxs (fun _ => sat_mono enc _ _ _ _ h0 sz) y hy
    simpa using this (by simpa using hl')
  have hsl : ∀ j, ∀ v ∈ (l.eval ρ).take j, Sat enc _ (aExpr w H ε l).1.2 v :=
    fun _ v hv => sl.2 v (List.mem_of_mem_take hv)
  refine ⟨⟨hK, fl, fz, fun j hj x hx acc hacc => ?_⟩, fun y hy => ?_⟩
  · have hjl : j < (l.eval ρ).length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hjm : j < min K (aExpr w H ε l).1.1 := by
      have : (l.eval ρ).length ≤ (aExpr w H ε l).1.1 := sl.1; omega
    have hsa := hinv _ (hsl j) (by rw [List.length_take]; omega) acc hacc
    rw [List.length_take, Nat.min_eq_left (by omega)] at hsa
    exact ⟨valFitsW_of_sat enc w _ _ _ (hcap j hjm) hsa, (hstep j x acc hjm (sl.2 x (List.mem_of_getElem? hx)) hsa).1⟩
  · simp only [wireEval] at hy
    have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by rw [List.length_take]; exact min_le_min le_rfl sl.1
    exact sat_mono enc _ _ _ _ (hout _ hlen) (hinv _ (hsl K) hlen y hy)

theorem sok_cons_le {Γ : List (Ty S)} {a t : Ty S} {ε : AEnv Γ} {c : Comp O I (a :: Γ) t}
    {U : Shp t} {s s' : Shp a} (hle : Shp.Le a s s') (h : SOK w enc A (.cons s' ε) c U) :
    SOK w enc A (.cons s ε) c U := fun (.cons v _) hρ => h _ ⟨sat_mono enc a _ _ v hle hρ.1, hρ.2⟩

theorem sok_out_le {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ t} {U U' : Shp t}
    (hle : Shp.Le t U U') (h : SOK w enc A ε c U) : SOK w enc A ε c U' := fun ρ hρ =>
  ⟨(h ρ hρ).1, fun y hy => sat_mono enc t _ _ y hle ((h ρ hρ).2 y hy)⟩

theorem lift_get {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    {ρ : Env Γ} {ρ' : Env Δ} (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) (x : u.denote) :
    ∀ {a} (v : Var (u :: Γ) a), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v := by
  intro _ v; cases v <;> simp [liftRen, Env.get, hρ]

variable (w enc) in
theorem exprFitsW_rename {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      exprFitsW w enc (exprRename ξ e) ρ' = exprFitsW w enc e ρ := by
  induction e <;> intro Δ ξ ρ ρ' hρ <;> simp only [exprRename, exprFitsW]
  case add a b iha ihb | cons a b iha ihb =>
    simp only [iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ, exprRename_eval b ξ ρ ρ' hρ]
  case sub iha ihb | lt iha ihb | eqN iha ihb | and iha ihb | pair iha ihb | take iha ihb
    | appendL iha ihb | tget iha ihb => simp only [iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  case mulK a iha | op a iha => simp only [iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  case divK iha | modK iha | not iha | fst iha | snd iha | inl iha | inr iha | some iha
    | len iha | tconst iha => simp only [iha ξ ρ ρ' hρ]
  case ite c _ _ ihc iha ihb =>
    simp only [ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ, exprRename_eval c ξ ρ ρ' hρ]
  case tset ihm ihi iha => simp only [ihm ξ ρ ρ' hρ, ihi ξ ρ ρ' hρ, iha ξ ρ ρ' hρ]
  case caseOpt e _ _ ihe ihn ihs =>
    simp only [ihe ξ ρ ρ' hρ, ihn ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with | none => rfl | some x => simp only [ihs _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case caseSum e _ _ ihe ihl ihr =>
    simp only [ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [ihl _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [ihr _ (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  case letE e _ ihe ihb =>
    simp only [ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ, ihb _ (.cons _ ρ) (.cons _ ρ') (lift_get ξ hρ _)]
  case findB l _ ihl ihp | anyB l _ ihl ihp | mapB l _ ihl ihp =>
    simp only [ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ, fun x => ihp _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case foldrB l z f ihl ihz ihf =>
    simp only [ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ,
      fun y a => exprRename_eval f _ (.cons y (.cons a ρ)) (.cons y (.cons a ρ')) (lift_get _ (lift_get ξ hρ a) y),
      fun y a => ihf _ (.cons y (.cons a ρ)) (.cons y (.cons a ρ')) (lift_get _ (lift_get ξ hρ a) y)]

theorem wireEval_rename {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) → wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c <;> intro Δ ξ ρ ρ' hρ <;> simp only [compRename, wireEval]
  case ret e | sample e => rw [exprRename_eval e ξ ρ ρ' hρ]
  case query e => rw [exprRename_eval e ξ ρ ρ' hρ]
  case bind ihc ihk => simp only [ihc ξ ρ ρ' hρ, fun x => ihk _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case ite b _ _ ihc ihd => simp only [exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  case caseOpt e _ _ ihn ihs =>
    rw [exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with | none => exact ihn ξ ρ ρ' hρ | some x => exact ihs _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  case caseSum e _ _ ihl ihr =>
    rw [exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => exact ihl _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    | inr y => exact ihr _ (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)
  case iter e _ ih | findM e _ ih | anyM e _ ih | mapM e _ ih =>
    simp only [exprRename_eval e ξ ρ ρ' hρ, fun x => ih _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case consumeFirstM l _ mk ihp =>
    simp only [exprRename_eval l ξ ρ ρ' hρ, fun x => ihp _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x),
      fun x => exprRename_eval mk _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case foldM l z _ ihf =>
    simp only [exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ,
      fun y a => ihf _ (.cons y (.cons a ρ)) (.cons y (.cons a ρ')) (lift_get _ (lift_get ξ hρ a) y)]

variable (w enc A) in
theorem compFitsW_rename {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      compFitsW w enc A (compRename ξ c) ρ' = compFitsW w enc A c ρ := by
  induction c <;> intro Δ ξ ρ ρ' hρ <;> simp only [compRename, compFitsW]
  case ret e => exact exprFitsW_rename w enc e ξ ρ ρ' hρ
  case sample e | query e => simp only [exprFitsW_rename w enc e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
  case bind c _ ihc ihk =>
    simp only [ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ, fun x => ihk _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case ite b _ _ ihc ihd =>
    simp only [exprFitsW_rename w enc b ξ ρ ρ' hρ, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  case caseOpt e _ _ ihn ihs =>
    simp only [exprFitsW_rename w enc e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp only [ihn ξ ρ ρ' hρ]
    | some x => simp only [ihs _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case caseSum e _ _ ihl ihr =>
    simp only [exprFitsW_rename w enc e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [ihl _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [ihr _ (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  case iter e body ihb =>
    simp only [exprFitsW_rename w enc e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ,
      fun x => ihb _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x),
      fun x => wireEval_rename (I := I) body _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case findM l _ ihp | anyM l _ ihp | mapM l _ ihp =>
    simp only [exprFitsW_rename w enc l ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ,
      fun x => ihp _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case consumeFirstM l _ mk ihp =>
    simp only [exprFitsW_rename w enc l ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ,
      fun x => ihp _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x),
      fun x => exprFitsW_rename w enc mk _ (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  case foldM l z f ihf =>
    simp only [exprFitsW_rename w enc l ξ ρ ρ' hρ, exprFitsW_rename w enc z ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ,
      fun y a => ihf _ (.cons y (.cons a ρ)) (.cons y (.cons a ρ')) (lift_get _ (lift_get ξ hρ a) y),
      fun y a => wireEval_rename (I := I) f _ (.cons y (.cons a ρ)) (.cons y (.cons a ρ')) (lift_get _ (lift_get ξ hρ a) y)]

theorem sok_rename {Γ Δ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {ε' : AEnv Δ} {c : Comp O I Γ t}
    {U : Shp t} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (hε : ∀ ρ' : Env Δ, EnvSat enc ε' ρ' → ∃ ρ : Env Γ, EnvSat enc ε ρ ∧ ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v)
    (h : SOK w enc A ε c U) : SOK w enc A ε' (compRename ξ c) U := fun ρ' hρ' => by
  obtain ⟨ρ, hρ, hget⟩ := hε ρ' hρ'
  rw [compFitsW_rename w enc A c ξ ρ ρ' hget, wireEval_rename c ξ ρ ρ' hget]; exact h ρ hρ

theorem sok_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred I} (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig} {ε : AEnv Γ}
    {aE : Expr pqAtomicOps Γ a} {bE : Expr pqAtomicOps Γ b} {m : Comp pqAtomicOps I [a, b] r}
    {U : Shp r} (sA : Shp a) (sB : Shp b)
    (ha : (aExpr w H ε aE).2) (hla : Shp.Le a (aExpr w H ε aE).1 sA) (hcA : Caps w a sA)
    (hb : (aExpr w H ε bE).2) (hlb : Shp.Le b (aExpr w H ε bE).1 sB) (hcB : Caps w b sB)
    (hm : SOK w enc A (.cons sA (.cons sB .nil)) m U) : SOK w enc A ε (runAt2 aE bE m) U :=
  sok_bind sB (sok_ret H hH hb hlb) hcB (sok_bind sA
    (sok_rename (c := (.ret aE : Comp pqAtomicOps I Γ a)) (ε := ε) .succ
      (fun (.cons _ ρ) hρ' => ⟨ρ, hρ'.2, fun _ => rfl⟩) (sok_ret H hH ha hla)) hcA
    (sok_rename ren2 (fun (.cons x (.cons y _)) hρ' =>
      ⟨.cons x (.cons y .nil), envSat_cons enc hρ'.1 (envSat_cons enc (ε := .nil) hρ'.2.1 trivial), fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v) => nomatch v⟩) hm))

end Computational.Proofs.WordRAM.Compile.NatRangeCut
