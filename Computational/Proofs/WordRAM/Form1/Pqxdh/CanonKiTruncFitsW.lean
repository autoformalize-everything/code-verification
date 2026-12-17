/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.BlobLenReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# `compFitsW` Transfer Through `canonKiTruncC` (`CanonKiTruncFitsW`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (CodShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag
  widenRoom_64_2pow17_div9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthSigDdhQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (compFitsW_reSampC
  gsupp_coins_eq pqSigDdhToAuthC_leafOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag canonKiTruncC
  canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen
  CanonGuardInv WidenRoom compSim_mapQueryComp_inL exprFitsW_widenPBE exprFitsW_widenSigDom
  keyIndNativeSigDdhAns_canonGuardInv queriesIn_and)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe declLe_truncE_eval truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag
  pqSigDdhToAuthC_queriesIn_nonRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_opt_none layEnc_opt_some)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (layNoNat pqAuthSigDdhAnsBridge
  valFitsW_of_layNoNat)
open MainSecurity (Fits)
open ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)

/-! ## 1. `truncVal`, `MaxLeafLen`, `exprFitsW_truncE`, & `Lay` Bounds -/

@[expose] def truncVal : (t : Ty pqAtomicSig) → t.denote → t.denote
  | .base (.pbytes k), v => v.take k
  | .prod a b, v => (truncVal a v.1, truncVal b v.2)
  | .opt a, v => match v with | none => none | some x => some (truncVal a x)
  | _, v => v

theorem truncE_eval_eq_truncVal {Γ} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      (truncE t e).eval ρ = truncVal t (e.eval ρ)
  | .base b, _, _ => by cases b <;> rfl
  | .prod a b, e, ρ =>
    Prod.ext (truncE_eval_eq_truncVal a (.fst e) ρ) (truncE_eval_eq_truncVal b (.snd e) ρ)
  | .opt a, e, ρ => by
    rcases hv : e.eval ρ with _ | x
    · simp only [truncE, ReductionDsl.Expr.eval, hv, truncVal]
    · simp only [truncE, ReductionDsl.Expr.eval, hv, truncVal, truncE_eval_eq_truncVal a (.var .zero)]
      rfl
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .sum _ _, _, _ | .list _, _, _ | .tbl _, _, _ => rfl

theorem declLe_truncVal (t : Ty pqAtomicSig) (v : t.denote) : DeclLe t (truncVal t v) := by
  have h := declLe_truncE_eval t (.var .zero : Expr pqAtomicOps [t] t) (.cons v .nil)
  rwa [truncE_eval_eq_truncVal] at h

@[expose] def MaxLeafLen (B : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes _), v => List.length (α := UInt8) v ≤ B
  | .prod a b, v => MaxLeafLen B a v.1 ∧ MaxLeafLen B b v.2
  | .opt a, v => ∀ x, v = some x → MaxLeafLen B a x
  | _, _ => True

theorem MaxLeafLen.mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ {t : Ty pqAtomicSig} {v : t.denote}, MaxLeafLen B₁ t v → MaxLeafLen B₂ t v
  | .base b, _, hv => by cases b with | pbytes _ => exact hv.trans hB | _ => trivial
  | .prod _ _, _, hv => ⟨MaxLeafLen.mono hB hv.1, MaxLeafLen.mono hB hv.2⟩
  | .opt _, _, hv => fun x hx => MaxLeafLen.mono hB (hv x hx)
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .sum _ _, _, _ | .list _, _, _ | .tbl _, _, _ => trivial

theorem exprFitsW_truncE {w B : ℕ} (hB : WidenRoom w B) {Γ} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprFitsW w sEnc e ρ → MaxLeafLen B t (e.eval ρ) → exprFitsW w sEnc (truncE t e) ρ
  | .base b, e, ρ, he, hl => by
    cases b with
    | pbytes k =>
      have htk := List.length_take_le' k.val (e.eval ρ)
      have hle : (e.eval ρ).length ≤ B := hl
      refine ⟨he, ?_, lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hB.1⟩
      · show Fits w (sEnc (S := pqAtomicSig) (.pbytes k) ((e.eval ρ).take k)).length
        rw [sEnc_pbytes_length]; exact lt_of_le_of_lt (by omega) hB.2
      · change ((e.eval ρ).length + 31) / 32 + 1 + (((e.eval ρ).take k).length + 31) / 32 + 1 + 1 ≤ _
        omega
    | _ => exact he
  | .prod a b, e, ρ, he, hl =>
    ⟨exprFitsW_truncE hB a (.fst e) ρ he hl.1, exprFitsW_truncE hB b (.snd e) ρ he hl.2⟩
  | .opt a, e, ρ, he, hl => ⟨he, by
    rcases hv : e.eval ρ with _ | x
    · trivial
    · exact exprFitsW_truncE hB a (.var .zero) (.cons x ρ) trivial (hl x hv)⟩
  | .unit, _, _, he, _ | .bool, _, _, he, _ | .nat, _, _, he, _ | .sum _ _, _, _, he, _
  | .list _, _, _, he, _ | .tbl _, _, _, he, _ => he

theorem maxLeafLen_of_layNoNat :
    ∀ {t} (L : Lay t), layNoNat L = true →
      ∀ (v : t.denote) {cap : ℕ}, (layEnc sEnc L v).length ≤ cap → MaxLeafLen (cap / 9) t v
  | _, .unit, _, _, _, _ | _, .bool, _, _, _, _ | _, .sum _ _, _, _, _, _ => trivial
  | _, .base b _, _, v, _, hcap => by
    cases b with
    | pbytes _ =>
      simp only [layEnc, sEnc_pbytes_length] at hcap
      change List.length (α := UInt8) v ≤ _
      omega
    | _ => trivial
  | _, .opt L, hno, _, _, hcap => fun x hx => by
    subst hx
    rw [layEnc_opt_some, List.length_cons] at hcap
    exact maxLeafLen_of_layNoNat L hno x (by omega)
  | _, .prod L M, hno, v, _, hcap => by
    have ⟨hL, hM⟩ := Bool.and_eq_true_iff.1 hno
    simp only [layEnc, List.length_append] at hcap
    exact ⟨maxLeafLen_of_layNoNat L hL v.1 (by omega), maxLeafLen_of_layNoNat M hM v.2 (by omega)⟩

theorem layEnc_truncVal_le_of_layNoNat :
    ∀ {t} (L : Lay t), layNoNat L = true →
      ∀ (v : t.denote), (layEnc sEnc L (truncVal t v)).length ≤ (layEnc sEnc L v).length
  | _, .unit, _, _ | _, .bool, _, _ | _, .sum _ _, _, _ => le_rfl
  | _, .base b _, _, v => by
    cases b with
    | pbytes k =>
      simp only [layEnc, truncVal, sEnc_pbytes_length]
      have := List.length_take_le' k.val v
      omega
    | _ => exact le_rfl
  | _, .opt _, _, none => by rw [truncVal, layEnc_opt_none]
  | _, .opt L, hno, some a => by
    simp only [truncVal, layEnc_opt_some, List.length_cons]
    exact Nat.add_le_add_right (layEnc_truncVal_le_of_layNoNat L hno a) 1
  | _, .prod L M, hno, v => by
    have ⟨hL, hM⟩ := Bool.and_eq_true_iff.1 hno
    simp only [truncVal, layEnc, List.length_append]
    exact Nat.add_le_add (layEnc_truncVal_le_of_layNoNat L hL v.1)
      (layEnc_truncVal_le_of_layNoNat M hM v.2)

/-! ## 2. `WidenRoom` Monotonicity & Guard Predicates -/

theorem widenRoom_mono_w {w w' N : ℕ} (hw : 1 ≤ w) (hle : w ≤ w') (h : WidenRoom w N) :
    WidenRoom w' N := by
  induction hle with
  | refl => exact h
  | @step m hm ih =>
    refine ⟨?_, lt_of_lt_of_le ih.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))⟩
    show opFitsK * (m + 1) * (2 * ((N + 31) / 32 + 1) + 1) < 2 ^ (m + 1)
    rw [pow_succ']
    exact lt_of_le_of_lt
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have : w ≤ m := hm; omega : m + 1 ≤ 2 * m))).trans (le_of_eq (by ring)))
      (Nat.mul_lt_mul_of_pos_left ih.1 (by omega))

theorem widenRoom_of_ge64_keyIndAnsCap_div9 {w : ℕ} (hw : 64 ≤ w) :
    WidenRoom w (keyIndAnsCap / 9) := widenRoom_mono_w (by omega) hw widenRoom_64_2pow17_div9
theorem fits_of_ge64_keyIndAnsCap {w : ℕ} (hw : 64 ≤ w) : Fits w keyIndAnsCap :=
  Nat.pow_lt_pow_right (by omega) (by omega)

@[expose] def KiCodShort : (g : pqSigAndDdhIface.Tag) → (pqSigAndDdhIface.cod g).denote → Prop
  | .inl t, v => CodShort t v
  | .inr (.inl _), v => List.length (α := UInt8) v ≤ 64
  | .inr (.inr ()), _ => True
@[expose] def kiCodShortAns : AnsPred pqSigAndDdhIface := fun g _ y => KiCodShort g y
@[expose] def authDeclAns : AnsPred pqAuthSigAndDdhIface :=
  fun g _ y => KiTruncTag g → DeclLe (pqAuthSigAndDdhIface.cod g) y
@[expose] def authDeclNativeAns (A : AnsPred pqAuthSigAndDdhIface) : AnsPred pqAuthSigAndDdhIface :=
  fun g x y => A g x y ∧ (KiTruncTag g → DeclLe (pqAuthSigAndDdhIface.cod g) y)

/-! ## 3. Generic `compFitsW` Transfer Through `canonKiTruncC` -/

structure KiTruncLeafHyp (W : CanonWidths) (w : ℕ)
    (A_raw A_out : AnsPred pqAuthSigAndDdhIface) : Prop where
  inv : CanonGuardInv W A_out
  trunc_pres : ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g →
    ∀ x y, A_out g x y → A_raw g x (truncVal (pqAuthSigAndDdhIface.cod g) y)
  ddh_pres : ∀ x y, A_out (.inr (.inr ())) x y → A_raw (.inr (.inr ())) x y
  val_fits : ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g →
    ∀ x y, A_out g x y → ValFitsW w sEnc (pqAuthSigAndDdhIface.cod g) y
  leaf_room : ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g →
    ∃ B, WidenRoom w B ∧ ∀ x y, A_out g x y → MaxLeafLen B (pqAuthSigAndDdhIface.cod g) y

private theorem canonQuery_ans_of_inv (W : CanonWidths) (A_out : AnsPred pqAuthSigAndDdhIface)
    (hInv : CanonGuardInv W A_out) {Γ} : (g : pqAuthSigAndDdhIface.Tag) → KiTruncTag g →
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) → (ρ : Env Γ) →
    ∀ {y}, y ∈ gsupp pqAuthSigAndDdhIface A_out (wireEval (canonAuthSigDdhQuery W g e) ρ) →
    A_out g (e.eval ρ) y
  | .inl (.inl pt), _, _, _, y, hy => by
    cases pt with
    | sigSign m => exact hInv.sigSign m _ _ y (gsupp_query_inr_subset _ _ _ hy)
    | sigVerify m => exact hInv.sigVerify m _ _ y (gsupp_query_inr_subset _ _ _ hy)
    | hkdfDerive96 m => exact hInv.hkdf m _ _ y (gsupp_query_inr_subset _ _ _ hy)
    | _ => exact gsupp_query_inr_subset _ _ _ hy
  | .inr (.inl m), _, _, _, y, hy => hInv.sign m _ _ y (gsupp_query_inr_subset _ _ _ hy)
  | .inl (.inr _), hg, _, _, _, _ | .inr (.inr _), hg, _, _, _, _ => hg.elim

private theorem truncQ_gsupp_subset {Γ} (W : CanonWidths) {w : ℕ}
    (A_raw A_out : AnsPred pqAuthSigAndDdhIface) (hH : KiTruncLeafHyp W w A_raw A_out)
    (g : pqAuthSigAndDdhIface.Tag) (hg : NonRootSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface A_out (wireEval (canonKiTruncQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface A_raw (wireEval (.query g e) ρ) := by
  intro z hz
  have hT : KiTruncTag g → z ∈ gsupp pqAuthSigAndDdhIface A_out
      (wireEval (truncQ (canonAuthSigDdhQuery W g e)) ρ) →
      z ∈ gsupp pqAuthSigAndDdhIface A_raw (wireEval (.query g e) ρ) := fun hk hz' => by
    obtain ⟨y, hy, hzp⟩ := mem_gsupp_bind hz'
    have hzeq := mem_gsupp_pure hzp
    rw [truncE_eval_eq_truncVal] at hzeq
    subst hzeq
    exact mem_gsupp_query _ _ _ _
      (hH.trunc_pres g hk (e.eval ρ) y (canonQuery_ans_of_inv W A_out hH.inv g hk e ρ hy))
  rcases g with (_ | _) | (_ | ⟨⟩)
  · exact hT trivial hz
  · exact hg.elim
  · exact hT trivial hz
  · exact mem_gsupp_query _ _ _ z (hH.ddh_pres _ z (gsupp_query_inr_subset _ _ _ hz))

private theorem canonKiTruncQuery_fitsW_gen {W : CanonWidths} {w N : ℕ}
    {A_raw A_out : AnsPred pqAuthSigAndDdhIface} (hH : KiTruncLeafHyp W w A_raw A_out)
    (hN : WidenRoom w N) {Γ} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g ∧ NonRootSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hq : AuthSigDdhArgLen N g (e.eval ρ)) (hf : compFitsW w sEnc A_raw (.query g e) ρ) :
    compFitsW w sEnc A_out (canonKiTruncQuery W g e) ρ := by
  have trunc_step (hk : KiTruncTag g) (hC : compFitsW w sEnc A_out (canonAuthSigDdhQuery W g e) ρ) :
      compFitsW w sEnc A_out (truncQ (canonAuthSigDdhQuery W g e)) ρ := by
    obtain ⟨B, hB, hM⟩ := hH.leaf_room g hk
    refine ⟨hC, fun y hy => ?_⟩
    have hyA := canonQuery_ans_of_inv W A_out hH.inv g hk e ρ hy
    exact ⟨hH.val_fits g hk _ y hyA, exprFitsW_truncE hB _ (.var .zero) (.cons y ρ) trivial (hM _ y hyA)⟩
  have hV (hk : KiTruncTag g) y (hy : A_out g (e.eval ρ) y) := hH.val_fits g hk _ y hy
  rcases g with (pt | _) | (m | ⟨⟩)
  · refine trunc_step trivial ?_
    cases pt with
    | sigSign m =>
      exact ⟨exprFitsW_widenSigDom hN hg.1 e ρ hf.1 hq, fun y hy => hV trivial y (hH.inv.sigSign m _ _ y hy)⟩
    | sigVerify m =>
      exact ⟨exprFitsW_widenSigDom hN hg.1 e ρ hf.1 hq, fun y hy => hV trivial y (hH.inv.sigVerify m _ _ y hy)⟩
    | hkdfDerive96 m =>
      exact ⟨exprFitsW_widenPBE hN hg.1 e ρ hf.1 hq, fun y hy => hV trivial y (hH.inv.hkdf m _ _ y hy)⟩
    | _ => exact ⟨hf.1, fun y hy => hV trivial y hy⟩
  · exact hg.2.elim
  · exact trunc_step trivial ⟨exprFitsW_widenPBE hN hg.1 e ρ hf.1 hq,
      fun y hy => hV trivial y (hH.inv.sign m _ _ y hy)⟩
  · exact ⟨hf.1, fun y hy => hf.2 y (hH.ddh_pres _ y hy)⟩

private theorem kiTruncLeafHyp_of_layCap (W : CanonWidths) {w : ℕ}
    {A_raw A_out : AnsPred pqAuthSigAndDdhIface} (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hInv : CanonGuardInv W A_out)
    (hTr : ∀ g, KiTruncTag g → ∀ x y, A_out g x y → A_raw g x (truncVal _ y))
    (hDdh : ∀ x y, A_out (.inr (.inr ())) x y → A_raw (.inr (.inr ())) x y)
    (hLen : ∀ g, KiTruncTag g → ∀ x y, A_out g x y →
      (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤ capG g)
    (hCapF : ∀ g, KiTruncTag g → Fits w (capG g))
    (hCapR : ∀ g, KiTruncTag g → WidenRoom w (capG g / 9)) :
    KiTruncLeafHyp W w A_raw A_out where
  inv := hInv
  trunc_pres := hTr
  ddh_pres := hDdh
  val_fits g hg x y hy :=
    valFitsW_of_layNoNat _ (pqAuthSigDdhAnsBridge.noNat g) y
      (lt_of_le_of_lt (hLen g hg x y hy) (hCapF g hg))
  leaf_room g hg := ⟨capG g / 9, hCapR g hg, fun x y hy =>
    maxLeafLen_of_layNoNat _ (pqAuthSigDdhAnsBridge.noNat g) y (hLen g hg x y hy)⟩

theorem kiTruncLeafHyp_nativeAnsAG_decl (W : CanonWidths) {w : ℕ}
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, KiTruncTag g → capG (canonAuthSigDdhTag W g) ≤ capG g)
    (hCapF : ∀ g, KiTruncTag g → Fits w (capG g))
    (hCapR : ∀ g, KiTruncTag g → WidenRoom w (capG g / 9)) :
    KiTruncLeafHyp W w (authDeclNativeAns (nativeAnsAG pqAuthSigDdhAnsBridge capG))
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) :=
  kiTruncLeafHyp_of_layCap W capG
    { sigSign := fun m _ _ _ hy => hy.trans (hCap (.inl (.inl (.sigSign m))) trivial)
      sigVerify := fun m _ _ _ hy => hy.trans (hCap (.inl (.inl (.sigVerify m))) trivial)
      hkdf := fun m _ _ _ hy => hy.trans (hCap (.inl (.inl (.hkdfDerive96 m))) trivial)
      sign := fun m _ _ _ hy => hy.trans (hCap (.inr (.inl m)) trivial) }
    (fun g _ _ y hy =>
      ⟨(layEnc_truncVal_le_of_layNoNat _ (pqAuthSigDdhAnsBridge.noNat g) y).trans hy,
        fun _ => declLe_truncVal _ y⟩)
    (fun _ _ hy => ⟨hy, fun h => h.elim⟩) (fun _ _ _ _ hy => hy) hCapF hCapR

private theorem keyIndNativeSigDdhAns_to_layLen {cap : ℕ} {g : pqAuthSigAndDdhIface.Tag}
    (hg : KiTruncTag g) {x y} (hy : keyIndNativeSigDdhAns cap g x y) :
    (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤ cap := by
  rcases g with (_ | _) | (_ | ⟨⟩) <;> first | exact hy | exact hg.elim

theorem authPullA_authDeclAns_eq : authPullA authDeclAns = kiCodShortAns := by
  funext g x y
  rcases g with pt | (_ | ⟨⟩)
  · cases pt <;> simp [authPullA, authDeclAns, kiCodShortAns, KiCodShort, KiTruncTag, DeclLe, CodShort]
  · change ((True → List.length y ≤ 64) = (List.length y ≤ 64))
    simp
  · simp [authPullA, authDeclAns, kiCodShortAns, KiCodShort, KiTruncTag]

section Transfer
variable (f : SampFn pqAuthSigAndDdhIface)
  (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x)) (W : CanonWidths)
include hfs

theorem compFitsW_canonKiTruncReSamp_auth {w N : ℕ} (A_raw A_out : AnsPred pqAuthSigAndDdhIface)
    (hH : KiTruncLeafHyp W w A_raw A_out) (hN : WidenRoom w N)
    {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange W) (pqSigDdhToAuthC c)) (ρ : Env Γ)
    (hq : compQFit A_raw (AuthSigDdhArgLen N) (pqSigDdhToAuthC c) ρ)
    (hc : compFitsW w sEnc (authPullA A_raw) c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface f) w sEnc A_out
      (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))) ρ :=
  compFitsW_reSampC f hfs w sEnc A_out _ ρ
    (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK.CompSim.fitsW_args
      (L := fun {Γ' t'} (c₁ c₂ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ' t') =>
        (∀ ρ', gsupp pqAuthSigAndDdhIface A_out (wireEval c₂ ρ') ⊆
          gsupp pqAuthSigAndDdhIface A_raw (wireEval c₁ ρ')) ∧
        (∀ ρ', compQFit A_raw (AuthSigDdhArgLen N) c₁ ρ' →
          compFitsW w sEnc A_raw c₁ ρ' → compFitsW w sEnc A_out c₂ ρ'))
      w sEnc A_raw A_out (AuthSigDdhArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
      (compSim_mapQueryComp_inL (fun g e => canonKiTruncQuery W g e) _
        (fun _ _ => ⟨fun _ _ hy => by
          rw [wireEval, gsupp_coins_eq] at hy ⊢
          exact hy, fun _ _ hf => hf⟩)
        (fun g hg e => ⟨fun ρ' => truncQ_gsupp_subset W A_raw A_out hH g hg.2 e ρ',
          fun ρ' hq' hf' => canonKiTruncQuery_fitsW_gen hH hN g hg e ρ' hq' hf'⟩)
        _ (queriesIn_and _ hR (pqSigDdhToAuthC_queriesIn_nonRoot c))) ρ hq
      ((pqSigDdhToAuthC_leafOK w sEnc (authPullA A_raw) A_raw (fun g _ =>
        ⟨fun _ y hy => by rcases g with _ | (_ | ⟨⟩) <;> exact mem_gsupp_query _ _ _ y (gsupp_query_inr_subset _ _ _ hy),
         fun _ hf => by rcases g with _ | (_ | ⟨⟩) <;> exact hf⟩) c).2 ρ hc))

theorem compFitsW_canonKiTruncReSamp_of_authQFit {w cap N : ℕ} (hcapF : Fits w cap)
    (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w N)
    {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange W) (pqSigDdhToAuthC c)) (ρ : Env Γ)
    (hq : compQFit authDeclAns (AuthSigDdhArgLen N) (pqSigDdhToAuthC c) ρ)
    (hc : compFitsW w sEnc kiCodShortAns c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface f) w sEnc (keyIndNativeSigDdhAns cap)
      (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))) ρ :=
  compFitsW_canonKiTruncReSamp_auth f hfs W authDeclAns (keyIndNativeSigDdhAns cap)
    (kiTruncLeafHyp_of_layCap W (fun _ => cap) (keyIndNativeSigDdhAns_canonGuardInv W cap)
      (fun _ _ _ y _ _ => declLe_truncVal _ y) (fun _ _ _ => False.elim)
      (fun _ hg _ _ hy => keyIndNativeSigDdhAns_to_layLen hg hy)
      (fun _ _ => hcapF) (fun _ _ => hcapR))
    hN c hR ρ hq (by rwa [authPullA_authDeclAns_eq])
end Transfer

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
