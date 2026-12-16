/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import ProofLib.Solvers

/-!
# Canonicalizer + `reSampC` `compFitsW` Transfer for `pqAuthPrimIface` (`CanonAuthLeafOK`)

Untrusted, proof-side only (`std3` axioms only). Provides:
- `canonAuthSigDdhTag`, `nativeAnsAG_const_eq`, `nativeAnsAG_reSamp_eq`, `AuthSpqrKeyGuard`;
- Regime A `WidenRoom 64` witnesses (`widenRoom_64_*`);
- `gsupp_canonAuthPrimReSamp_subset`, `compFitsW_canonAuthPrimReSamp`, and
  `compFitsW_canonAuthPrimReSamp_const` across all 19 `AuthPTag`s.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicSort Comp Env Expr Iface Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths ansBridgeReSamp
  canonAuthPTag canonAuthPTagQuery canonAuthPrimC widenPBE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim compFitsW_reSampC
  gsupp_coins_eq gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen WidenRoom
  compSim_mapQueryComp_inL exprFitsW_widenAeadDom exprFitsW_widenDmkDom exprFitsW_widenPBE
  exprFitsW_widenSigDom exprFitsW_widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_opt_none layEnc_opt_some)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge fmTagLay
  pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay)

/-! ## 1. Canonical Tag Map, `nativeAnsAG` Equalities, & `WidenRoom` Witnesses -/

/-- Canonical tag map on `pqAuthSigAndDdhIface`. -/
@[expose] def canonAuthSigDdhTag (W : CanonWidths) :
    pqAuthSigAndDdhIface.Tag → pqAuthSigAndDdhIface.Tag
  | .inl t => .inl (canonAuthPTag W t)
  | .inr (.inl _) => .inr (.inl W.sig)
  | .inr (.inr ()) => .inr (.inr ())

/-- Constant `nativeAnsA cap` is definitionally `nativeAnsAG B (fun _ => cap)`. -/
theorem nativeAnsAG_const_eq {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (cap : ℕ) :
    nativeAnsAG B (fun _ => cap) = B.nativeAnsA cap := rfl

/-- `ansBridgeReSamp B f` preserves `codLay` definitionally, so `nativeAnsAG` is unchanged. -/
theorem nativeAnsAG_reSamp_eq {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (f : SampFn I) (capG : I.Tag → ℕ) :
    nativeAnsAG (ansBridgeReSamp B f) capG = nativeAnsAG B capG := rfl

/-- Regime A (`w = 64`), `N = 2 ^ 18` (`262,144` bytes). -/
theorem widenRoom_64_2pow18 : WidenRoom 64 (2 ^ 18) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`), `N = 2 ^ 50`. -/
theorem widenRoom_64_2pow50 : WidenRoom 64 (2 ^ 50) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`), per-tag `Auth` answer cap `2 ^ 23 / 9 = 932,067` bytes. -/
theorem widenRoom_64_authAnsCap_2pow23 : WidenRoom 64 (2 ^ 23 / 9) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`), `2 ^ 17 / 9 = 14,563` bytes (fixed / challenger `Auth` tags). -/
theorem widenRoom_64_2pow17_div9 : WidenRoom 64 (2 ^ 17 / 9) :=
  widenRoom_64_authAnsCap_2pow23.mono (by decide)

/-! ## 2. Layout-Length Invariance & Byte Bounds for `FirstMsgPTag` Answers -/

private theorem sEnc_pbytes_eq_len (p q : ℕ+) (bs : List UInt8) :
    (sEnc (S := pqAtomicSig) (AtomicSort.pbytes p) bs).length =
      (sEnc (S := pqAtomicSig) (AtomicSort.pbytes q) bs).length := by
  rw [sEnc_pbytes_length, sEnc_pbytes_length]

private theorem layEnc_spqrInitSend_len (p c p' c' : ℕ+)
    (y : Option (List UInt8 × (Option (List UInt8) × List UInt8))) :
    (layEnc sEnc (fmTagLay (.spqrInitSend p c)) y).length =
      (layEnc sEnc (fmTagLay (.spqrInitSend p' c')) y).length := by
  dsimp only [fmTagLay]; rcases y with _ | ⟨a, k?, b⟩
  · rw [layEnc_opt_none, layEnc_opt_none]
  · rw [layEnc_opt_some, layEnc_opt_some]
    simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length]

private theorem layEnc_spqrInitRecv_len (p c p' c' : ℕ+)
    (y : Option (List UInt8 × Option (List UInt8))) :
    (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) y).length =
      (layEnc sEnc (fmTagLay (.spqrInitRecv p' c')) y).length := by
  dsimp only [fmTagLay]; rcases y with _ | ⟨a, k?⟩
  · rw [layEnc_opt_none, layEnc_opt_none]
  · rw [layEnc_opt_some, layEnc_opt_some]
    simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length]

private theorem layEnc_aeadEnc_len (a m c a' m' c' : ℕ+) (y : List UInt8) :
    (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length =
      (layEnc sEnc (fmTagLay (.aeadEnc a' m' c')) y).length := by
  simp only [fmTagLay, pbLay, layEnc, sEnc_pbytes_length]

private theorem layEnc_aeadDec_len (a c m a' c' m' : ℕ+) (y : Option (List UInt8)) :
    (layEnc sEnc (fmTagLay (.aeadDec a c m)) y).length =
      (layEnc sEnc (fmTagLay (.aeadDec a' c' m')) y).length := by
  dsimp only [fmTagLay]; rcases y with _ | bs
  · rw [layEnc_opt_none, layEnc_opt_none]
  · rw [layEnc_opt_some, layEnc_opt_some]
    simp only [pbLay, layEnc, List.length_cons, sEnc_pbytes_length]

private theorem spqrInitSend_parts_le {p c : ℕ+} {cap : ℕ} {a b : List UInt8}
    {k? : Option (List UInt8)}
    (h : (layEnc sEnc (fmTagLay (.spqrInitSend p c)) (some (a, (k?, b)))).length ≤ cap) :
    a.length ≤ cap / 9 ∧ b.length ≤ cap / 9 := by
  dsimp only [fmTagLay] at h; rw [layEnc_opt_some] at h
  simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length] at h
  exact ⟨by bound_solve, by bound_solve⟩

private theorem spqrInitRecv_part_le {p c : ℕ+} {cap : ℕ} {a : List UInt8}
    {k? : Option (List UInt8)}
    (h : (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) (some (a, k?))).length ≤ cap) :
    a.length ≤ cap / 9 := by
  dsimp only [fmTagLay] at h; rw [layEnc_opt_some] at h
  simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length] at h
  bound_solve

private theorem aeadEnc_len_le {a m c : ℕ+} {cap : ℕ} {y : List UInt8}
    (h : (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length ≤ cap) : y.length ≤ cap / 9 := by
  simp only [fmTagLay, pbLay, layEnc, sEnc_pbytes_length] at h; bound_solve

private theorem aeadDec_len_le {a c m : ℕ+} {cap : ℕ} {bs : List UInt8}
    (h : (layEnc sEnc (fmTagLay (.aeadDec a c m)) (some bs)).length ≤ cap) :
    bs.length ≤ cap / 9 := by
  dsimp only [fmTagLay] at h; rw [layEnc_opt_some] at h
  simp only [pbLay, layEnc, List.length_cons, sEnc_pbytes_length] at h; bound_solve

/-! ## 3. `pqAuthPrimIface` Leaf & `gsupp` / `compFitsW` Transfers -/

private abbrev primAns (capG : pqAuthPrimIface.Tag → ℕ) :=
  nativeAnsAG pqAuthPrimAnsBridge capG

private theorem primQuery_gsupp_leaf (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    gsupp pqAuthPrimIface (primAns capG)
        (wireEval (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) ρ) ⊆
      gsupp pqAuthPrimIface (primAns capG) (wireEval (Comp.query (I := pqAuthPrimIface) t e) ρ) := by
  intro y hy
  rcases t with pt | ft
  · cases pt with
    | sigSign m =>
      exact mem_gsupp_query (primAns capG) (.inl (.sigSign m)) (e.eval ρ) y
        (le_trans (gsupp_query_inr_subset (primAns capG) (.inl (.sigSign W.sig)) _ hy)
          (hCap (.inl (.sigSign m))))
    | sigVerify m =>
      exact mem_gsupp_query (primAns capG) (.inl (.sigVerify m)) (e.eval ρ) y
        (le_trans (gsupp_query_inr_subset (primAns capG) (.inl (.sigVerify W.sig)) _ hy)
          (hCap (.inl (.sigVerify m))))
    | hkdfDerive96 m =>
      exact mem_gsupp_query (primAns capG) (.inl (.hkdfDerive96 m)) (e.eval ρ) y
        (le_trans (gsupp_query_inr_subset (primAns capG) (.inl (.hkdfDerive96 W.hkdf)) _ hy)
          (hCap (.inl (.hkdfDerive96 m))))
    | _ => exact hy
  · cases ft with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hy
    | deriveMsgKeys s =>
      exact mem_gsupp_query (primAns capG) (.inr (.deriveMsgKeys s)) (e.eval ρ) y
        (le_trans (gsupp_query_inr_subset (primAns capG) (.inr (.deriveMsgKeys W.dmk)) _ hy)
          (hCap (.inr (.deriveMsgKeys s))))
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with h
      · obtain ⟨rfl, rfl⟩ := h; exact hy
      · dsimp only [wireEval] at hy; obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := gsupp_query_inr_subset (primAns capG) (.inr (.spqrInitSend W.spqrP W.spqrC)) _ hx
        have hval := mem_gsupp_pure hxy; dsimp only [Expr.eval, Env.get] at hval
        rcases x with _ | ⟨a, k?, b⟩
        · cases hval; refine mem_gsupp_query (primAns capG) (.inr (.spqrInitSend p c)) _ none ?_
          change (layEnc sEnc (fmTagLay (.spqrInitSend p c)) none).length ≤ _
          rw [layEnc_spqrInitSend_len p c W.spqrP W.spqrC]
          exact le_trans hlen (hCap (.inr (.spqrInitSend p c)))
        · simp only [widenPBE_eval ht.1, widenPBE_eval ht.2, Expr.eval, Env.get] at hval
          cases hval
          refine mem_gsupp_query (primAns capG) (.inr (.spqrInitSend p c)) _ (some (a, k?, b)) ?_
          change (layEnc sEnc (fmTagLay (.spqrInitSend p c)) (some (a, k?, b))).length ≤ _
          rw [layEnc_spqrInitSend_len p c W.spqrP W.spqrC]
          exact le_trans hlen (hCap (.inr (.spqrInitSend p c)))
    | spqrInitRecv p c =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with h
      · cases h; refine mem_gsupp_query (primAns capG) (.inr (.spqrInitRecv W.spqrP c)) _ y ?_
        change (layEnc sEnc (fmTagLay (.spqrInitRecv W.spqrP c)) y).length ≤ _
        rw [layEnc_spqrInitRecv_len W.spqrP c W.spqrP W.spqrRecvC]
        exact le_trans (gsupp_query_inr_subset (primAns capG) (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ hy)
          (hCap (.inr (.spqrInitRecv W.spqrP c)))
      · dsimp only [wireEval] at hy; obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := gsupp_query_inr_subset (primAns capG) (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ hx
        have hval := mem_gsupp_pure hxy; dsimp only [Expr.eval, Env.get] at hval
        rcases x with _ | ⟨a, k?⟩
        · cases hval; refine mem_gsupp_query (primAns capG) (.inr (.spqrInitRecv p c)) _ none ?_
          change (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) none).length ≤ _
          rw [layEnc_spqrInitRecv_len p c W.spqrP W.spqrRecvC]
          exact le_trans hlen (hCap (.inr (.spqrInitRecv p c)))
        · simp only [widenPBE_eval ht.1, Expr.eval, Env.get] at hval
          cases hval
          refine mem_gsupp_query (primAns capG) (.inr (.spqrInitRecv p c)) _ (some (a, k?)) ?_
          change (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) (some (a, k?))).length ≤ _
          rw [layEnc_spqrInitRecv_len p c W.spqrP W.spqrRecvC]
          exact le_trans hlen (hCap (.inr (.spqrInitRecv p c)))
    | aeadEnc a m c =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with h
      · cases h; refine mem_gsupp_query (primAns capG) (.inr (.aeadEnc a m W.encC)) _ y ?_
        change (layEnc sEnc (fmTagLay (.aeadEnc a m W.encC)) y).length ≤ _
        rw [layEnc_aeadEnc_len a m W.encC W.encA W.encM W.encC]
        exact le_trans (gsupp_query_inr_subset (primAns capG) (.inr (.aeadEnc W.encA W.encM W.encC)) _ hy)
          (hCap (.inr (.aeadEnc a m W.encC)))
      · dsimp only [wireEval] at hy; obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := gsupp_query_inr_subset (primAns capG) (.inr (.aeadEnc W.encA W.encM W.encC)) _ hx
        have hval := mem_gsupp_pure hxy
        simp only [Expr.eval, Env.get, widenPBE_eval ht.2.2] at hval; cases hval
        refine mem_gsupp_query (primAns capG) (.inr (.aeadEnc a m c)) _ y ?_
        change (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length ≤ _
        rw [layEnc_aeadEnc_len a m c W.encA W.encM W.encC]
        exact le_trans hlen (hCap (.inr (.aeadEnc a m c)))
    | aeadDec a c m =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with h
      · cases h; refine mem_gsupp_query (primAns capG) (.inr (.aeadDec a c W.decM)) _ y ?_
        change (layEnc sEnc (fmTagLay (.aeadDec a c W.decM)) y).length ≤ _
        rw [layEnc_aeadDec_len a c W.decM W.decA W.decC W.decM]
        exact le_trans (gsupp_query_inr_subset (primAns capG) (.inr (.aeadDec W.decA W.decC W.decM)) _ hy)
          (hCap (.inr (.aeadDec a c W.decM)))
      · dsimp only [wireEval] at hy; obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := gsupp_query_inr_subset (primAns capG) (.inr (.aeadDec W.decA W.decC W.decM)) _ hx
        have hval := mem_gsupp_pure hxy; dsimp only [Expr.eval, Env.get] at hval
        rcases x with _ | bs
        · cases hval; refine mem_gsupp_query (primAns capG) (.inr (.aeadDec a c m)) _ none ?_
          change (layEnc sEnc (fmTagLay (.aeadDec a c m)) none).length ≤ _
          rw [layEnc_aeadDec_len a c m W.decA W.decC W.decM]
          exact le_trans hlen (hCap (.inr (.aeadDec a c m)))
        · simp only [widenPBE_eval ht.2.2, Expr.eval, Env.get] at hval; cases hval
          refine mem_gsupp_query (primAns capG) (.inr (.aeadDec a c m)) _ (some bs) ?_
          change (layEnc sEnc (fmTagLay (.aeadDec a c m)) (some bs)).length ≤ _
          rw [layEnc_aeadDec_len a c m W.decA W.decC W.decM]
          exact le_trans hlen (hCap (.inr (.aeadDec a c m)))

private theorem primQuery_fitsW_leaf (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    {w N : ℕ} (hN : WidenRoom w N)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    (hCapRoom : ∀ t, WidenRoom w (capG (canonAuthPTag W t) / 9))
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ)
    (hq : AuthPTagArgLen N t (e.eval ρ))
    (hf : compFitsW w sEnc (primAns capG) (.query t e) ρ) :
    compFitsW w sEnc (primAns capG)
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) ρ := by
  obtain ⟨he, hy⟩ := hf
  rcases t with pt | ft
  · cases pt with
    | sigSign m =>
      exact ⟨exprFitsW_widenSigDom hN ht e ρ he hq,
        fun y hly => hy y (le_trans hly (hCap (.inl (.sigSign m))))⟩
    | sigVerify m =>
      exact ⟨exprFitsW_widenSigDom hN ht e ρ he hq,
        fun y hly => hy y (le_trans hly (hCap (.inl (.sigVerify m))))⟩
    | hkdfDerive96 m =>
      exact ⟨exprFitsW_widenPBE hN ht e ρ he hq,
        fun y hly => hy y (le_trans hly (hCap (.inl (.hkdfDerive96 m))))⟩
    | _ => exact ⟨he, hy⟩
  · cases ft with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact ⟨he, hy⟩
    | deriveMsgKeys s =>
      exact ⟨exprFitsW_widenDmkDom hN ht e ρ he hq,
        fun y hly => hy y (le_trans hly (hCap (.inr (.deriveMsgKeys s))))⟩
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨he, hy⟩
      · have hRoom : WidenRoom w (capG (.inr (.spqrInitSend W.spqrP W.spqrC)) / 9) :=
          hCapRoom (.inr (.spqrInitSend p c))
        have hVal : ∀ y : (AuthPTag.cod (.inr (.spqrInitSend W.spqrP W.spqrC))).denote,
            (layEnc sEnc (fmTagLay (.spqrInitSend W.spqrP W.spqrC)) y).length ≤
              capG (.inr (.spqrInitSend W.spqrP W.spqrC)) →
            ValFitsW w sEnc (AuthPTag.cod (.inr (.spqrInitSend W.spqrP W.spqrC))) y := by
          intro y hly
          have hvy := hy y (by
            change (layEnc sEnc (fmTagLay (.spqrInitSend p c)) y).length ≤ _
            rw [layEnc_spqrInitSend_len p c W.spqrP W.spqrC]
            exact le_trans hly (hCap (.inr (.spqrInitSend p c))))
          rcases y with _ | ⟨a, k?, b⟩
          · trivial
          · exact ⟨by show Fits w _; rw [sEnc_pbytes_eq_len W.spqrP p a]; exact hvy.1, hvy.2.1,
              by show Fits w _; rw [sEnc_pbytes_eq_len W.spqrC c b]; exact hvy.2.2⟩
        refine ⟨⟨he, hVal⟩, fun y hgy => ?_⟩
        have hly := gsupp_query_inr_subset (primAns capG) (.inr (.spqrInitSend W.spqrP W.spqrC)) _ hgy
        refine ⟨hVal y hly, trivial, ?_⟩
        rcases y with _ | ⟨a, k?, b⟩
        · trivial
        · have ⟨ha, hb⟩ := spqrInitSend_parts_le hly
          exact ⟨exprFitsW_widenPBE hRoom ht.1 _ _ trivial ha, trivial,
            exprFitsW_widenPBE hRoom ht.2 _ _ trivial hb⟩
    | spqrInitRecv p c =>
      dsimp only [canonAuthPTagQuery]
      have hVal : ∀ y : (AuthPTag.cod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))).denote,
          (layEnc sEnc (fmTagLay (.spqrInitRecv W.spqrP W.spqrRecvC)) y).length ≤
            capG (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) →
          ValFitsW w sEnc (AuthPTag.cod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) y := by
        intro y hly
        have hvy := hy y (by
          change (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) y).length ≤ _
          rw [layEnc_spqrInitRecv_len p c W.spqrP W.spqrRecvC]
          exact le_trans hly (hCap (.inr (.spqrInitRecv p c))))
        rcases y with _ | ⟨a, k?⟩
        · trivial
        · exact ⟨by show Fits w _; rw [sEnc_pbytes_eq_len W.spqrP p a]; exact hvy.1, hvy.2⟩
      split_ifs with h
      · cases h; exact ⟨exprFitsW_widenSpqrRecvDom hN ht.2 e ρ he hq, hVal⟩
      · have hRoom : WidenRoom w (capG (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) / 9) :=
          hCapRoom (.inr (.spqrInitRecv p c))
        refine ⟨⟨exprFitsW_widenSpqrRecvDom hN ht.2 e ρ he hq, hVal⟩, fun y hgy => ?_⟩
        have hly := gsupp_query_inr_subset (primAns capG) (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ hgy
        refine ⟨hVal y hly, trivial, ?_⟩
        rcases y with _ | ⟨a, k?⟩
        · trivial
        · exact ⟨exprFitsW_widenPBE hRoom ht.1 _ _ trivial
            (spqrInitRecv_part_le (c := W.spqrRecvC) hly), trivial⟩
    | aeadEnc a m c =>
      dsimp only [canonAuthPTagQuery]
      have hVal : ∀ y : (AuthPTag.cod (.inr (.aeadEnc W.encA W.encM W.encC))).denote,
          (layEnc sEnc (fmTagLay (.aeadEnc W.encA W.encM W.encC)) y).length ≤
            capG (.inr (.aeadEnc W.encA W.encM W.encC)) →
          ValFitsW w sEnc (AuthPTag.cod (.inr (.aeadEnc W.encA W.encM W.encC))) y := by
        intro y hly
        have hvy := hy y (by
          change (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length ≤ _
          rw [layEnc_aeadEnc_len a m c W.encA W.encM W.encC]
          exact le_trans hly (hCap (.inr (.aeadEnc a m c))))
        show Fits w _; rw [sEnc_pbytes_eq_len W.encC c y]; exact hvy
      split_ifs with h
      · cases h; exact ⟨exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2, hVal⟩
      · have hRoom : WidenRoom w (capG (.inr (.aeadEnc W.encA W.encM W.encC)) / 9) :=
          hCapRoom (.inr (.aeadEnc a m c))
        refine ⟨⟨exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2, hVal⟩, fun y hgy => ?_⟩
        have hly := gsupp_query_inr_subset (primAns capG) (.inr (.aeadEnc W.encA W.encM W.encC)) _ hgy
        exact ⟨hVal y hly, exprFitsW_widenPBE hRoom ht.2.2 _ _ trivial
          (aeadEnc_len_le (a := W.encA) (m := W.encM) hly)⟩
    | aeadDec a c m =>
      dsimp only [canonAuthPTagQuery]
      have hVal : ∀ y : (AuthPTag.cod (.inr (.aeadDec W.decA W.decC W.decM))).denote,
          (layEnc sEnc (fmTagLay (.aeadDec W.decA W.decC W.decM)) y).length ≤
            capG (.inr (.aeadDec W.decA W.decC W.decM)) →
          ValFitsW w sEnc (AuthPTag.cod (.inr (.aeadDec W.decA W.decC W.decM))) y := by
        intro y hly
        have hvy := hy y (by
          change (layEnc sEnc (fmTagLay (.aeadDec a c m)) y).length ≤ _
          rw [layEnc_aeadDec_len a c m W.decA W.decC W.decM]
          exact le_trans hly (hCap (.inr (.aeadDec a c m))))
        rcases y with _ | bs
        · trivial
        · show Fits w _; rw [sEnc_pbytes_eq_len W.decM m bs]; exact hvy
      split_ifs with h
      · cases h; exact ⟨exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2, hVal⟩
      · have hRoom : WidenRoom w (capG (.inr (.aeadDec W.decA W.decC W.decM)) / 9) :=
          hCapRoom (.inr (.aeadDec a c m))
        refine ⟨⟨exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2, hVal⟩, fun y hgy => ?_⟩
        have hly := gsupp_query_inr_subset (primAns capG) (.inr (.aeadDec W.decA W.decC W.decM)) _ hgy
        refine ⟨hVal y hly, trivial, ?_⟩
        rcases y with _ | bs
        · trivial
        · exact exprFitsW_widenPBE hRoom ht.2.2 _ _ trivial
            (aeadDec_len_le (a := W.decA) (c := W.decC) hly)

theorem gsupp_canonAuthPrimReSamp_subset (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthPrimIface f) (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG)
        (wireEval (reSampC f (canonAuthPrimC W c)) ρ) ⊆
      gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ) := by
  rw [nativeAnsAG_reSamp_eq]
  refine subset_trans (gsupp_reSampC_subset f hfs (primAns capG) _ ρ) ?_
  exact CompSim.gsupp_subset (primAns capG) (primAns capG)
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthPrimIface Γ t) =>
      ∀ ρ : Env Γ, gsupp pqAuthPrimIface (primAns capG) (wireEval c' ρ) ⊆
        gsupp pqAuthPrimIface (primAns capG) (wireEval c ρ))
    (fun _ _ hl => hl)
    (compSim_mapQueryComp_inL _ _
      (fun _ _ _ _ hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy))
      (fun g hg e ρ' => primQuery_gsupp_leaf W capG hCap g hg e ρ') c hR) ρ

/-- **`compFitsW` for `reSampC f (canonAuthPrimC W c)`** (`pqAuthPrimIface`: `ck`, `shcr`, `cpa`)
under per-tag `nativeAnsAG pqAuthPrimAnsBridge capG`. -/
theorem compFitsW_canonAuthPrimReSamp (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : ∀ t, WidenRoom w (capG (canonAuthPTag W t) / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthPrimAnsBridge capG) (AuthPTagArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqAuthPrimIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG)
      (reSampC f (canonAuthPrimC W c)) ρ := by
  rw [nativeAnsAG_reSamp_eq]
  refine compFitsW_reSampC f hfs w sEnc (primAns capG) _ ρ ?_
  exact CanonSigDdhLeafOK.CompSim.fitsW_args
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthPrimIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqAuthPrimIface (primAns capG) (wireEval c' ρ) ⊆
        gsupp pqAuthPrimIface (primAns capG) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (primAns capG) (AuthPTagArgLen N) c ρ →
        compFitsW w sEnc (primAns capG) c ρ → compFitsW w sEnc (primAns capG) c' ρ))
    w sEnc _ _ (AuthPTagArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL _ _
      (fun _ _ => ⟨fun _ _ hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy),
        fun _ _ hf => hf⟩)
      (fun g hg e => ⟨fun ρ' => primQuery_gsupp_leaf W capG hCap g hg e ρ',
        fun ρ' hqg hf => primQuery_fitsW_leaf W capG hN hCap hCapRoom g hg e ρ' hqg hf⟩)
      c hR) ρ hq hc

/-- Uniform-cap specialization (`pqAuthPrimAnsBridge.nativeAnsA cap`). -/
theorem compFitsW_canonAuthPrimReSamp_const (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (cap : ℕ) {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : WidenRoom w (cap / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (pqAuthPrimAnsBridge.nativeAnsA cap) (AuthPTagArgLen N) c ρ)
    (hc : compFitsW w sEnc (pqAuthPrimAnsBridge.nativeAnsA cap) c ρ) :
    compFitsW (I := reSampI pqAuthPrimIface f) w sEnc
      ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA cap)
      (reSampC f (canonAuthPrimC W c)) ρ :=
  compFitsW_canonAuthPrimReSamp f hfs W (fun _ => cap) (fun _ => le_rfl) hN (fun _ => hCapRoom)
    c hR ρ hq hc

/-- Explicit key/randomness `≤ 32`-byte guard on `spqrInitSend` and `spqrInitRecv`. -/
@[expose] def AuthSpqrKeyGuard : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, _) => k.length ≤ 32
  | _, _ => True

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
