/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8ChalAnsA_at and fig8CapNat appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8QC appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import f8SessQueryCode_opCap appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit appears in exported theorems
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Tight `f8ChalQC_tight35` & `fig8QC` query-weight bounds (`ChallSimQueryCerts`)

**Not trusted.** Provides `f8TightChalWeight`, `f8ChalQC_tight_XQ_le`,
`f8SessQueryCode_opCap_chal_XQ_le`, `tightW_q_chal_at`, and `tightW_q_chal`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (SMTag Sig Ty atomicSig fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimQueryCerts

open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat flatTimeConst prefixedFlatSer prefixedFlatSer_time_le
  regQ_ge13)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr fig8CapNat fig8Cod_adm_ne_cr
  fig8CrRawT fig8CrRawT_adm)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8QC)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (layConst65 layConst65_sLayPt_eq
  ndesTD65 sLayPtC65)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (crPostExpr_cost_le
  flatTimeUpper layK_sLayPt_eq sLayPtK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35 f8SessQueryCode_opCap
  sessOpAnsCap)
open SessionPrim (sessPrimSpec)

/-- Per-tag challenger weight for `f8ChalQC_tight35` (`68 * capTag g₀ + w + 6000` on
`.tr | .ch | .dl | .ij`, and `8700 * capTag .cr + w + 60000` on `.cr` at `w ≤ 192`). -/
@[expose] def f8TightChalWeight (w : ℕ) (capTag : SMTag → ℕ) : SMTag → ℕ
  | .cr => 8700 * capTag .cr + w + 60000
  | g₀ => 68 * capTag g₀ + w + 6000

private theorem flatTimeConst_le_upper_local {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := navCode_length_le π; simp only [flatTimeConst, flatTimeUpper]; omega
  | .opt t, π => by
      have h1 := navCode_length_le π
      have h2 := flatTimeConst_le_upper_local t (π ++ [false])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := flatTimeConst_le_upper_local t (π ++ [false])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega
  | .sum t u, π => by
      have h0 := navCode_length_le π
      have h1 := flatTimeConst_le_upper_local t (π ++ [true])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

private theorem f8ChalQC_tight_XQ_le_ne_cr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (capTag : SMTag → ℕ) (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (hC65 : sLayPtC65 ((fig8SmIface ℓ Pt).cod g₀) ≤ 2000)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (hSer : (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
      48 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + 1000) :
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
    2 * (5 + S0.time x + 5) + Lx + 4 +
      ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w (capTag g₀) + 12 + 6 ≤
      97 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + f8TightChalWeight w capTag g₀ := by
  intro S0 hnt Lx
  have ha := fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne
  let L := sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt
  have hL65 : layConst65 L ≤ 2000 := by dsimp only [L]; rw [layConst65_sLayPt_eq _ _ ha]; exact hC65
  have hwgt : f8TightChalWeight w capTag g₀ = 68 * capTag g₀ + w + 6000 := by
    cases g₀ <;> first | rfl | exact absurd rfl hne
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD65 L w (capTag g₀) + 12 + 6 ≤ _
  dsimp only [S0, Lx, ndesTD65]; rw [hwgt]; omega

/-- Tight `XQ + 6` bound across all 5 tags of `f8ChalQC_tight35`. -/
theorem f8ChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTag → ℕ) (g₀ : SMTag)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + f8TightChalWeight w capTag g₀ := by
  let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have hSer : S0.time x ≤
      48 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fig8SmChalPrefix g₀) ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀) x
    have hc : flatTimeConst ((fig8SmIface ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper_local ((fig8SmIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmChalPrefix g₀)
      ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmChalPrefix g₀)
      ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht; exact ht.trans (Nat.add_le_add_left hc _)
  cases g₀ with
  | tr | ch | dl | ij =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag _ (by decide)
        (by simp only [sLayPtC65]; omega) x hSer
  | cr =>
      have hqCr : (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by cases x <;> rfl
      have hK : sLayPtK (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) ≤ 3000 := by simp only [sLayPtK]; omega
      let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .cr
      let Lcr := sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      have hlayK : layK Lcr ≤ 3000 := by
        dsimp only [Lcr]; rw [layK_sLayPt_eq _ _ fig8CrRawT_adm]; exact hK
      have hndes : ndesTD Lcr w Lx ≤ 3001 * Lx + 3001 + w + 16 := by
        dsimp only [ndesTD]
        have hm : (layK Lcr + 1) * (Lx + 1) ≤ 3001 * (Lx + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hb : bPost w = 35 := by unfold bPost; split_ifs; rfl
      have hcost := crPostExpr_cost_le (ℓ := ℓ) (Pt := Pt) (capTag .cr)
      have hpost : bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost ≤
          5600 * capTag .cr + 7000 := by
        rw [hb]; have hm2 := Nat.mul_le_mul_left 35 hcost; omega
      change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD Lcr w Lx + 12 +
        bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost + 6 + 6 ≤
        97 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + (8700 * capTag .cr + w + 60000)
      dsimp only [Lx] at hndes ⊢; omega

/-- Closed challenger `XQ + 6` bound for `f8SessQueryCode_opCap`. -/
theorem f8SessQueryCode_opCap_chal_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTag → ℕ)
    (g₀ : SMTag) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat).XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + f8TightChalWeight w capTag g₀ :=
  f8ChalQC_tight_XQ_le hw0 hw192 capTag g₀ x

/-- Challenger-tag query weight of `sessDynKit … (f8SessQueryCode_opCap …)`. -/
theorem tightW_q_chal_at {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (Mm : RAMMacros)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ)
    (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) {Lq : ℕ}
    (hx : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ Lq) :
    (sessDynKit hw64 hw192 Mm hfin
      (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capOp capTag capNat)).W.q (.inr (.inr g)) x ≤
      97 * Lq + f8TightChalWeight w capTag g := by
  have h := f8SessQueryCode_opCap_chal_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (capNat := capNat) hw0 hw192 capOp capTag g x
  have h97 := Nat.mul_le_mul_left 97 hx
  calc _ = (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capOp capTag capNat).XQ (.inr (.inr g)) x + 6 := rfl
    _ ≤ _ := by omega

/-- Challenger-tag query weight of `sessDynKit hw64 hw192 RAMMacros.none hfin (fig8QC …)`. -/
theorem tightW_q_chal {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) {Lq : ℕ}
    (hx : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ Lq) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W.q (.inr (.inr g)) x ≤
      97 * Lq + f8TightChalWeight w (fig8AnsCap ℓ q n) g :=
  tightW_q_chal_at hw64 hw192 hw0 RAMMacros.none hfin (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n)
    fig8CapNat g x hx

end Computational.Proofs.WordRAM.Session.ChallSimQueryCerts
