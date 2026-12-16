/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fsPureAuxBundle and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA_at and fsCapNat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts  -- proof-setup: allow-public-import sessReI, samplePtTag, and query/sampler combinators appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC, SessOK, sessDynKit, envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import ofCapAndNat and Sat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap and sessOpOfBaseTag appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift

/-!
# `FsG` / `fsPureAuxBundle` Sampler & Query Certificates (`Fig8FsQueryCerts`)

**Not trusted.** Instantiates `Fig8RegimeQueryCerts` for `FsG` / `fsaeadHeaderIface`, providing
the `fsPureAuxBundle` sampler and `FSAEADTag` query certificates, `fsCertAns` answer projections,
and tight `fsQC.XQ` bounds for `#47` (`redFSAuth`), `#48` (`redFSPriv`), and `#49` (`redFSPrivCoin`).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG fsQ)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMMacros)
open ReductionDsl (Comp FSAEADTag IdKey UniformSamplerTag atomicSessionOps atomicSig fsRecvStOfV
  fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT PlainT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fsPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm
  sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc
  sLay_opt_map_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst fsaeadChalPrefix
  fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr prefixedFlatSer prefixedFlatSer_time_le
  regQ_ge13)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fsQC)
open Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts (fits_512 pt_valFitsW
  queryMacro_tag_sessOK samplePtTag samplePt_primTagXQCap_le_gen
  sessDynKit_query_samplePt_ofCapAndNat sessDynKit_sample_bool_ofCapAndNat
  sessDynKit_sample_bv256_ofCapAndNat sessReI)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (fsChalQC_tight_XQ_le
  layK_sLayPt_eq sLayPtK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat sat_ofCapAndNat_of_layEnc)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fs_gsuppFiniteAll_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

/-! ## §0. Target Interface Abbreviations -/

/-- Concrete `reSampI (sessBaseIface … (fsaeadHeaderIface ℓ Pt)) (sessReSampFn …)`. -/
public abbrev fsReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)

/-- The `sessBaseIface` query tag reached when `ptStbl` rewrites `CKASamp.i` (`$ᵗ Pt`). -/
@[expose, reducible] public def fsSamplePtTag (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag :=
  Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)

/-! ## §1. Layer 1 — Per-Tag Challenger Query Certificates -/

section Layer1

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
  {hw0 : 0 < w}

local notation "FsA" => AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)
local notation "FsWd" =>
  SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)

/-- Per-tag `SessOK` for `.tr`. -/
public theorem fsQueryMacro_tr_sessOK {A : FsA} {Wd : FsWd}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .tr).denote → Prop} {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .tr)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .tr)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .tr) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .tr))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  queryMacro_tag_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .tr hQ hAns

/-- Per-tag `SessOK` for `.ch`. -/
public theorem fsQueryMacro_ch_sessOK {A : FsA} {Wd : FsWd}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .ch).denote → Prop} {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .ch)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .ch)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .ch) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .ch))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  queryMacro_tag_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .ch hQ hAns

/-- Per-tag `SessOK` for `.cs`. -/
public theorem fsQueryMacro_cs_sessOK {A : FsA} {Wd : FsWd}
    {P : Unit → (ReductionDsl.Ty.prod IdKey IdKey).denote → Prop}
    {Q : Unit → (ReductionDsl.Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .cs).denote → Prop} {B : ℕ}
    (hQ : ∀ a, P () a → Wd.q (Sum.inr (Sum.inr .cs)) () ≤ B)
    (hAns : ∀ a y, P () a → A (Sum.inr (Sum.inr .cs)) () y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .cs) y ∧ Q () a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .cs))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  queryMacro_tag_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .cs
    (fun x a hp => by cases x; exact hQ a hp) (fun x a y hp hy => by cases x; exact hAns a y hp hy)

/-- Per-tag `SessOK` for `.cr`. -/
public theorem fsQueryMacro_cr_sessOK {A : FsA} {Wd : FsWd}
    {P : Unit → (ReductionDsl.Ty.prod IdKey IdKey).denote → Prop}
    {Q : Unit → (ReductionDsl.Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .cr).denote → Prop} {B : ℕ}
    (hQ : ∀ a, P () a → Wd.q (Sum.inr (Sum.inr .cr)) () ≤ B)
    (hAns : ∀ a y, P () a → A (Sum.inr (Sum.inr .cr)) () y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .cr) y ∧ Q () a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .cr))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  queryMacro_tag_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .cr
    (fun x a hp => by cases x; exact hQ a hp) (fun x a y hp hy => by cases x; exact hAns a y hp hy)

/-- Per-tag `SessOK` for `.dl`. -/
public theorem fsQueryMacro_dl_sessOK {A : FsA} {Wd : FsWd}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .dl).denote → Prop} {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .dl)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .dl)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .dl) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .dl))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  queryMacro_tag_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .dl hQ hAns

/-- Per-tag `SessOK` for `.ij`. -/
public theorem fsQueryMacro_ij_sessOK {A : FsA} {Wd : FsWd}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote → (ReductionDsl.Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .ij).denote → Prop} {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .ij)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .ij)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .ij) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .ij))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  queryMacro_tag_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .ij hQ hAns

end Layer1

/-! ## §2. Layer 2 — Concrete `fsCertAns` Projections & Tight `fsQC.XQ` Bounds -/

section Layer2

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `GsuppFiniteAll` wrapper for `fsCertAns`. -/
public theorem fsCertAns_gsuppFiniteAll (hLawfulPt : LawfulBitCodec Pt) (w n q : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f)
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q) :=
  fs_gsuppFiniteAll_opCap (capMax := fig8PrimCap ℓ) hLawfulPt (sessOpAnsCap_le_primCap ℓ)
    (fsAnsCap ℓ q n) f

omit [DecidableEq Pt] in
private theorem fsHdrAns_primAddAnsBits_eq_layEnc_sLayPt (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (Sum.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀)
          (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  rw [sLayPt_layEnc_eq_sLay]
  have hlpub : ∀ p : (ReductionDsl.Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt))
      (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := fun ⟨pv, m⟩ => by
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
        (sLay_lct_layEnc _) y).symm
  | cs =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
        (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt)
        (msgT := .prod fsSendStT fsRecvStT) (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
        (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by
          rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT))
        _ (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm

/-- Challenger `ValFitsW` projection from `fsChalAnsA_at`. -/
public theorem fsChalAnsA_at_valFitsW {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote)
    (hy : fsChalAnsA_at (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat (Sum.inr (Sum.inr g₀)) x y) :
    ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀) y :=
  hy.2.1

/-- Specialization to **`fsCertAns`**: `Sat (ofCapAndNat (fsAnsCap ℓ q n g₀) fsCapNat)`. -/
public theorem fsCertAns_sat_ofCapAndNat {w n q : ℕ} (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote)
    (hy : fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q (Sum.inr (Sum.inr g₀)) x y) :
    Sat (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀)
      (ofCapAndNat (fsAnsCap ℓ q n g₀) fsCapNat ((fsaeadHeaderIface ℓ Pt).cod g₀)) y := by
  have hlen : (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (Sum.inr (fsHdrToQ ℓ Pt g₀ x))
      (fsHdrAnsFwd ℓ Pt g₀ x y)).length ≤ fsAnsCap ℓ q n g₀ := hy.1
  rw [fsHdrAns_primAddAnsBits_eq_layEnc_sLayPt g₀ x y] at hlen
  exact sat_ofCapAndNat_of_layEnc _ (fsaeadHeaderCod_adm g₀) y hlen hy.2.2

/-- Per-`SessOp` primitive `XQ + 6` bound directly on `fsQC` (`3002 * sessOpAnsCap ℓ o`). -/
public theorem fsQC_prim_XQ_le_opCap (hw0 : 0 < w) (n q : ℕ)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (o : SessionPrim.SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = some o)
    (x : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).dom g).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ g x + 6 ≤
      97 * (BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fsaeadHeaderWireBij ℓ Pt)).toQ g x)).length +
      (3002 * sessOpAnsCap ℓ o + w + 8000) :=
  mkSessQueryCodeOfChal_opCap_prim_XQ_le (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _ g o ho x

/-- Sharp `1024`-bit `fsQC` `.samplePt` extra (`0 * ℓ`, `0 * n`). -/
public theorem fsQC_samplePt_XQ_le_opCap (hw0 : 0 < w) (n q : ℕ) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ
      (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤
      149 * 1024 + w + 2000 :=
  samplePt_primTagXQCap_le_gen (cap := 1024) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) (fsaeadHeaderWireBij ℓ Pt)

/-- Concrete `fsQC` tight `.cs ()` extra (`w + 285013`). -/
public theorem fsQC_cs_XQ_le (hw0 : 0 < w) (n q : ℕ) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .cs)) () + 6 ≤
      68 * 2 ^ 12 + w + 6485 := by
  have h := fsChalQC_tight_XQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .cs ()
  have hlen : (BitCodec.encode (Sum.inr ((fsaeadHeaderWireBij ℓ Pt).toQ .cs ()) :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = 5 := rfl
  dsimp only [OuterDFDeliverForgeLift.fsTightChalWeight, fsAnsCap] at h
  exact h.trans (by rw [hlen]; omega)

/-- Concrete `fsQC` tight `.cr ()` extra (`684 * 2 ^ 25 * (fsQ q + 1) + w + 1200`). -/
public theorem fsQC_cr_XQ_le (hw0 : 0 < w) (n q : ℕ) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .cr)) () + 6 ≤
      684 * (2 ^ 25 * (fsQ q + 1)) + w + 1200 := by
  let S0 := fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
  have hbits := fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr ()
  have hqlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cr ()) :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = 4 := rfl
  have hSer : S0.time () ≤ 48 * 4 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fsaeadChalPrefix .cr) .unit rfl ()
    have hc : flatTimeConst (S := atomicSig ℓ Pt) .unit [] = 0 := rfl
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fsaeadChalPrefix .cr) .unit rfl).time () ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fsaeadChalPrefix .cr) .unit rfl).bits () = _ at hbits
    rw [hbits, hqlen, hc] at ht; omega
  have ha := fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) .cr
  let L := sLayPt ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod .cr) (adm_noTbl _ ha)
  have hK : sLayPtK (ℓ := ℓ) (Pt := Pt) ((fsaeadHeaderIface ℓ Pt).cod .cr) = 682 := by
    dsimp only [fsaeadHeaderIface, fsSendStT, fsRecvStT]; simp only [sLayPtK]
  have hlayK : layK L = 682 := (layK_sLayPt_eq _ _ ha).trans hK
  change 2 * (5 + S0.time () + 5) + ((BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cr ()) :
    (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + fsAnsCap ℓ q n .cr) + 4 +
    (if false = true then _ else ndesTD L w (fsAnsCap ℓ q n .cr)) + 12 + 6 ≤ _
  simp only [Bool.false_eq_true, ↓reduceIte, ndesTD, fsAnsCap]
  rw [hlayK, hqlen]; omega

/-- Concrete `fsQC` tight `.tr` answer-slope extra. -/
public theorem fsQC_tr_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .tr)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .tr x

/-- Concrete `fsQC` tight `.ch` answer-slope extra. -/
public theorem fsQC_ch_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .ch)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .ch x

/-- Concrete `fsQC` tight `.dl` extra. -/
public theorem fsQC_dl_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .dl)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (2 * n + 48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .dl x

/-- Concrete `fsQC` tight `.ij` extra. -/
public theorem fsQC_ij_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .ij)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (2 * n + 48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .ij x

private theorem fsSampMacro_sessOK_sessDynKit
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega))}
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) A)
    (qc : QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)))
    {K_b N_b wPt : ℕ} (h256K : 256 ≤ K_b)
    (hPtQ : qc.XQ (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤ wPt)
    (hPtA : ∀ y : Pt, A (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ (BitCodec.encode y).length ≤ K_b)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W
      (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => wPt | _ => 6) := by
  cases s with
  | bit =>
      exact sessDynKit_sample_bool_ofCapAndNat C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        hw64 hw192 M hfin qc K_b N_b
  | kr | kc | ccoins | k =>
      exact sessDynKit_sample_bv256_ofCapAndNat C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        hw64 hw192 M hfin qc h256K
  | i =>
      have hc : kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
          ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro .i) =
          Comp.query (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (I := fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega))
            (Γ := [.unit, .prod IdKey IdKey])
            (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) .unit := rfl
      rw [hc]
      exact sessDynKit_query_samplePt_ofCapAndNat C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        hw64 hw192 M hfin qc hPtQ hPtA

/-- Sharp `1024`-bit `fsCertAns` / `fsQC` sampler `SessOK` certificate on `sessDynKit`. -/
public theorem fsSampMacro_sessOK_fsQC_opCap
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros) (n q : ℕ)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h512K : 512 ≤ K_b) (s : CKASamp) :
    SessOK (I := fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)
      (sessDynKit hw64 hw192 M
        (fsCertAns_gsuppFiniteAll hLawfulPt w n q
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
            (by omega)))
        (fsQC C K Dh encPt encT decT lam w (by omega) n q)).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => 149 * 1024 + w + 2000 | _ => 6) :=
  fsSampMacro_sessOK_sessDynKit (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hw192 M idOf B0 sampBV
    (fsCertAns_gsuppFiniteAll hLawfulPt w n q _)
    (fsQC C K Dh encPt encT decT lam w (by omega) n q) (by omega)
    (fsQC_samplePt_XQ_le_opCap (by omega) n q)
    (fun y _ => ⟨pt_valFitsW (fits_512 (by omega)) y (hPt y), (hPt y).trans h512K⟩) s

end Layer2

end Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
