/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import prngPureAuxBundle and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import prngQC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import prngCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import primTagXQCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC, SessOK, sessDynKit, envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import ofCapAndNat and Sat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaPrngAnsCap appears in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift

/-!
# Shared Target-Game Sampler & Query Certificate Functor (`Fig8RegimeQueryCerts`)

**Not trusted.** Consolidates the common `CKASamp` / target-query `SessOK` combinators,
`BitVec 256` / `Pt` value-fit helpers, `.samplePt` query-extra bound, and the concrete `PrngG`
(`#43`/`#46`) sampler & challenger query certificates shared across `Fig8FsQueryCerts`,
`Fig8CkaAdaptersSOK`, and `Fig8RegimeSimPrng`.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros)
open ReductionDsl (AtomicBaseUnif Comp IdKey Iface Ty UniformSamplerTag atomicSessionOps atomicSig
  prngTargetIface)
open SessionPrim (SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl prngCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst prefixedFlatSer
  prefixedFlatSer_time_le prngChalPrefix prngChalSer prngChalSer_bits_inr prngDom_tyFlat regQ_ge13
  samplePtDomSer samplePtDomSer_bits sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (primTagXQCap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (prngToQ prngWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (flatTimeUpper layK_sLayPt_eq
  primTagXQCap_XQ_le sLayPtK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prng_gsuppFiniteAll_opCap
  sessOpAnsCap_le_primCap)

/-! ## §0. Base-Value Fit & `Sat` Helpers -/

private theorem bv256_encode_length (x : BitVec 256) : (BitCodec.encode x).length = 256 := by
  change (List.ofFn fun (i : Fin 256) => x.getLsbD i.val).length = 256
  exact List.length_ofFn

/-- `256 < 2 ^ w` whenever `9 ≤ w`. -/
public theorem fits_256 {w : ℕ} (hw : 9 ≤ w) : Fits w 256 :=
  lt_of_lt_of_le (by decide : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by omega) hw)

/-- `512 < 2 ^ w` whenever `10 ≤ w`. -/
public theorem fits_512 {w : ℕ} (hw : 10 ≤ w) : Fits w 512 :=
  lt_of_lt_of_le (by decide : 512 < 2 ^ 10) (Nat.pow_le_pow_right (by omega) hw)

/-- Every `BitVec 256` satisfies `ValFitsW w (aEnc ℓ Pt) (.base .bv256)` when `Fits w 256`. -/
public theorem bv256_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h256 : Fits w 256) (x : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) (.base .bv256) x := by
  show Fits w (BitCodec.encode x).length
  rw [bv256_encode_length]; exact h256

/-- Every `BitVec 256` satisfies `Sat (aEnc ℓ Pt) (.base .bv256) (ofCapAndNat K N _)` when
`256 ≤ K`. -/
public theorem bv256_sat_ofCapAndNat {ℓ K : ℕ} (N : ℕ) {Pt : Type} [BitCodec Pt] (hK : 256 ≤ K)
    (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (.base .bv256) (ofCapAndNat K N (.base .bv256)) x :=
  ⟨by show 1 ≤ K + 2; omega, by change (BitCodec.encode x).length ≤ K; rw [bv256_encode_length]; exact hK⟩

/-- Any `p : Pt` with encoded length `≤ capPt` satisfies `ValFitsW w` when `Fits w capPt`. -/
public theorem pt_valFitsW {ℓ w capPt : ℕ} {Pt : Type} [BitCodec Pt] (hfit : Fits w capPt) (p : Pt)
    (hp : (BitCodec.encode p).length ≤ capPt) :
    ValFitsW w (aEnc ℓ Pt) (.base .pt) p :=
  lt_of_le_of_lt hp hfit

/-- Any `p : Pt` with encoded length `≤ K` satisfies `Sat (ofCapAndNat K N _)`. -/
public theorem pt_sat_ofCapAndNat {ℓ K : ℕ} (N : ℕ) {Pt : Type} [BitCodec Pt] (p : Pt)
    (hp : (BitCodec.encode p).length ≤ K) :
    Sat (aEnc ℓ Pt) (.base .pt) (ofCapAndNat K N (.base .pt)) p :=
  ⟨by show 1 ≤ K + 2; omega, hp⟩

/-! ## §1. Generic Target-Game Sampler, Query, & `.samplePt` Certificates -/

private theorem samplePt_dom_encode_length_le_gen {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] :
    (BitCodec.encode (Sum.inl ⟨.samplePt, ()⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 16 := by
  have hbits := (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] ()).symm
  have hhead : BitCodec.encode (Sum.inl ⟨.samplePt, ()⟩ : (sessPrimSpec ℓ Pt + W).Domain) =
      [false] ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) := rfl
  rw [hhead, hbits]
  change ([false] ++ BitCodec.encode (6 : ℕ) ++ ([] : List Bool)).length ≤ 16
  norm_num [BitCodec.encode, MainSecurity.natToBits]

section GenericTarget

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (It : Iface (atomicSig ℓ Pt) (unifSpec + W))

/-- Target-parametric `reSampI (sessBaseIface … It) (sessReSampFn … It)`. -/
public abbrev sessReI (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam It)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam It w hw0)

/-- The `sessBaseIface` query tag reached when `ptStbl` rewrites `CKASamp.i` (`$ᵗ Pt`). -/
@[expose, reducible] public def samplePtTag :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam It).Tag :=
  Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)

/-- Generic per-tag `SessOK` for `Comp.query (Sum.inr (Sum.inr g)) (.var .zero)`. -/
public theorem queryMacro_tag_sessOK {hw0 : 0 < w} (g : It.Tag)
    {A : AnsPred (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It hw0)}
    {P : (It.dom g).denote → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : (It.dom g).denote → (Ty.prod IdKey IdKey).denote → (It.cod g).denote → Prop} {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr g)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr g)) x y →
      ValFitsW w (aEnc ℓ Pt) (It.cod g) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (Comp.query (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It hw0)
        (Γ := [It.dom g, .prod IdKey IdKey]) (Sum.inr (Sum.inr g)) (.var .zero))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr g)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Generic `sessDynKit` `.bool` sampler `SessOK` (`Sat (ofCapAndNat K_b N_b)`, budget `6`). -/
public theorem sessDynKit_sample_bool_ofCapAndNat
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    {A : AnsPred (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega))}
    (hfin : GsuppFiniteAll
      (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam It)) (K_b N_b : ℕ) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W (fun _ => True)
      (Comp.sample (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega))
        (Γ := [.unit, .prod IdKey IdKey]) UniformSamplerTag.bool .unit)
      (fun _ y => Sat (aEnc ℓ Pt) .bool (ofCapAndNat K_b N_b .bool) y) 6 :=
  (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := (sessDynKit hw64 hw192 M hfin qc).W)
    (Be := 0) (Bs := 6) UniformSamplerTag.bool .unit
    (fun _ _ _ => ⟨by trivial, le_rfl, le_rfl⟩) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add 6).le

/-- Generic `sessDynKit` `.bv256` sampler `SessOK` (`Sat (ofCapAndNat K_b N_b)`, budget `6`). -/
public theorem sessDynKit_sample_bv256_ofCapAndNat
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    {A : AnsPred (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega))}
    (hfin : GsuppFiniteAll
      (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam It))
    {K_b N_b : ℕ} (h256K : 256 ≤ K_b) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W (fun _ => True)
      (Comp.sample (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega))
        (Γ := [.unit, .prod IdKey IdKey]) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) (.base .bv256) (ofCapAndNat K_b N_b (.base .bv256)) y) 6 :=
  (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := (sessDynKit hw64 hw192 M hfin qc).W)
    (Be := 0) (Bs := 6) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
    (fun _ _ _ => ⟨by trivial, le_rfl, le_rfl⟩)
    (fun _ _ _ y _ => ⟨bv256_valFitsW (fits_256 (by omega)) y,
      bv256_sat_ofCapAndNat N_b h256K y⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add 6).le

/-- Generic `sessDynKit` `.samplePt` query `SessOK` (`Sat (ofCapAndNat K_b N_b)`, budget `wPt`). -/
public theorem sessDynKit_query_samplePt_ofCapAndNat
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    {A : AnsPred (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega))}
    (hfin : GsuppFiniteAll
      (sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam It))
    {K_b N_b wPt : ℕ}
    (hPtQ : qc.XQ (samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It) () + 6 ≤ wPt)
    (hPtA : ∀ y : Pt, A (samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ (BitCodec.encode y).length ≤ K_b) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W (fun _ => True)
      (Comp.query (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam It (by omega))
        (Γ := [.unit, .prod IdKey IdKey])
        (samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) (.base .pt) (ofCapAndNat K_b N_b (.base .pt)) y) wPt :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := (sessDynKit hw64 hw192 M hfin qc).W)
    (Be := 0) (Bq := wPt) (samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It) .unit
    (fun _ _ _ => ⟨by trivial, le_rfl, hPtQ⟩)
    (fun _ _ _ (y : Pt) hy => ⟨(hPtA y hy).1, pt_sat_ofCapAndNat N_b y (hPtA y hy).2⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add wPt).le

/-- Generic tight `.samplePt` `primTagXQCap + 6` bound (`149 * cap + w + 2000`) for any `WireBij`. -/
public theorem samplePt_primTagXQCap_le_gen [BitCodec W.Domain] {cap : ℕ} (hI : WireBij W It) :
    primTagXQCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI w cap (g := samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It)
      (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (adm_noTbl _ rfl) () + 6 ≤ 149 * cap + w + 2000 := by
  have h1 := primTagXQCap_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
    (samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It)
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl ()
    (K_cod := 147) (C_ser := 0) (M_q := 48) (by decide)
    (by change sLayPtK (ℓ := ℓ) (Pt := Pt) (.base .pt) ≤ 147; simp only [sLayPtK]; omega)
    (by
      have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        ([false] ++ sessOpTagBits .samplePt) .unit rfl ()
      have hb := samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ()
      change (prefixedFlatSer (w := w) regQ_ge13 ([false] ++ sessOpTagBits .samplePt) .unit rfl).time () ≤ _
      change (prefixedFlatSer (w := w) regQ_ge13 ([false] ++ sessOpTagBits .samplePt) .unit rfl).bits () = _ at hb
      rw [hb] at ht; exact ht.trans (Nat.le_add_right _ 0))
  have hlen : (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam It hI).toQ
      (samplePtTag (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam It) ())).length ≤ 16 :=
    samplePt_dom_encode_length_le_gen (ℓ := ℓ) (Pt := Pt) (W := W)
  exact h1.trans (by omega)

end GenericTarget

/-! ## §2. Concrete `PrngG` Regime Instantiation (`#43` / `#46`) -/

section PrngRegime

/-- Concrete `reSampI (sessBaseIface … (prngTargetIface ℓ Pt)) (sessReSampFn …)`. -/
public abbrev prngReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  sessReI (ℓ := ℓ) (w := w) (Pt := Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0

/-- Map a source `CryptoGames.PRFPRNG.PRNGTag` to `ReductionDsl.PRNGTag`. -/
@[expose, reducible] public def toTargetPRNGTag :
    CryptoGames.PRFPRNG.PRNGTag → ReductionDsl.PRNGTag
  | .process => .process
  | .challPrng => .challPrng
  | .challPrf => .challPrf
  | .corr => .corr

/-- Closed `Pt`-length-instantiated `XQ + 6` bound for all 4 `PRNGTag`s on `prngQC`. -/
@[expose] public def prngChalXQBound (w cap capPt : ℕ) : ReductionDsl.PRNGTag → ℕ
  | .process => 97 * (capPt + 5) + 184 * cap + w + 500
  | .challPrng => 97 * (capPt + 5) + 184 * cap + w + 500
  | .challPrf => 97 * (capPt + 3) + 343 * cap + w + 500
  | .corr => 194 + 184 * cap + w + 500

private def prngTagDesK : ReductionDsl.PRNGTag → ℕ
  | .challPrf => 341
  | _ => 182

private theorem flatTimeConst_le_upper_prng {S : ReductionDsl.Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := navCode_length_le π; simp only [flatTimeConst, flatTimeUpper]; omega
  | .opt t, π => by
      have h1 := navCode_length_le π
      have h2 := flatTimeConst_le_upper_prng t (π ++ [false])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := flatTimeConst_le_upper_prng t (π ++ [false])
      have h2 := flatTimeConst_le_upper_prng u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega
  | .sum t u, π => by
      have h0 := navCode_length_le π
      have h1 := flatTimeConst_le_upper_prng t (π ++ [true])
      have h2 := flatTimeConst_le_upper_prng u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `GsuppFiniteAll` wrapper for `prngCertAns`. -/
public theorem prngCertAns_gsuppFiniteAll (hLawfulPt : LawfulBitCodec Pt)
    (f : SampFn (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam) :=
  prng_gsuppFiniteAll_opCap (capMax := fig8PrimCap ℓ) hLawfulPt (sessOpAnsCap_le_primCap ℓ)
    (by dsimp only [ckaPrngAnsCap, fig8PrimCap]; omega) f

private theorem prngQC_chal_XQ_le_opCap (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g₀ : ReductionDsl.PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0).XQ (Sum.inr (Sum.inr g₀)) x + 6 ≤
      prngChalXQBound w ckaPrngAnsCap 512 g₀ := by
  let S0 := prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have ha := prngCod_adm (ℓ := ℓ) (Pt := Pt) g₀
  have hK : sLayPtK ((prngTargetIface ℓ Pt).cod g₀) = prngTagDesK g₀ := by cases g₀ <;> rfl
  have hSer : S0.time x ≤
      48 * (BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + 40 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ prngChalPrefix g₀) ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀) x
    have hc : flatTimeConst ((prngTargetIface ℓ Pt).dom g₀) [] ≤ 40 :=
      (flatTimeConst_le_upper_prng ((prngTargetIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ prngChalPrefix g₀)
      ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ prngChalPrefix g₀)
      ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht; exact ht.trans (Nat.add_le_add_left hc _)
  let L := sLayPt ℓ Pt ((prngTargetIface ℓ Pt).cod g₀) (adm_noTbl _ ha)
  have hlayK : layK L = prngTagDesK g₀ := (layK_sLayPt_eq _ _ ha).trans hK
  have hlen : (BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length ≤
      match g₀ with | .process => 517 | .challPrng => 517 | .challPrf => 515 | .corr => 2 := by
    cases g₀ with
    | process =>
        cases x with
        | none => change ([true, false, false, false, false] : List Bool).length ≤ 517; decide
        | some p =>
            change (true :: false :: false :: false :: true :: BitCodec.encode p).length ≤ 517
            have := hPt p; simp only [List.length_cons]; omega
    | challPrng =>
        cases x with
        | none => change ([true, false, false, true, false] : List Bool).length ≤ 517; decide
        | some p =>
            change (true :: false :: false :: true :: true :: BitCodec.encode p).length ≤ 517
            have := hPt p; simp only [List.length_cons]; omega
    | challPrf =>
        change (true :: false :: true :: BitCodec.encode x).length ≤ 515
        have := hPt x; simp only [List.length_cons]; omega
    | corr => cases x; change ([true, true] : List Bool).length ≤ 2; decide
  change 2 * (5 + S0.time x + 5) + ((BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
    (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + ckaPrngAnsCap) + 4 +
    ndesTD L w ckaPrngAnsCap + 12 + 6 ≤ _
  dsimp only [ndesTD]; rw [hlayK]
  revert x S0 L
  cases g₀ <;> (intro x _ _ hSer hlen; dsimp only [prngTagDesK, prngChalXQBound] at *; omega)

/-- Sharp `1024`-bit `prngCertAns` / `prngQC` sampler `SessOK` certificate on `sessDynKit`. -/
public theorem prngSampMacro_sessOK_prngQC_opCap
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h512K : 512 ≤ K_b) (s : CKASamp) :
    SessOK (I := prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam)
      (sessDynKit hw64 hw192 M
        (prngCertAns_gsuppFiniteAll hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (by omega)))
        (prngQC C K Dh encPt encT decT lam w (by omega))).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => 149 * 1024 + w + 2000 | _ => 6) := by
  cases s with
  | bit =>
      exact sessDynKit_sample_bool_ofCapAndNat C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        hw64 hw192 M (prngCertAns_gsuppFiniteAll hLawfulPt _)
        (prngQC C K Dh encPt encT decT lam w (by omega)) K_b N_b
  | kr | kc | ccoins | k =>
      exact sessDynKit_sample_bv256_ofCapAndNat C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        hw64 hw192 M (prngCertAns_gsuppFiniteAll hLawfulPt _)
        (prngQC C K Dh encPt encT decT lam w (by omega)) (by omega)
  | i =>
      exact sessDynKit_query_samplePt_ofCapAndNat C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        hw64 hw192 M (prngCertAns_gsuppFiniteAll hLawfulPt _)
        (prngQC C K Dh encPt encT decT lam w (by omega))
        (samplePt_primTagXQCap_le_gen (cap := 1024) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt) (prngWireBij ℓ Pt))
        (fun y _ => ⟨pt_valFitsW (fits_512 (by omega)) y (hPt y), (hPt y).trans h512K⟩)

/-- Sharp `ckaPrngAnsCap = 2048` challenger-query `SessOK` certificate on `sessDynKit`. -/
public theorem prngQueryMacro_sessOK_prngQC_opCap
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h256K : 256 ≤ K_b) (g : CryptoGames.PRFPRNG.PRNGTag) :
    SessOK (I := prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam)
      (sessDynKit hw64 hw192 M
        (prngCertAns_gsuppFiniteAll hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (by omega)))
        (prngQC C K Dh encPt encT decT lam w (by omega))).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (prngChalXQBound w ckaPrngAnsCap 512 (toTargetPRNGTag g)) := by
  have hw0 : 0 < w := by omega
  have h256 := fits_256 (w := w) (by omega)
  have hfin : GsuppFiniteAll (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam) :=
    prngCertAns_gsuppFiniteAll hLawfulPt _
  let Wd := (sessDynKit hw64 hw192 M hfin (prngQC C K Dh encPt encT decT lam w hw0)).W
  cases g with
  | process =>
      exact queryMacro_tag_sessOK (hw0 := hw0) (Wd := Wd) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        .process (P := fun _ _ => True)
        (Q := fun _ _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
        (fun x _ _ => prngQC_chal_XQ_le_opCap hw0 hPt .process x)
        (fun _ _ y _ _ => by cases y with
          | none => exact ⟨trivial, trivial⟩
          | some v => exact ⟨bv256_valFitsW h256 v, bv256_sat_ofCapAndNat N_b h256K v⟩)
  | challPrng =>
      exact queryMacro_tag_sessOK (hw0 := hw0) (Wd := Wd) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        .challPrng (P := fun _ _ => True)
        (Q := fun _ _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
        (fun x _ _ => prngQC_chal_XQ_le_opCap hw0 hPt .challPrng x)
        (fun _ _ y _ _ => by cases y with
          | none => exact ⟨trivial, trivial⟩
          | some v => exact ⟨bv256_valFitsW h256 v, bv256_sat_ofCapAndNat N_b h256K v⟩)
  | challPrf =>
      exact queryMacro_tag_sessOK (hw0 := hw0) (Wd := Wd) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        .challPrf (P := fun _ _ => True)
        (Q := fun _ _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
        (fun x _ _ => prngQC_chal_XQ_le_opCap hw0 hPt .challPrf x)
        (fun _ _ y _ _ => by cases y with
          | none => exact ⟨trivial, trivial⟩
          | some v => exact ⟨⟨bv256_valFitsW h256 v.1, bv256_valFitsW h256 v.2⟩,
              ⟨bv256_sat_ofCapAndNat N_b h256K v.1, bv256_sat_ofCapAndNat N_b h256K v.2⟩⟩)
  | corr =>
      exact queryMacro_tag_sessOK (hw0 := hw0) (Wd := Wd) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        .corr (P := fun _ _ => True)
        (Q := fun _ _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
        (fun x _ _ => by cases x; exact prngQC_chal_XQ_le_opCap hw0 hPt .corr ())
        (fun _ _ y _ _ => by cases y with
          | none => exact ⟨trivial, trivial⟩
          | some v => exact ⟨bv256_valFitsW h256 v, bv256_sat_ofCapAndNat N_b h256K v⟩)

end PrngRegime

end Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts
