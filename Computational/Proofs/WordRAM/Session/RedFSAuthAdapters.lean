/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthPosts  -- proof-setup: allow-public-import Fig8ROutBound26 and SrcROutOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import SubstOK and kitSessTriple_substQueryRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SessAdvUnliftSimHoles and fs_gsuppFiniteAll_at appear in exported signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst appears in exported signatures

/-!
# `#47 redFSAuth` Adapters: `KitSessTriple`, Guard Split, Clamp Peeler & `ckaToFig8Adapters` (`Session/RedFSAuthAdapters`, C7B-FS)

**Not trusted.** Converts `KitSessTriple` exports into `Fig8SimPkg` / `Fig8SimPkg26` matching
`Fig8SimResidualInst.fig8SimInst_redFSAuth`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr Iface atomicFig8Ops atomicSig fig8SmCodec
  fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthAdapters

open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fig8AdaptQ)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr routerQueryMacro substQueryRed)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (redOps_compileFsMultiAtomic sessDynKit
  sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed
  sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8ToSessOps_redOps fig8UnliftedOpB
  reSamp_liftSessBaseRed_redOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (dummyFig8SmRed_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8_hQMaxFit fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (Fig8ROutBound26
  fig8ROutBound26_inl_none fig8ROutBound_iff_at)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple kitDummyHandle_fig8Sm)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fs_gsuppFiniteAll_opCap
  sessOpAnsCap_le_primCap)

/-! ## §1. `KitSessTriple → Fig8SimPkg26` (`= Fig8SimPkg`) & Shared Helpers -/

section SimPkgHelpers

theorem fig8QinVal_of_fits {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) := by
  intro t ht
  obtain ⟨hnf, hlen⟩ := fig8QinOf_hQin t ht
  exact fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hnf (lt_of_le_of_lt hlen hQMaxFit)

theorem fig8QinVal_of_slice {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) :=
  fig8QinVal_of_fits (fig8_hQMaxFit hWin hℓ hW)

theorem fsCertAns_gsuppFiniteAll {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    GsuppFiniteAll
      (reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (fsCertAns C K Dh encPt encT decT lam w n q) :=
  fs_gsuppFiniteAll_opCap hLawfulPt (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) _

/-- Alias for `Fig8SimBridge.Fig8SimPkg` (arm-0 is already `48 * ℓ + 2 ^ 26` in both). -/
abbrev Fig8SimPkg26 := @Fig8SimPkg

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q : ℕ}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
set_option quotPrecheck false in
local notation "Fig8CRed" =>
  CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool

def Fig8SimPkg26.toPkg {hw0 : 0 < w}
    {Ans : AnsPred (reSampI sBaseI (sReFn hw0))} {qc : QueryCode sBaseI}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ} {R₀ : Fig8CRed}
    (pkg : Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀) :
    Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀ := pkg

/-- `SessOK → Fig8SimPkg26` master constructor. -/
noncomputable def Fig8SimPkg26.of_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI sBaseI (sReFn (by omega)))}
    (hfin : GsuppFiniteAll (reSampI sBaseI (sReFn (by omega))) Ans)
    (qc : QueryCode sBaseI) {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    (R₀ : Fig8CRed) (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (Reach : ℕ → R₀.σ.denote → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun _ => True) (liftReC C K Dh encPt encT decT lam I (by omega) R₀.init)
      (fun _ v => Reach qFuel v.2) xI)
    (hHandle : ∀ k < qFuel, ∀ t, Q_in t →
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.handle)
        (fun _ v => Reach k v.2 ∧ Fig8RMatch t v.1 ∧
          Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q v.1) xS)
    (hFin : ∀ k ≤ qFuel,
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.finish) (fun _ _ => True) xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  let f := sReFn (by omega)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT R₀))
  let kit := sessDynKit hw64 hw192 RAMMacros.none hfin qc
  have hRops := reSamp_liftSessBaseRed_redOps f (fig8ToSessOps_redOps K decT hOps₀)
  { Reach := Reach, qinVal := hQinVal, reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs =>
      (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit := let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_of_compOps Ans R_re.init _ hRops.1)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep := let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_of_compOps Ans R_re.handle _ hRops.2.1)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin := let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_of_compOps Ans R_re.finish _ hRops.2.2)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outMatch := fun k t s hk ht hR hs hq v hv =>
      let ⟨_, hm, hob⟩ := (hHandle k hk t ht).post
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv
      ⟨hm, (fig8ROutBound_iff_at w n q v.1).mpr hob⟩ }

noncomputable def fig8SimPkg26_of_kitTripleEx (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI sBaseI (sReFn (by omega)))}
    (hfin : GsuppFiniteAll (reSampI sBaseI (sReFn (by omega))) Ans)
    (qc : QueryCode sBaseI) {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    (R₀ : Fig8CRed) (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hT : ∃ Reach, KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in
      (fun t r => Fig8RMatch t r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
      qFuel xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  let T := hT.choose_spec
  Fig8SimPkg26.of_sessOK hw64 hw192 hfin qc R₀ hOps₀ hT.choose hQinVal T.reachVal T.init
    (fun k hk t ht => (T.handle k hk t ht).conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) le_rfl) T.fin

end SimPkgHelpers

/-! ## §2. `compileFsMultiAtomic` Guard Split & Clamp Peeler -/

section CompileFsMultiGuard

theorem compileFsMultiAtomic_guard_holds {ℓ q qep' j t : ℕ} {tL : Option ℕ}
    (hℓ : ℓ < 10 ^ 6) (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    ℓ < 10 ^ 6 ∧
      (q + 1) * (t - healEpoch tL) + j ≤ (qep' + 2) * B0 + B0 * B0 ∧
      min (2 * q) (q + 2) ≤ B0 := by
  intro B0
  have htLt : t < qep' + 2 := (Finset.mem_Ico.mp ht).2
  have hmJ : maxForwardJumps = 25000 := rfl
  have hqB : q + 1 ≤ B0 := by dsimp only [B0]; rw [hmJ]; omega
  have h1 : (q + 1) * (t - healEpoch tL) + j ≤ (q + 1) * (qep' + 2) := by
    have := Nat.mul_le_mul_left (q + 1) (show t - healEpoch tL ≤ qep' + 1 by omega)
    rw [show qep' + 2 = (qep' + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; omega
  have h2 : (q + 1) * (qep' + 2) ≤ (qep' + 2) * B0 := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hqB
  exact ⟨hℓ, h1.trans (h2.trans (Nat.le_add_right _ _)),
    (Nat.min_le_right _ _).trans (by dsimp only [B0]; rw [hmJ]; omega)⟩

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "fsBaseI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
local notation "fsReFn" =>
  sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w

private theorem kitSessTriple_compileFsMultiAtomic_dep {idOf : Party → IdentityKey}
    {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI fsBaseI (fsReFn (by omega)))}
    {hfin : GsuppFiniteAll (reSampI fsBaseI (fsReFn (by omega))) Ans}
    {qc : QueryCode fsBaseI} (stage la : Bool) (j qep qR B0 : ℕ) (R : _)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    {OutP : (Fig8G Pt ℓ).Domain → (fig8SmCodec ℓ Pt).R.denote → Prop} {qFuel xI xS xF : ℕ}
    (hpos : (ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0) → ∃ Reach,
      KitSessTriple hw64 hw192 hfin qc
        (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          (compilePureAuxRed
            (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R))
        Reach Q_in OutP qFuel xI xS xF)
    (hD0 : ∀ t, Q_in t → OutP t (.inl none)) :
    ∃ Reach, KitSessTriple hw64 hw192 hfin qc
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R)
      Reach Q_in OutP qFuel xI xS xF := by
  by_cases hP : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · unfold compileFsMultiAtomic
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]; exact hpos hP
  · unfold compileFsMultiAtomic
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    exact ⟨fun _ _ => True,
      { reachVal := fun _ _ _ _ => trivial
        init := SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
          (fun _ _ _ => Nat.zero_le xI)
        handle := fun _ _ t ht =>
          (kitDummyHandle_fig8Sm (by omega) Ans _).conseq (fun _ _ => trivial)
            (fun _ v _ hv => by change v.1 = .inl none at hv; exact ⟨trivial, hv ▸ hD0 t ht⟩)
            (Nat.zero_le xS)
        fin := fun _ _ => SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun _ _ _ => Nat.zero_le xF) }⟩

omit [BitCodec Pt] in
theorem clamped_redFSAuth_eq_of_le {qep : ℕ} (hqep : qep ≤ q + 4)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
      stage la j tL t =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q).redFSAuth
        stage la j tL t := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  rw [ite_eq_left_of_eq_true _ _ (eq_true hqep), v1SessionRedsHaltedRaw_eq]
  dsimp only; rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

omit [BitCodec Pt] in
theorem clamped_redFSAuth_eq_of_gt {qep : ℕ} (hqep : q + 4 < qep)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
      stage la j tL t =
      if tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧
          t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2) then
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q).redFSAuth
          stage la j tL t
      else
        dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt) := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hqep)), v1SessionRedsHaltedRaw_eq]
  dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

/-- Concrete clamp peeler specialized to `fsCertAns`, `fsQC`, `fig8QinOf`, fuel `q`. -/
noncomputable def fig8SimPkg26_clamped_redFSAuth_std
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hLawfulPt : LawfulBitCodec Pt)
    (qep : ℕ) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {xI xS xF : ℕ} (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hTriple : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      let B0 := (q + 1) * (maxForwardJumps + 1)
      let sIdx := (q + 1) * (t - healEpoch tL) + j
      let qR := min (2 * q) (q + 2)
      let R := Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        (q + 1) B0 1 qep' maxForwardJumps (decide (j = 0)) la tL
        (decide (Party.senderOf t == .A))
      (ℓ < 10 ^ 6 ∧ sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0) →
      ∃ Reach, KitSessTriple hWin.1 hWin.2
        (Ans := fsCertAns C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt C K Dh
          encPt encT decT lam)
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
        (substQueryRed
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la
            sIdx qR)
          (compilePureAuxRed
            (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam qep' qR B0
              ($ᵗ (BitVec 256)))
            (ckaToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R))
        Reach (fig8QinOf Pt ℓ w n)
        (fun tq r => Fig8RMatch tq r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
        q xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) := by
  have hfin : GsuppFiniteAll (reSampI fsBaseI (fsReFn (pos_of_ramWordWindow hWin)))
      (fsCertAns C K Dh encPt encT decT lam w n q) :=
    fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q)
      (pos_of_ramWordWindow hWin) hLawfulPt C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q
  let hQ := fig8QinVal_of_slice (Pt := Pt) hWin hℓ hW
  let mkBase : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
        qc (fig8QinOf Pt ℓ w n) q xI xS xF
        ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep' q).redFSAuth
          stage la j tL t) := fun qep' hqep' htL' ht' =>
    fig8SimPkg26_of_kitTripleEx hWin.1 hWin.2 hfin qc _
      (redOps_compileFsMultiAtomic (idsOf idA idB) stage la ((q + 1) * (t - healEpoch tL) + j)
        qep' (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1)) _) hQ
      (kitSessTriple_compileFsMultiAtomic_dep stage la ((q + 1) * (t - healEpoch tL) + j) qep'
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1)) _ (hTriple qep' hqep' htL' ht')
        fun tq _ => ⟨fig8RMatch_inl_none tq, fig8ROutBound26_inl_none w n q⟩)
  by_cases hqep : qep ≤ q + 4
  · rw [clamped_redFSAuth_eq_of_le hqep]; exact mkBase (qep + 1) (by omega) htL ht
  · rw [clamped_redFSAuth_eq_of_gt (Nat.lt_of_not_ge hqep)]
    exact Fig8SimPkg.ite _ (fun hm => mkBase (q + 4 + 1) (by omega) hm.1 hm.2) fun _ =>
      (dummyFig8SmRed_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) n q hfin qc (fig8QinOf Pt ℓ w n) hQ q).mono_bounds
        (Nat.zero_le xI) (Nat.zero_le xS) (Nat.zero_le xF)

end CompileFsMultiGuard

/-! ## §3. `fig8AdaptQ` Expression Certificates -/

section AdapterExprs

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

theorem exprFitsW_fig8AdaptQ
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (q : (fig8SmCodec ℓ Pt).Q.denote) :
    exprFitsW w enc (fig8AdaptQ ℓ Pt C Dh encPt encT lam) (.cons q .nil) := by
  rcases q with q0 | (q1 | (q2 | (q3 | q4))) <;>
    exact ⟨trivial, by dsimp only [fig8AdaptQ, exprFitsW, Expr.eval, ReductionDsl.Env.get]; trivial⟩

theorem fig8AdaptQ_eval_qenc [BitCodec Pt] (t : (Fig8G Pt ℓ).Domain) :
    match t with
    | .inl (.inl (.inl (.inl x))) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inl (.inl (.inl (ReductionDsl.partyToBool x.1,
            ((ReductionDsl.lpubV x.2.1.1, x.2.1.2), x.2.2)))))
    | .inl (.inl (.inl (.inr x))) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inl (.inl (.inr (ReductionDsl.partyToBool x.1,
            ((ReductionDsl.lpubV x.2.1.1, x.2.1.2),
              ((ReductionDsl.lpubV x.2.2.1.1, x.2.2.1.2), x.2.2.2))))))
    | .inl (.inl (.inr x)) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inl (.inr (ReductionDsl.partyToBool x.1, ReductionDsl.fig8CtV x.2)))
    | .inl (.inr x) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inr (ReductionDsl.partyToBool x.1, ReductionDsl.fig8CtV x.2))
    | .inr p =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inr (ReductionDsl.partyToBool p) := by
  rcases t with (((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;> rfl

end AdapterExprs

end Computational.Proofs.WordRAM.Session.RedFSAuthAdapters
