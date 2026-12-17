/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RedFSAuthCoreCert, isWireOnly, and SrcROutOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and fsMultiSampMacro_subst_sessOK appear in exported statements
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode

/-!
# `#47 redFSAuth` Body Discharges (`Session/RedFSAuthBody`, C7B-FS)

**Not trusted.** Discharges `sessDynKit` dynamic weights (`bSplit ≤ 2 ^ 20`), `noOpExpr` and
`exprFitsW_substExpr` structural lemmas, `redFSAuth_finish_substOK` (`0 ≤ fig8XF`),
`rangeListBucketC_substOK` (`0` work), `.ch` arm discharge (`0 ≤ xS`), and `RedFSAuth4ArmCert`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow)
open ReductionDsl (Comp Env Expr IdKey Iface Ty Var atomicFig8Ops atomicSessionOps atomicSig
  fig8SmCodec fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthBody

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (rangeListBucketC
  redFSAuthMultiBucketProg)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SplitIn fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnv2 exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface
  liftEnv1 liftEnv2 liftEnvFst routerQueryMacro routerStTy substExpr substExpr_eval)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RedFSAuthCoreCert
  exprWork_fig8SplitIn srcROutOK_ch_none)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)

export RedFSAuthPkg (isWireOnly isWireOnly_renameM isWireOnly_substExpr exprFitsW_of_isWireOnly)
export RedFSAuthPkg (isWireOnly_envFst2 isWireOnly_liftEnvFst isWireOnly_liftEnv1
  lExprOK_substPair_wire)

/-! ## §1. `sessDynKit` Dynamic Weights & `fig8SplitIn` Work Bound (`bSplit ≤ 2 ^ 20`) -/

section DynWeights

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "SBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "SReI(" h ")" => reSampI SBaseI (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w h)

theorem sessDynKit_wf_pure_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (SReI(by omega))} (hfin : GsuppFiniteAll (SReI(by omega)) Ans)
    (qc : QueryCode SBaseI) (p : ReductionDsl.AtomicPureOp)
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom (.inl (.inl p))).denote) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f (.inl (.inl (.inl (.inl p)))) x ≤
      1377 * ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost (.inl (.inl (.inl (.inl p)))) +
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW (.inl (.inl (.inl (.inl p)))) x) := by
  have hio := Computational.Proofs.WordRAM.Session.Fig8AstOps.sessPureOpSz_le_ioW
    (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 (.inl (.inl (.inl (.inl p)))) x
  change 1377 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost _ +
      1377 * (Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz ℓ Pt w
        (.inl (.inl (.inl (.inl p)))) x) ≤ _
  omega

theorem sessDynKit_ws_eq_6 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (SReI(by omega))} (hfin : GsuppFiniteAll (SReI(by omega)) Ans)
    (qc : QueryCode SBaseI) (s' : (SReI(by omega)).smp.Samp) (x : _) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.s s' x = 6 := rfl

theorem exprWork_idKeyLitExpr_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (SReI(by omega))} (hfin : GsuppFiniteAll (SReI(by omega)) Ans)
    (qc : QueryCode SBaseI) {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) :
    exprWork (fun o x => (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f (.inl (.inl o)) x)
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) ρ ≤ 2 ^ 19 := by
  have hpbLen : (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]
  have h1 := sessDynKit_wf_pure_le hw64 hw192 hfin qc
    (.pbytesLit 32 (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)) ()
  have h2 := sessDynKit_wf_pure_le hw64 hw192 hfin qc .idKeyOfPbytes
    (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)
  simp only [atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum,
    ReductionDsl.atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
    ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.eval,
    ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io, Sum.elim, hpbLen,
    PNat.val_ofNat] at h1 h2
  have h1' : (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
      (.inl (.inl (.inl (.inl (.pbytesLit 32 (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)))))) () ≤
      1377 * 70 := h1.trans (by norm_num)
  have h2' : (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
      (.inl (.inl (.inl (.inl .idKeyOfPbytes)))) (CryptoVerification.E2E.vecU8 ik.publicKey.bytes) ≤
      1377 * 40 := h2.trans (by norm_num)
  exact (Nat.add_le_add (Nat.add_le_add_left h1' 0) h2').trans (by norm_num)

theorem exprWork_fig8SplitIn_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (SReI(by omega))} (hfin : GsuppFiniteAll (SReI(by omega)) Ans)
    (qc : QueryCode SBaseI) (idOf : Party → IdentityKey) (ρ : Env [.unit]) :
    exprWork (fun o x => (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f (.inl (.inl o)) x)
      (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ 2 ^ 20 := by
  rw [exprWork_fig8SplitIn]
  have hA := exprWork_idKeyLitExpr_le hw64 hw192 hfin qc (idOf .A) ρ
  have hB := exprWork_idKeyLitExpr_le hw64 hw192 hfin qc (idOf .B) ρ
  omega

end DynWeights

/-! ## §2. Op-Free Expressions (`noOpExpr`) & `exprFitsW_substExpr` -/

section NoOpExpr

/-- Syntactic test: `e` contains zero `.op` nodes anywhere inside it. -/
@[expose] def noOpExpr {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => noOpExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b
  | _, _, .take a b | _, _, .appendL _ a b | _, _, .findB _ a b
  | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => noOpExpr a && noOpExpr b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => noOpExpr a && noOpExpr b && noOpExpr c

theorem noOpExpr_renameM {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    noOpExpr (e.renameM ren) = noOpExpr e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih ren
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb => simp only [Expr.renameM, noOpExpr, iha ren, ihb ren]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    simp only [Expr.renameM, noOpExpr, iha ren, ihb _]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    simp only [Expr.renameM, noOpExpr, iha ren, ihb ren, ihc ren]
  | caseOpt _ _ _ iha ihb ihc => simp only [Expr.renameM, noOpExpr, iha ren, ihb ren, ihc _]
  | caseSum _ _ _ iha ihb ihc => simp only [Expr.renameM, noOpExpr, iha ren, ihb _, ihc _]
  | foldrB _ _ _ _ iha ihb ihc => simp only [Expr.renameM, noOpExpr, iha ren, ihb ren, ihc _]

theorem noOpExpr_envFst2 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {a b r : Ty S} :
    ∀ ⦃u⦄ (v : Var [a, b] u), noOpExpr (envFst2 (O := O) (a := a) (b := b) (r := r) v) = true
  | _, .zero | _, .succ .zero => rfl

theorem noOpExpr_liftEnvFst {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {a rStTy : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noOpExpr (liftEnvFst (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ v' => (noOpExpr_renameM _ _).trans (henv v')

theorem noOpExpr_liftEnv1 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {a : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noOpExpr (liftEnv1 envMap v) = true
  | _, .zero => rfl
  | _, .succ v' => (noOpExpr_renameM _ _).trans (henv v')

theorem noOpExpr_substExpr {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true)
    {t : Ty S} (e : Expr O Γ t) (he : noOpExpr e = true) :
    noOpExpr (substExpr envMap e) = true := by
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => cases he
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih envMap henv he
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he
    simp only [substExpr, noOpExpr, iha envMap henv he.1, ihb envMap henv he.2, Bool.and_self]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he
    simp only [substExpr, noOpExpr, iha envMap henv he.1,
      ihb _ (noOpExpr_liftEnv1 henv) he.2, Bool.and_self]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpExpr, iha envMap henv he.1.1, ihb envMap henv he.1.2,
      ihc envMap henv he.2, Bool.and_self]
  | caseOpt _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpExpr, iha envMap henv he.1.1, ihb envMap henv he.1.2,
      ihc _ (noOpExpr_liftEnv1 henv) he.2, Bool.and_self]
  | caseSum _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpExpr, iha envMap henv he.1.1,
      ihb _ (noOpExpr_liftEnv1 henv) he.1.2, ihc _ (noOpExpr_liftEnv1 henv) he.2, Bool.and_self]
  | foldrB _ _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpExpr, iha envMap henv he.1.1, ihb envMap henv he.1.2,
      ihc (liftEnv2 envMap) (fun _ v => by
        rcases v with _ | _ | v''
        · rfl
        · rfl
        · exact (noOpExpr_renameM _ _).trans ((noOpExpr_renameM _ _).trans (henv v''))) he.2,
      Bool.and_self]

theorem noOpExpr_compilePureAuxExpr {S₁ S₂ : ReductionDsl.Sig}
    {O₁ : ReductionDsl.Ops S₁} {O₂ : ReductionDsl.Ops S₂}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₁} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (he : noOpExpr e = true) :
    noOpExpr (compilePureAuxExpr M e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => cases he
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he
    simp only [compilePureAuxExpr, noOpExpr, iha he.1, ihb he.2, Bool.and_self]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [compilePureAuxExpr, noOpExpr, iha he.1.1, ihb he.1.2, ihc he.2, Bool.and_self]

theorem exprWork_of_noOpExpr {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (opW : (o : O.Op) → (O.dom o).denote → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : noOpExpr e = true) (ρ : Env Γ) :
    exprWork opW e ρ = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => cases he
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he ρ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he; simp [exprWork, iha he.1 ρ, ihb he.2 ρ]
  | letE _ _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he; simp [exprWork, iha he.1 ρ, ihb he.2 (.cons _ ρ)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp [exprWork, iha he.1.1 ρ, ihb he.1.2 ρ, ihc he.2 ρ]
  | caseOpt a _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [exprWork, iha he.1.1 ρ, Nat.zero_add]
    cases a.eval ρ with | none => exact ihb he.1.2 ρ | some x => exact ihc he.2 (.cons x ρ)
  | caseSum a _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [exprWork, iha he.1.1 ρ, Nat.zero_add]
    cases a.eval ρ with | inl x => exact ihb he.1.2 (.cons x ρ) | inr y => exact ihc he.2 (.cons y ρ)
  | findB K a _ iha ihb | anyB K a _ iha ihb | mapB K a _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he
    have hl := Computational.Proofs.ReductionDsl.CostAlg.Work.loopX_le_mul K 0 (a.eval ρ)
      fun x => Nat.le_of_eq (ihb he.2 (.cons x ρ))
    have ha := iha he.1 ρ; simp only [exprWork, Nat.mul_zero] at hl ⊢; omega
  | foldrB K a z f iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    have hf : ∀ xs init, Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
        (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprWork opW f (.cons x (.cons acc ρ))) xs init = 0 := by
      intro xs init; induction xs with
      | nil => rfl
      | cons x xs ihx => simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX]; rw [ihx, ihc he.2]
    simp only [exprWork, iha he.1.1 ρ, ihb he.1.2 ρ, hf]

theorem liftQFree_of_noOpExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (he : noOpExpr e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => cases he
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb =>
    rw [noOpExpr, Bool.and_eq_true] at he
    simp only [LiftQFree, liftReX, Fig8Compile.inlOpsE, ReductionDsl.OpQuery.qFree, Bool.and_eq_true]
    exact ⟨iha he.1, ihb he.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    rw [noOpExpr, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [LiftQFree, liftReX, Fig8Compile.inlOpsE, ReductionDsl.OpQuery.qFree, Bool.and_eq_true]
    exact ⟨⟨iha he.1.1, ihb he.1.2⟩, ihc he.2⟩

theorem noOpExpr_of_isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) :
    noOpExpr e = true := by
  induction e with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih he
  | pair _ _ iha ihb | and _ _ iha ihb | letE _ _ iha ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he; simp only [noOpExpr, iha he.1, ihb he.2, Bool.and_self]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [noOpExpr, iha he.1.1, ihb he.1.2, ihc he.2, Bool.and_self]
  | _ => cases he

theorem exprFitsW_renameM {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ren v) = ρ₁.get v) :
    exprFitsW w enc (e.renameM ren) ρ₂ ↔ exprFitsW w enc e ρ₁ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | none | nil | nat _ => simp [Expr.renameM, exprFitsW]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih | len _ ih | tconst _ ih =>
    exact ih ren ρ₁ ρ₂ hEnv
  | mulK _ a ih => simp only [Expr.renameM, exprFitsW, ih ren ρ₁ ρ₂ hEnv, Expr.renameM_eval a hEnv]
  | divK _ _ ih | modK _ _ ih => simp only [Expr.renameM, exprFitsW, ih ren ρ₁ ρ₂ hEnv]
  | add a b iha ihb =>
    simp only [Expr.renameM, exprFitsW, iha ren ρ₁ ρ₂ hEnv, ihb ren ρ₁ ρ₂ hEnv,
      Expr.renameM_eval a hEnv, Expr.renameM_eval b hEnv]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [Expr.renameM, exprFitsW, iha ren ρ₁ ρ₂ hEnv, ihb ren ρ₁ ρ₂ hEnv]
  | cons _ b iha ihb =>
    simp only [Expr.renameM, exprFitsW, iha ren ρ₁ ρ₂ hEnv, ihb ren ρ₁ ρ₂ hEnv, Expr.renameM_eval b hEnv]
  | op _ a ih => simp only [Expr.renameM, exprFitsW, ih ren ρ₁ ρ₂ hEnv, Expr.renameM_eval a hEnv]
  | ite c _ _ ihc iha ihb =>
    simp only [Expr.renameM, exprFitsW, ihc ren ρ₁ ρ₂ hEnv, Expr.renameM_eval c hEnv]
    cases c.eval ρ₁ <;> simp [iha ren ρ₁ ρ₂ hEnv, ihb ren ρ₁ ρ₂ hEnv]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [Expr.renameM, exprFitsW, ihe ren ρ₁ ρ₂ hEnv, Expr.renameM_eval e hEnv]
    cases e.eval ρ₁ with
    | none => simp [ihn ren ρ₁ ρ₂ hEnv]
    | some x =>
      exact and_congr_right fun _ => ihs _ (.cons x ρ₁) (.cons x ρ₂) fun _ v => by
        cases v with | zero => rfl | succ v' => exact hEnv v'
  | caseSum e _ _ ihe ihl ihr =>
    simp only [Expr.renameM, exprFitsW, ihe ren ρ₁ ρ₂ hEnv, Expr.renameM_eval e hEnv]
    cases e.eval ρ₁ with
    | inl x =>
      exact and_congr_right fun _ => ihl _ (.cons x ρ₁) (.cons x ρ₂) fun _ v => by
        cases v with | zero => rfl | succ v' => exact hEnv v'
    | inr y =>
      exact and_congr_right fun _ => ihr _ (.cons y ρ₁) (.cons y ρ₂) fun _ v => by
        cases v with | zero => rfl | succ v' => exact hEnv v'
  | letE e _ ihe ihb =>
    simp only [Expr.renameM, exprFitsW, ihe ren ρ₁ ρ₂ hEnv, Expr.renameM_eval e hEnv]
    exact and_congr_right fun _ => ihb _ (.cons _ ρ₁) (.cons _ ρ₂) fun _ v => by
      cases v with | zero => rfl | succ v' => exact hEnv v'
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    simp only [Expr.renameM, exprFitsW, ihl ren ρ₁ ρ₂ hEnv, Expr.renameM_eval l hEnv]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
      ihp _ (.cons x ρ₁) (.cons x ρ₂) fun _ v => by
        cases v with | zero => rfl | succ v' => exact hEnv v'
  | foldrB _ l z f ihl ihz ihf =>
    simp only [Expr.renameM, exprFitsW, ihl ren ρ₁ ρ₂ hEnv, ihz ren ρ₁ ρ₂ hEnv,
      Expr.renameM_eval l hEnv, Expr.renameM_eval z hEnv]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₃_congr fun j x _ => ?_
    have hE2 : ∀ {t' u' : Ty S} {y : t'.denote} {a : u'.denote} ⦃w'⦄ (v : Var (t' :: u' :: _) w'),
        (Env.cons y (.cons a ρ₂)).get (ReductionDsl.liftRen (ReductionDsl.liftRen ren) v) =
          (Env.cons y (.cons a ρ₁)).get v := by
      intro _ _ _ _ _ v; rcases v with _ | _ | v'' <;> first | rfl | exact hEnv v''
    have hfold : ∀ (xs : List _) acc,
        xs.foldr (fun y a => (f.renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ren))).eval
          (.cons y (.cons a ρ₂))) acc =
        xs.foldr (fun y a => f.eval (.cons y (.cons a ρ₁))) acc := by
      intro xs acc; induction xs with
      | nil => rfl
      | cons y xs ihx => simp only [List.foldr_cons, ihx]; exact Expr.renameM_eval f hE2
    rw [hfold]; exact ihf _ (.cons x (.cons _ ρ₁)) (.cons x (.cons _ ρ₂)) hE2
  | tset _ _ _ ihm ihi iha =>
    simp only [Expr.renameM, exprFitsW, ihm ren ρ₁ ρ₂ hEnv, ihi ren ρ₁ ρ₂ hEnv, iha ren ρ₁ ρ₂ hEnv]

theorem exprFitsW_envFst2 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) {a b r : Ty S} (ρ : Env [.prod a r, b]) :
    ∀ ⦃u⦄ (v : Var [a, b] u), exprFitsW w enc (envFst2 (O := O) (r := r) v) ρ
  | _, .zero | _, .succ .zero => trivial

theorem exprFitsW_liftEnvFst {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} {x : (Ty.prod a rStTy).denote} {ρ : Env Δ}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), exprFitsW w enc (envMap v) ρ) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), exprFitsW w enc (liftEnvFst (rStTy := rStTy) envMap v) (.cons x ρ)
  | _, .zero => trivial
  | _, .succ v' => (exprFitsW_renameM w enc _ (envMap v') ρ (.cons x ρ) (fun _ _ => rfl)).mpr (henv v')

theorem exprFitsW_liftEnv1 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) {a : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} {x : a.denote} {ρ : Env Δ}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), exprFitsW w enc (envMap v) ρ) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), exprFitsW w enc (liftEnv1 envMap v) (.cons x ρ)
  | _, .zero => trivial
  | _, .succ v' => (exprFitsW_renameM w enc _ (envMap v') ρ (.cons x ρ) (fun _ _ => rfl)).mpr (henv v')

theorem exprFitsW_substExpr {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ : Env Δ)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), exprFitsW w enc (envMap v) ρ)
    (he : exprFitsW w enc e (evalEnvMap envMap ρ)) : exprFitsW w enc (substExpr envMap e) ρ := by
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | bool _ | none | nil => trivial
  | nat _ => exact he
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih | len _ ih | tconst _ ih =>
    exact ih envMap ρ henv he
  | mulK _ _ ih => simp only [substExpr, exprFitsW, substExpr_eval]; exact ⟨he.1, ih envMap ρ henv he.2.1, he.2.2⟩
  | divK _ _ ih | modK _ _ ih => exact ⟨he.1, ih envMap ρ henv he.2⟩
  | add _ _ iha ihb | cons _ _ iha ihb =>
    simp only [substExpr, exprFitsW, substExpr_eval]; exact ⟨iha envMap ρ henv he.1, ihb envMap ρ henv he.2.1, he.2.2⟩
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
    exact ⟨iha envMap ρ henv he.1, ihb envMap ρ henv he.2⟩
  | appendL _ _ _ iha ihb => exact ⟨he.1, iha envMap ρ henv he.2.1, ihb envMap ρ henv he.2.2⟩
  | op _ _ ih => simp only [substExpr, exprFitsW, substExpr_eval]; exact ⟨ih envMap ρ henv he.1, he.2.1, he.2.2⟩
  | ite c _ _ ihc iha ihb =>
    simp only [substExpr, exprFitsW, substExpr_eval]; refine ⟨ihc envMap ρ henv he.1, ?_⟩
    cases hc : c.eval (evalEnvMap envMap ρ)
    · simpa [hc] using ihb envMap ρ henv (by simpa [hc] using he.2)
    · simpa [hc] using iha envMap ρ henv (by simpa [hc] using he.2)
  | caseOpt a _ _ iha ihn ihs =>
    simp only [substExpr, exprFitsW, substExpr_eval]; refine ⟨iha envMap ρ henv he.1, ?_⟩
    cases ha : a.eval (evalEnvMap envMap ρ) with
    | none => exact ihn envMap ρ henv (by simpa [ha] using he.2)
    | some x =>
      exact ihs (liftEnv1 envMap) (.cons x ρ) (exprFitsW_liftEnv1 w enc henv)
        (by rw [evalEnvMap_liftEnv1]; simpa [ha] using he.2)
  | caseSum a _ _ iha ihl ihr =>
    simp only [substExpr, exprFitsW, substExpr_eval]; refine ⟨iha envMap ρ henv he.1, ?_⟩
    cases ha : a.eval (evalEnvMap envMap ρ) with
    | inl x =>
      exact ihl (liftEnv1 envMap) (.cons x ρ) (exprFitsW_liftEnv1 w enc henv)
        (by rw [evalEnvMap_liftEnv1]; simpa [ha] using he.2)
    | inr y =>
      exact ihr (liftEnv1 envMap) (.cons y ρ) (exprFitsW_liftEnv1 w enc henv)
        (by rw [evalEnvMap_liftEnv1]; simpa [ha] using he.2)
  | letE _ _ iha ihb =>
    simp only [substExpr, exprFitsW, substExpr_eval]
    refine ⟨iha envMap ρ henv he.1, ihb (liftEnv1 envMap) (.cons _ ρ) (exprFitsW_liftEnv1 w enc henv) ?_⟩
    rw [evalEnvMap_liftEnv1]; exact he.2
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [substExpr, exprFitsW, substExpr_eval]
    refine ⟨he.1, ihl envMap ρ henv he.2.1, fun x hx =>
      ihp (liftEnv1 envMap) (.cons x ρ) (exprFitsW_liftEnv1 w enc henv)
        (by rw [evalEnvMap_liftEnv1]; exact he.2.2 x hx)⟩
  | foldrB _ _ _ f ihl ihz ihf =>
    simp only [substExpr, exprFitsW, substExpr_eval]
    refine ⟨he.1, ihl envMap ρ henv he.2.1, ihz envMap ρ henv he.2.2.1, fun j x hx => ?_⟩
    have hfn : (fun y a => f.eval (evalEnvMap (liftEnv2 envMap) (.cons y (.cons a ρ)))) =
        (fun y a => f.eval (.cons y (.cons a (evalEnvMap envMap ρ)))) := by
      funext y a; rw [evalEnvMap_liftEnv2]
    rw [hfn]
    refine ihf (liftEnv2 envMap) (.cons x (.cons _ ρ)) (fun _ v => ?_)
      (by simp only [evalEnvMap_liftEnv2]; exact he.2.2.2 j x hx)
    match v with
    | .zero | .succ .zero => trivial
    | .succ (.succ v'') =>
      exact (exprFitsW_renameM w enc _ (exprWk1 (envMap v'')) (.cons _ ρ) (.cons x (.cons _ ρ))
        (fun _ _ => rfl)).mpr
        ((exprFitsW_renameM w enc _ (envMap v'') ρ (.cons _ ρ) (fun _ _ => rfl)).mpr (henv v''))
  | tset _ _ _ ihm ihi iha =>
    exact ⟨ihm envMap ρ henv he.1, ihi envMap ρ henv he.2.1, iha envMap ρ henv he.2.2⟩

theorem lExprOK_pair_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t rStTy : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    (henvNo : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true)
    (heNo : noOpExpr e = true) (hrNo : noOpExpr rExpr = true)
    (hFit : ∀ ρ, P ρ →
      (∀ ⦃u⦄ (v : Var Γ u), exprFitsW w (aEnc ℓ Pt) (envMap v) ρ) ∧
      exprFitsW w (aEnc ℓ Pt) e (evalEnvMap envMap ρ) ∧ exprFitsW w (aEnc ℓ Pt) rExpr ρ)
    (hPost : ∀ ρ, P ρ → Q ρ (e.eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr) Q 0 := by
  have hp : noOpExpr (.pair (substExpr envMap e) rExpr) = true :=
    (Bool.and_eq_true _ _).mpr ⟨noOpExpr_substExpr envMap henvNo e heNo, hrNo⟩
  refine ⟨liftQFree_of_noOpExpr _ hp, fun ρ hP _ => ?_⟩
  have ⟨hf1, hf2, hf3⟩ := hFit ρ hP
  refine ⟨⟨exprFitsW_substExpr w (aEnc ℓ Pt) envMap e ρ hf1 hf2, hf3⟩,
    by rw [exprWork_of_noOpExpr _ _ hp ρ], ?_⟩
  simpa [Expr.eval, substExpr_eval] using hPost ρ hP

theorem env_get_zero {S : ReductionDsl.Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by rcases ρ with _ | ⟨x, ρ'⟩; rfl

theorem env_get_succ {S : ReductionDsl.Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ b) : ρ.get (.succ v) = (envTl ρ).get v := by
  rcases ρ with _ | ⟨x, ρ'⟩; rfl

end NoOpExpr

/-! ## §3. `redFSAuthMultiBucketProg.finish` Discharge (`0 ≤ fig8XF`) -/

section FinishDischarge

open _root_.CryptoGames.SM.Engine (cAuthOKE cCanonE cGsCorrs cGsLeaks cGsTy cGsWin esAbort esG
  optNatLit)
open _root_.CryptoGames.SM (boolEq healedByE leN ltOptE maxN optNatEqE receiverOfE senderOfE
  validGuessE)

theorem exprFitsW_optNatLit {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} (tL : Option ℕ) (ρ : Env Γ)
    (hL : ∀ l, tL = some l → Fits w l) :
    exprFitsW w enc (optNatLit (O' := O) (Γ' := Γ) tL) ρ := by
  cases tL with | none => trivial | some l => exact hL l rfl

structure RedFSAuthFinishBudget (w L : ℕ) (tL : Option ℕ) : Prop where
  twoFits : Fits w 2
  threeFits : Fits w 3
  lFits : Fits w L
  tLFits : ∀ l, tL = some l → Fits w (l + 3)

theorem redFSAuthFinishBudget_of_bounds {w q qep' : ℕ} {tL : Option ℕ}
    (hw64 : 64 ≤ w) (hq : Fits w (q + 9)) (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    RedFSAuthFinishBudget w (q + 1) tL := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hq' : q + 9 < 2 ^ w := hq
  refine ⟨lt_of_lt_of_le (by norm_num) hpow, lt_of_lt_of_le (by norm_num) hpow,
    by unfold Fits; omega, fun l hEq => ?_⟩
  subst hEq
  have hmem : (some l : Option ℕ) ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) := htL
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    reduceCtorEq, false_or] at hmem
  obtain ⟨m, hm, hmeq⟩ := hmem; cases hmeq; unfold Fits; omega

private theorem noOpExpr_cAuthOKE {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {O : ReductionDsl.Ops (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
    {vpT : Ty (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
    {Γ' : List (Ty (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
    (L Δ : ℕ) (tL : Expr O Γ' (.opt .nat)) (tStar : Expr O Γ' .nat) (s : Expr O Γ' (cGsTy vpT))
    (htL : noOpExpr tL = true) (htS : noOpExpr tStar = true) (hs : noOpExpr s = true) :
    noOpExpr (cAuthOKE L Δ tL tStar s) = true := by
  unfold cAuthOKE cCanonE validGuessE healedByE optNatEqE receiverOfE
  simp [Expr.v0, Expr.v1, Expr.v2, noOpExpr, htL, htS, hs, cGsLeaks, cGsCorrs, leN, maxN,
    ltOptE, boolEq]

private theorem exprFitsW_compilePureAux_cAuthOKE {KC Γ CCoins T I KR RSt K SS RS M' E : Type}
    {S₂ : ReductionDsl.Sig}
    {O₁ : ReductionDsl.Ops (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M' E)}
    {O₂ : ReductionDsl.Ops S₂} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M' E) T₁}
    {I₂ : Iface S₂ T₁} {auxT : Ty S₂} (M : PureAuxBundle _ S₂ O₁ O₂ I₁ I₂ auxT)
    (w : ℕ) (enc : (b : S₂.Base) → S₂.den b → List Bool)
    {vpT : Ty (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M' E)}
    {Γ' : List (Ty (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M' E))}
    (L : ℕ) (tL : Option ℕ) (tStar : Expr O₁ Γ' .nat) (s : Expr O₁ Γ' (cGsTy vpT))
    (ρ : Env (ReductionDsl.MacroLift.mapCtx M.fSort auxT Γ')) (hB : RedFSAuthFinishBudget w L tL)
    (htS : exprFitsW w enc (compilePureAuxExpr M tStar) ρ)
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cAuthOKE L 3 (optNatLit tL) tStar s)) ρ := by
  have htLF : exprFitsW w enc (compilePureAuxExpr M (optNatLit (O' := O₁) (Γ' := Γ') tL)) ρ := by
    cases tL with
    | none => trivial
    | some l =>
      have h3 := hB.tLFits l rfl; simp only [optNatLit, compilePureAuxExpr, exprFitsW]
      unfold Fits at h3 ⊢; omega
  have htLEv : (compilePureAuxExpr M (optNatLit (O' := O₁) (Γ' := Γ') tL)).eval ρ = tL := by
    cases tL <;> rfl
  unfold cAuthOKE cCanonE validGuessE healedByE optNatEqE receiverOfE
    cGsLeaks cGsCorrs leN maxN ltOptE boolEq
  have h1 : Fits w 1 := Nat.lt_of_le_of_lt (by decide : 1 ≤ 2) hB.twoFits
  have htwo := hB.twoFits; have hthree := hB.threeFits; have hL := hB.lFits
  simp only [Expr.v0, Expr.v1, Expr.v2, leN, ReductionDsl.MacroLift.mapVarAux,
    compilePureAuxExpr, exprFitsW, Expr.eval, ReductionDsl.Env.get, htLEv,
    htLF, htS, hs, htwo, hthree, hL, h1, and_true, true_and, ite_self]
  refine ⟨⟨⟨?_, ?_⟩, fun _ _ => by cases tL <;> trivial⟩, fun _ _ => by cases tL <;> trivial⟩
  · cases tL with | none => trivial | some l => exact hB.tLFits l rfl
  · refine ⟨fun _ _ _ => ?_, by cases List.foldr _ none _ <;> cases tL <;> trivial⟩
    split
    · cases List.foldr _ none _ <;> trivial
    · trivial

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsReI" =>
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)

private theorem redFSAuth_finish_substOK_aux
    {Ans : AnsPred FsReI} {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FsReI}
    {qep' qR B0 : ℕ}
    (M : PureAuxBundle _ (atomicSig ℓ Pt)
      (Computational.Proofs.SessionCostedFig8.BundlesCompilers.fig8CkaOpsShallow
        ℓ Pt C Dh encPt encT idOf lam B0) FOps _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey))
    (adσ : Ty (atomicSig ℓ Pt))
    (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s))
    (qImpl : (g : FSHdrTag) → Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [(fsaeadMultiAtomicIface ℓ Pt qep' qR B0).dom g, routerStTy ℓ Pt]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).cod g) (routerStTy ℓ Pt)))
    (la gMain par : Bool) (q maxSkip : ℕ) (tL : Option ℕ)
    (hBud : RedFSAuthFinishBudget w (q + 1) tL) :
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxSkip gMain la tL par
    let env3 := liftEnvFst (a := mapTy M.fSort R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := FOps) (a := adσ) (b := .bool) (r := routerStTy ℓ Pt))))
    ∀ {P : _ → Prop},
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        P (Comp.wkTop3 (compilePureAuxComp M R.finish)) (fun _ _ => True) 0 := by
  intro R env3 P
  have hE3 := noOpExpr_liftEnvFst (a := mapTy M.fSort R.σ) (rStTy := routerStTy ℓ Pt)
    (noOpExpr_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
      (noOpExpr_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
        (noOpExpr_envFst2 (O := FOps) (a := adσ) (b := .bool) (r := routerStTy ℓ Pt))))
  have hE4 := noOpExpr_liftEnvFst (a := mapTy M.fSort R.σ) (rStTy := routerStTy ℓ Pt) hE3
  have hFit3 : ∀ ρ, ∀ ⦃u⦄ (v : Var _ u), exprFitsW w (aEnc ℓ Pt) (env3 v) ρ := by
    intro ρ; rcases ρ with _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, ρ0⟩⟩⟩
    exact exprFitsW_liftEnvFst w (aEnc ℓ Pt) (exprFitsW_liftEnvFst w (aEnc ℓ Pt)
      (exprFitsW_liftEnvFst w (aEnc ℓ Pt) (exprFitsW_envFst2 w (aEnc ℓ Pt) ρ0)))
  have hRet4 : ∀ {e : Expr FOps _ .bool} {P4 : Env _ → Prop},
      noOpExpr e = true → (∀ ρ, exprFitsW w (aEnc ℓ Pt) e ρ) →
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl (liftEnvFst (rStTy := routerStTy ℓ Pt) env3)
        (.snd (.var .zero)) P4 (.ret e) (fun _ _ => True) 0 := fun heNo heFit =>
    .ret (lExprOK_pair_noOp hE4 heNo rfl (fun ρ _ => ⟨by
      rcases ρ with _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, ρ0⟩⟩⟩⟩
      exact exprFitsW_liftEnvFst w (aEnc ℓ Pt) (hFit3 (.cons x3 (.cons x2 (.cons x1 ρ0)))),
      heFit _, trivial⟩) (fun _ _ => trivial))
  dsimp only [R, redFSAuthMultiBucketProg, compilePureAuxComp, Comp.wkTop3, Comp.renameM]
  refine SubstOK.bind (Bc := 0) (Bk := 0) (fun _ _ => True)
    (.ret (lExprOK_pair_noOp (rExpr := .snd (.var .zero)) hE3 rfl rfl
      (fun ρ _ => ⟨hFit3 ρ, ⟨trivial, trivial⟩, trivial⟩) (fun _ _ => trivial))) ?_
  refine SubstOK.ite (Bb := 0) (Bbody := 0)
    ⟨rfl, fun _ _ _ => ⟨trivial, Nat.zero_le _, trivial⟩⟩ (hRet4 rfl fun _ => trivial)
    (.caseOpt (Be := 0) (Bbody := 0) (fun _ _ => True)
      ⟨rfl, fun _ _ _ => ⟨trivial, Nat.zero_le _, fun _ _ => trivial⟩⟩ (hRet4 rfl fun _ => trivial)
      (.ret (lExprOK_pair_noOp (rExpr := exprWk1 (.snd (.var .zero))) (noOpExpr_liftEnv1 hE4) ?_ rfl
        (fun ρ _ => ⟨by
          rcases ρ with _ | ⟨tw, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, ρ0⟩⟩⟩⟩⟩
          exact exprFitsW_liftEnv1 w (aEnc ℓ Pt)
            (exprFitsW_liftEnvFst w (aEnc ℓ Pt) (hFit3 (.cons x3 (.cons x2 (.cons x1 ρ0))))),
          ?_, trivial⟩) (fun _ _ => trivial))))
  · refine (noOpExpr_renameM _ _).trans (noOpExpr_compilePureAuxExpr M _ ?_)
    simp only [Expr.v0, Expr.v1, noOpExpr, esAbort, esG, senderOfE, cGsWin, Bool.and_true, Bool.true_and]
    cases par <;> exact noOpExpr_cAuthOKE _ _ _ _ _ (by cases tL <;> rfl) rfl rfl
  · have h1 : Fits w 1 := Nat.lt_of_le_of_lt (by decide : 1 ≤ 2) hBud.twoFits
    rcases ρ with _ | ⟨tw, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, ρ0⟩⟩⟩⟩⟩
    refine (exprFitsW_renameM w (aEnc ℓ Pt) _ _
      (.cons tw (.cons x4.1 (.cons x3.1 (.cons x2.1 (.cons x1.1 .nil))))) _ ?_).mpr ?_
    · intro _ v; rcases v with _ | _ | _ | _ | _ | v5 <;> first | rfl | nomatch v5
    · refine ⟨⟨⟨trivial, trivial⟩, exprFitsW_compilePureAux_cAuthOKE M w (aEnc ℓ Pt) (q + 1) tL
        (.var .zero) (.fst (.fst (.var (.succ .zero)))) _ hBud trivial trivial⟩, trivial, ?_⟩
      cases par <;> exact ⟨⟨hBud.twoFits, trivial⟩, h1⟩

theorem redFSAuth_finish_substOK
    {Ans : AnsPred FsReI} {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FsReI}
    (stage la gMain par : Bool) (sIdx q qep' qR B0 maxSkip : ℕ) (tL : Option ℕ)
    (hBud : RedFSAuthFinishBudget w (q + 1) tL) {P : _ → Prop} :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxSkip gMain la tL par
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := FOps)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := .bool) (r := routerStTy ℓ Pt))))
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
      P (Comp.wkTop3 (compilePureAuxComp M R.finish)) (fun _ _ => True) 0 :=
  redFSAuth_finish_substOK_aux
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    _ _ _ la gMain par q maxSkip tL hBud

theorem rangeListBucketC_substOK
    {Ans : AnsPred FsReI} {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FsReI}
    (stage la : Bool) (sIdx qep' qR B0 L : ℕ) (hL : Fits w L)
    {Γ' : List _} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var _ u → Expr FOps Δ u) (rExpr : Expr FOps Δ (routerStTy ℓ Pt))
    {P : Env Δ → Prop} (hrNo : noOpExpr rExpr = true)
    (hrFit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) rExpr ρ) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl envMap rExpr P
      (compilePureAuxComp M (rangeListBucketC L (Γ' := Γ')))
      (fun ρ v => v.1.length = L ∧ (∀ k ∈ v.1, k < L) ∧ v.2 = rExpr.eval ρ) 0 := by
  intro M mapSamp qImpl
  have h0 : Fits w 0 := Nat.pos_of_ne_zero fun h => by have : L < 0 := h ▸ hL; omega
  have h1 : Fits w 1 := by
    by_cases hL0 : L = 0
    · exact Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
    · unfold Fits at hL ⊢; omega
  dsimp only [rangeListBucketC, compilePureAuxComp]
  refine (SubstOK.bind (Bc := 0) (Bk := 0)
    (fun ρ (v : (Ty.prod (.prod .nat (.list .nat)) (routerStTy ℓ Pt)).denote) =>
      v.1.1 = L ∧ v.1.2.length = L ∧ (∀ k ∈ v.1.2, k < L) ∧ v.2 = rExpr.eval ρ)
    (.iter L (Be := 0) (Bb := 0)
      (fun ρ j (v : (Ty.prod (.prod .nat (.list .nat)) (routerStTy ℓ Pt)).denote) =>
        v.1.1 = j ∧ v.1.2.length = j ∧ (∀ k ∈ v.1.2, k < j) ∧ v.2 = rExpr.eval ρ)
      hL
      ⟨liftQFree_of_noOpExpr _ (by simp [compilePureAuxExpr, substExpr, noOpExpr, hrNo]),
        fun ρ hP _ => by
          refine ⟨⟨⟨h0, trivial⟩, hrFit ρ hP⟩,
            le_of_eq (exprWork_of_noOpExpr _ _ (by simp [compilePureAuxExpr, substExpr, noOpExpr, hrNo]) ρ),
            ⟨rfl, rfl, fun k hk => by simp [Expr.eval, substExpr, compilePureAuxExpr] at hk, rfl⟩⟩⟩
      fun j hj => .ret
        ⟨liftQFree_of_noOpExpr _ (by
          simp [Expr.v0, ReductionDsl.MacroLift.mapVarAux, compilePureAuxExpr, substExpr, liftEnvFst, noOpExpr]),
         fun ρ' hp _ => by
          rcases ρ' with _ | ⟨⟨⟨jVal, xs⟩, rVal⟩, ρ⟩
          obtain ⟨_, hj1, hlen, hmem, hr⟩ := hp
          dsimp only [envHd_cons, envTl_cons] at hj1 hlen hmem hr; subst hj1
          have hFitsJ1 : Fits w (jVal + 1) := by unfold Fits at hL ⊢; omega
          have hFitsLen : Fits w (xs.length + 1) := by unfold Fits at hL ⊢; omega
          refine ⟨⟨⟨⟨trivial, h1, hFitsJ1⟩, ⟨trivial, trivial, hFitsLen⟩⟩, trivial⟩,
            le_of_eq (exprWork_of_noOpExpr _ _ (by
              simp [Expr.v0, ReductionDsl.MacroLift.mapVarAux, compilePureAuxExpr, substExpr, liftEnvFst, noOpExpr]) _),
            ⟨rfl, congrArg (· + 1) hlen, fun k hk => by
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact Nat.lt_succ_self k
              · exact Nat.lt_succ_of_lt (hmem k hk'), hr⟩⟩⟩)
    (.ret ⟨liftQFree_of_noOpExpr _ (by
        simp [Expr.v0, ReductionDsl.MacroLift.mapVarAux, compilePureAuxExpr, substExpr, liftEnvFst, noOpExpr]),
      fun ρ' hp _ => by
        rcases ρ' with _ | ⟨⟨⟨_, xs⟩, rVal⟩, ρ⟩
        obtain ⟨_, _, hlen, hmem, hr⟩ := hp
        dsimp only [envHd_cons, envTl_cons] at hlen hmem hr
        exact ⟨⟨trivial, trivial⟩, le_of_eq (exprWork_of_noOpExpr _ _ (by
          simp [Expr.v0, ReductionDsl.MacroLift.mapVarAux, compilePureAuxExpr, substExpr, liftEnvFst, noOpExpr]) _),
          ⟨hlen, hmem, hr⟩⟩⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end FinishDischarge

/-! ## §4. `.ch` Arm Discharge & `RedFSAuth4ArmCert` -/

section LiveCert

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SReI" =>
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

theorem SubstOK.of_false {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Ans : AnsPred SReI} {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) SReI}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁} {rStTy : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} (hFalse : ∀ ρ, ¬ P ρ) (c : Comp FOps I₁ Γ t)
    {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} (B : ℕ) :
    SubstOK K decT hw0 enc Ans Wd mapSamp qImpl envMap rExpr P c Q B :=
  .direct ⟨fun ρ hp => (hFalse ρ hp).elim, fun ρ hp => (hFalse ρ hp).elim,
    fun ρ hp => (hFalse ρ hp).elim⟩

/-- Generic 5-arm `handle` shell with opaque sibling arms. -/
@[expose] def mkHandle5Arm {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {esT q0T q1T q2T q3T q4T r0T r1T r2T r3T r4T : Ty S}
    (cTr : Comp O I [q0T, .sum q0T q1T, .sum (.sum q0T q1T) q2T, .sum (.sum (.sum q0T q1T) q2T) q3T,
        .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
        .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
      (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))
    (cDl : Comp O I [q2T, .sum (.sum q0T q1T) q2T, .sum (.sum (.sum q0T q1T) q2T) q3T,
        .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
        .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
      (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))
    (cIj : Comp O I [q3T, .sum (.sum (.sum q0T q1T) q2T) q3T,
        .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
        .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
      (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))
    (cCr : Comp O I [q4T,
        .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
        .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
      (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat)))) :
    Comp O I [.prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
      (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))) :=
  .bind (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.var (.succ .zero)))))
    (.caseSum (.snd (.snd (.var .zero)))
      (.caseSum (.var .zero)
        (.caseSum (.var .zero)
          (.caseSum (.var .zero) cTr
            (.ret (.pair (.inl (.inl (.inl (.inr .none))))
              (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
          cDl)
        cIj)
      cCr)

theorem substOK_caseSum_wire
    {Ans : AnsPred SReI} {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) SReI}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁} {rStTy : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {e : Expr FOps Γ (.sum a b)} {l : Comp FOps I₁ (a :: Γ) t}
    {r : Comp FOps I₁ (b :: Γ) t} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    (PL : Env Δ → a.denote → Prop) (PR : Env Δ → b.denote → Prop) (Bbody : ℕ)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) (he : isWireOnly e = true)
    (hBranch : ∀ ρ, P ρ →
      (∀ x, (substExpr envMap e).eval ρ = .inl x → PL ρ x) ∧
      (∀ y, (substExpr envMap e).eval ρ = .inr y → PR ρ y))
    (hl : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ PL (envTl ρ') (envHd ρ')) l (fun ρ' v => Q (envTl ρ') v) Bbody)
    (hr : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ PR (envTl ρ') (envHd ρ')) r (fun ρ' v => Q (envTl ρ') v) Bbody) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl envMap rExpr P (.caseSum e l r) Q Bbody := by
  have hs := isWireOnly_substExpr envMap henv e he
  have hsNo := noOpExpr_of_isWireOnly _ hs
  exact SubstOK.conseq (SubstOK.caseSum (Be := 0) (Bbody := Bbody) PL PR
    ⟨liftQFree_of_noOpExpr _ hsNo, fun ρ hp _ =>
      ⟨exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hs ρ, by rw [exprWork_of_noOpExpr _ _ hsNo ρ],
        hBranch ρ hp⟩⟩ hl hr) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bbody).le

private theorem mkHandle5Arm_ch_substOK
    {Ans : AnsPred SReI} {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) SReI}
    {S₀ : ReductionDsl.Sig} {O₀ : ReductionDsl.Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface S₀ T₀} {I₁ : Iface (atomicSig ℓ Pt) T₀} {auxT rStTy adσ bQ : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₀ (atomicSig ℓ Pt) O₀ FOps I₀ I₁ auxT)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    {esT q0T q1T q2T q3T q4T r0T r1T r2T r3T r4T : Ty S₀}
    (cTr : Comp O₀ I₀ _ _) (cDl : Comp O₀ I₀ _ _) (cIj : Comp O₀ I₀ _ _) (cCr : Comp O₀ I₀ _ _)
    (axVal : auxT.denote) (xCh : (mapTy M.fSort q1T).denote)
    (Pre Post : ((mapTy M.fSort (.prod esT (.opt .nat))).denote × auxT.denote) × rStTy.denote → Prop)
    (hStep : ∀ sr, Pre sr → Post sr)
    (QOut : (mapTy M.fSort (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T)).denote → Prop)
    (hOut : QOut (.inl (.inl (.inl (.inr none))))) :
    let qSumT : Ty S₀ := .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T
    let rSumT : Ty S₀ := .sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T
    let cH := mkHandle5Arm (esT := esT) (q0T := q0T) (q1T := q1T) (q2T := q2T) (q3T := q3T)
      (q4T := q4T) (r0T := r0T) (r1T := r1T) (r2T := r2T) (r3T := r3T) (r4T := r4T) cTr cDl cIj cCr
    let env3 := liftEnvFst (a := mapTy M.fSort (.prod esT (.opt .nat))) (rStTy := rStTy)
      (liftEnvFst (a := mapTy M.fSort qSumT) (rStTy := rStTy)
        (liftEnvFst (a := auxT) (rStTy := rStTy) (envFst2 (O := FOps) (a := adσ) (b := bQ) (r := rStTy))))
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = .inl (.inl (.inl (.inr xCh))) ∧ (envHd (envTl (envTl ρ))).1 = axVal)
      (Comp.wkTop3 (compilePureAuxComp M cH))
      (fun _ (v : (Ty.prod (.prod (mapTy M.fSort rSumT) (mapTy M.fSort (.prod esT (.opt .nat)))) rStTy).denote) =>
        Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) 0 := by
  intro qSumT rSumT cH env3
  have hW3 := isWireOnly_liftEnvFst (a := mapTy M.fSort (.prod esT (.opt .nat))) (rStTy := rStTy)
    (isWireOnly_liftEnvFst (a := mapTy M.fSort qSumT) (rStTy := rStTy)
      (isWireOnly_liftEnvFst (a := auxT) (rStTy := rStTy)
        (isWireOnly_envFst2 (O := FOps) (a := adσ) (b := bQ) (r := rStTy))))
  dsimp only [mapTy, qSumT, rSumT, cH, mkHandle5Arm, compilePureAuxComp, compilePureAuxExpr,
    Comp.wkTop3, Comp.renameM, Expr.renameM, ReductionDsl.liftRen, ReductionDsl.MacroLift.mapVarAux]
  refine SubstOK.bind (Bc := 0) (Bk := 0)
    (fun ρ v => v.1.1 = (envHd ρ).1.1 ∧ v.1.2.1 = (envHd ρ).1.2 ∧
      v.1.2.2 = .inl (.inl (.inl (.inr xCh))) ∧ v.2 = (envHd ρ).2)
    (.ret (lExprOK_substPair_wire (rExpr := .snd (.var .zero)) hW3 rfl rfl fun ρ hp => by
      simp only [mapTy, qSumT, env3, substExpr, liftEnvFst, exprWk1, Expr.renameM, Expr.eval,
        env_get_succ, env_get_zero]; exact ⟨trivial, trivial, hp.2.1, trivial⟩)) ?_
  refine substOK_caseSum_wire (fun _ y1 => y1 = Sum.inl (Sum.inl (Sum.inr xCh))) (fun _ _ => False) 0
    (isWireOnly_liftEnvFst hW3) rfl (fun ρ1 hp1 =>
      ⟨fun x hx => by simp only [substExpr, liftEnvFst, Expr.eval, env_get_zero] at hx; rw [hp1.2.2.2.1] at hx; cases hx; rfl,
       fun y hy => by simp only [substExpr, liftEnvFst, Expr.eval, env_get_zero] at hy; rw [hp1.2.2.2.1] at hy; cases hy⟩)
    ?_ (SubstOK.of_false (fun _ h => h.2) _ 0)
  refine substOK_caseSum_wire (fun _ y2 => y2 = Sum.inl (Sum.inr xCh)) (fun _ _ => False) 0
    (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hW3)) rfl (fun ρ2 hp2 =>
      ⟨fun x hx => by simp only [substExpr, liftEnv1, Expr.eval, env_get_zero] at hx; rw [hp2.2] at hx; cases hx; rfl,
       fun y hy => by simp only [substExpr, liftEnv1, Expr.eval, env_get_zero] at hy; rw [hp2.2] at hy; cases hy⟩)
    ?_ (SubstOK.of_false (fun _ h => h.2) _ 0)
  refine substOK_caseSum_wire (fun _ y3 => y3 = Sum.inr xCh) (fun _ _ => False) 0
    (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hW3))) rfl (fun ρ3 hp3 =>
      ⟨fun x hx => by simp only [substExpr, liftEnv1, Expr.eval, env_get_zero] at hx; rw [hp3.2] at hx; cases hx; rfl,
       fun y hy => by simp only [substExpr, liftEnv1, Expr.eval, env_get_zero] at hy; rw [hp3.2] at hy; cases hy⟩)
    ?_ (SubstOK.of_false (fun _ h => h.2) _ 0)
  refine substOK_caseSum_wire (fun _ _ => False) (fun _ _ => True) 0
    (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hW3)))) rfl
    (fun ρ4 hp4 => ⟨(fun x hx => by simp only [substExpr, liftEnv1, Expr.eval, env_get_zero] at hx; rw [hp4.2] at hx; cases hx),
      fun _ _ => trivial⟩) (SubstOK.of_false (fun _ h => h.2) _ 0) ?_
  exact .ret (lExprOK_substPair_wire (rExpr := exprWk1 (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero))))))
    (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hW3)))))
    rfl rfl fun ρ5 hp5 => by
      dsimp only [mapTy, qSumT, substExpr, liftEnv1, liftEnvFst, exprWk1]
      simp only [Expr.renameM, Expr.eval, env_get_succ, env_get_zero]
      obtain ⟨⟨⟨⟨⟨⟨hPre, _, hAx⟩, hesEq, hwinEq, _, hrEq⟩, _⟩, _⟩, _⟩, _⟩ := hp5
      have hSt : ((envHd (envTl (envTl (envTl (envTl ρ5))))).1.1,
          (envHd (envTl (envTl (envTl (envTl ρ5))))).1.2.1) =
          (envHd (envTl (envTl (envTl (envTl (envTl ρ5)))))).1 := Prod.ext hesEq hwinEq
      refine ⟨?_, hOut⟩; rw [hSt, hrEq, ← hAx]; exact hStep _ hPre)

end LiveCert

section LiveCertApi

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsReI(" h ")" =>
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w h)

theorem redFSAuth_handle_ch_substOK {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (FsReI(hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0))}
    (stage la gMain par : Bool) (sIdx qep' qR B0 maxSkip : ℕ) (tL : Option ℕ)
    (Pre Post : ((mapTy (fSortCKA ℓ Pt)
        (redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxSkip gMain la tL par).σ).denote ×
      (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (hStep : ∀ sr, Pre sr → Post sr) (p : Party)
    (m0 m1 : CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
    (rOpt : Option (BitVec 256)) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxSkip gMain la tL par
    let tq : (Fig8G Pt ℓ).Domain := .inl (.inl (.inl (.inr (p, m0, m1, rOpt))))
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := FOps) (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Comp.wkTop3 (compilePureAuxComp M R.handle))
      (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
        Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
          (48 * ℓ + 2 ^ 28 * (q + 2)) tq v.1.1) 0 := by
  intro M R tq mapSamp qImpl env3
  obtain ⟨xCh, hChEq⟩ : ∃ xCh, (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
      (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) = .inl (.inl (.inl (.inr xCh))) := ⟨_, rfl⟩
  obtain ⟨cTr, cDl, cIj, cCr, hEqH⟩ : ∃ cTr cDl cIj cCr, R.handle = mkHandle5Arm cTr cDl cIj cCr :=
    ⟨_, _, _, _, rfl⟩
  have hMain := mkHandle5Arm_ch_substOK (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (adσ := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
    (bQ := (fig8SmCodec ℓ Pt).Q) M mapSamp qImpl cTr cDl cIj cCr (idOf .A, idOf .B) xCh
    Pre Post hStep (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
      (48 * ℓ + 2 ^ 28 * (q + 2)) tq) (srcROutOK_ch_none _ _ _ p m0 m1 rOpt)
  dsimp only at hMain; rw [← hEqH] at hMain
  exact hMain.conseq (fun ρ hp => ⟨hp.1, hp.2.1.trans hChEq, hp.2.2⟩) (fun _ _ _ hq => hq) le_rfl

/-- Shared residual certificate body parameterized by an arm filter `ArmP`. -/
abbrev FsAuthCertBody (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (idA idB : IdentityKey) (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t xI xS : ℕ)
    (needMono : Bool) (ArmP : (Fig8G Pt ℓ).Domain → Prop) : Prop :=
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
  let hfin : GsuppFiniteAll (FsReI(hw0)) Ans :=
    fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2)
  let idOf := idsOf idA idB
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let R := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps (decide (j = 0)) la tL
    (decide (Party.senderOf t == .A))
  let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
    fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  ∃ (Reach : ℕ → ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
        (routerStTy ℓ Pt).denote → Prop)
    (rInitPred : (routerStTy ℓ Pt).denote → Prop) (bInit : ℕ),
    (2 ^ 20 + bInit ≤ xI) ∧
    (rInitPred (fun _ => (false, none), fun _ => (false, none))) ∧
    (∀ k s r, k ≤ q → Reach k (s, r) →
      ValFitsW w (aEnc ℓ Pt) (.prod (.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey)) (routerStTy ℓ Pt))
        (s, r) ∧ s.2 = (idOf .A, idOf .B)) ∧
    (needMono = true → ∀ k < q, ∀ sr, Reach (k + 1) sr → Reach k sr) ∧
    (SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt)
            (envId1 (O := FOps) (a := .unit)))))
      (.snd (.var .zero))
      (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rInitPred (envHd ρ).2)
      (Comp.wkTop2 (compilePureAuxComp M R.init))
      (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
        Reach q ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit) ∧
    (∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq → ArmP tq →
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
              (envFst2 (O := FOps)
                (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
                (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)))))
        (.snd (.var .zero))
        (fun ρ => Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
          SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
            (48 * ℓ + 2 ^ 28 * (q + 2)) tq v.1.1) xS)

structure RedFSAuthLiveCert (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t xI xS : ℕ) : Prop where
  spec : FsAuthCertBody (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt idA idB stage la
    j qep' tL t xI xS false (fun _ => True)

structure RedFSAuth4ArmCert (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t xI xS : ℕ) : Prop where
  spec : FsAuthCertBody (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt idA idB stage la
    j qep' tL t xI xS true (fun tq => ∀ p m0 m1 rOpt, tq ≠ .inl (.inl (.inl (.inr (p, m0, m1, rOpt)))))

theorem RedFSAuth4ArmCert.toLiveCert {hWin : RAMWordWindow w} {hLawfulPt : LawfulBitCodec Pt}
    {idA idB : IdentityKey} {stage la : Bool} {j qep' : ℕ} {tL : Option ℕ} {t xI xS : ℕ}
    (h4 : RedFSAuth4ArmCert (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB
      Dh encPt encT decT lam stage la j qep' tL t xI xS) :
    RedFSAuthLiveCert (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB
      Dh encPt encT decT lam stage la j qep' tL t xI xS := by
  refine ⟨?_⟩
  obtain ⟨Reach, rInitPred, bInit, hBLe, hInitR, hValAux, hMono, hInit, h4Arms⟩ := h4.spec
  refine ⟨Reach, rInitPred, bInit, hBLe, hInitR, hValAux, (fun h => by cases h), hInit, fun k hk tq hQin _ => ?_⟩
  rcases tq with (((⟨p, m, rOpt⟩ | ⟨p, m0, m1, rOpt⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · exact h4Arms k hk _ hQin fun _ _ _ _ h => by cases h
  · exact (redFSAuth_handle_ch_substOK stage la (decide (j = 0)) (decide (Party.senderOf t == .A))
      ((q + 1) * (t - healEpoch tL) + j) qep' (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
      maxForwardJumps tL (Reach (k + 1)) (Reach k) (hMono rfl k hk) p m0 m1 rOpt).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le xS)
  · exact h4Arms k hk _ hQin fun _ _ _ _ h => by cases h
  · exact h4Arms k hk _ hQin fun _ _ _ _ h => by cases h
  · exact h4Arms k hk _ hQin fun _ _ _ _ h => by cases h

theorem RedFSAuthLiveCert.toCoreCert {hWin : RAMWordWindow w} {hLawfulPt : LawfulBitCodec Pt}
    {idA idB : IdentityKey} {stage la : Bool} {j qep' : ℕ} {tL : Option ℕ} {t xI xS : ℕ}
    (hqep' : qep' ≤ q + 5) (hqFits : Fits w (q + 9))
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (hLive : RedFSAuthLiveCert (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB
      Dh encPt encT decT lam stage la j qep' tL t xI xS) :
    RedFSAuthCoreCert (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB Dh encPt
      encT decT lam stage la j qep' tL t xI xS 0 := by
  refine ⟨?_⟩
  obtain ⟨Reach, rInitPred, bInit, hBLe, hInitR, hValAux, _, hInit, hHandle⟩ := hLive.spec
  exact ⟨Reach, rInitPred, 2 ^ 20, bInit, hBLe,
    fun ρ => exprWork_fig8SplitIn_le hWin.1 hWin.2 _ _ (idsOf idA idB) ρ,
    hInitR, hValAux, hInit, fun k hk tq hQin => hHandle k hk tq hQin trivial,
    fun k _ => redFSAuth_finish_substOK stage la (decide (j = 0)) (decide (Party.senderOf t == .A))
      ((q + 1) * (t - healEpoch tL) + j) q qep' (min (2 * q) (q + 2))
      ((q + 1) * (maxForwardJumps + 1)) maxForwardJumps tL
      (redFSAuthFinishBudget_of_bounds hWin.1 hqFits hqep' htL)⟩

end LiveCertApi

end Computational.Proofs.WordRAM.Session.RedFSAuthBody
