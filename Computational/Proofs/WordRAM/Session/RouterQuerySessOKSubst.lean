/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds, SessOK.liftPureOp, and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK, SubstSrcOK, and fsMultiSampMacro_subst_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import kitSessTriple_substQueryRed and kitSessTriple_compileFsMultiAtomic appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.AutoSessRestRouter  -- proof-setup: allow-public-import shared wire-substitution and real-to-slot transfer engine

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKSubst`

**Not trusted.** Structural `substExpr`/`callE`/`callC` renaming combinators,
`aeadREncExpr` & `sampleIdealComp` explicit-budget certificates, and `noOpsB`/`pureBoundE`/`noMLoopsB`
preservation theorems.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV128 BV256 Comp Env Expr Iface Ops PlainT Sig Ty UniformSamplerTag Var
  atomicFig8Ops atomicFsOps atomicSessionOps atomicSig coinOnlyBaseIface derivedMsgKeysT
  fsaeadHeaderIface liftRen slotAdT slotOtccaTargetIface U64 wireSaltCtT wireSignalHdrT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst

open Computational.Proofs.ReductionDsl.FsAtomicBundles (multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKEncExpr aeadREncExpr exprWkTop1
  lHeaderExpr opPtEncPk opPure opSym pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp evalEnvMap
  exprWk1 liftEnv1 liftEnv2 liftEnvFold liftEnvFst liftFsCoinComp liftFsExpr liftFsSlotComp
  renId1 substExpr substQueryComp)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree
  SessOK.liftRe_bind SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (aExprL aWorkL liftReE_sound)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_iter_any
  SessOK.liftRe_sample_bv128 SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget RouterHooks
  aeadKEncExpr_sessOK cap_fits_small lHeaderExpr_sessOK maxWNat ofCaps sampleU64Comp_sessOK
  sat_bv128 sat_bv256 sat_u64 signalEncodeSerOnlyExpr_sessOK slotAdShp wireSaltCtShp
  wireSignalHdrShp SessOK.liftReE_letE SessOK.liftReE_renameM SessOK.liftReE_wkTop1)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds liftFsExpr_renameM)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (SessOK.liftRe_ret_pure
  SessOK.opaqueB_le SessOK.shieldB ShieldLe noOpsB optMax2 pureBoundE)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly)

/-! ## 1. Structural `substExpr` / `renameM` / `compilePureExpr` Combinators -/

/-- Universal syntactic `substExpr` collapse on renamed expressions. -/
theorem substExpr_renameM_eq {S : Sig} {O : Ops S} :
    ∀ {Γ Γ' Δ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (g : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), envMap (f v) = .var (g v)) →
      ∀ (e : Expr O Γ t), substExpr envMap (e.renameM f) = e.renameM g :=
  fun f g envMap hfg e =>
    (AutoSessRestRouter.substExpr_renameM_eq f envMap e).trans
      ((AutoSessRestRouter.substExpr_congr e hfg).trans
        (AutoSessRestRouter.substExpr_var_renameM g e))

private theorem liftRen_comp {S : Sig} {x0 : Ty S} {Γ₁ Γ₂ Γ₃ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
    (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u), liftRen g (liftRen f v) = liftRen fg v
  | _, .zero => rfl
  | _, .succ w => congrArg Var.succ (h w)

private theorem renameM_comp_eq {S : Sig} {O : Ops S} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
      (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u),
      (∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) →
      ∀ (e : Expr O Γ₁ t), (e.renameM f).renameM g = e.renameM fg :=
  fun f g fg h e =>
    (AutoSessRestRouter.expr_renameM_renameM f g e).trans
      ((AutoSessRestRouter.substExpr_var_renameM _ e).symm.trans
        ((AutoSessRestRouter.substExpr_congr e fun _ v => congrArg Expr.var (h v)).trans
          (AutoSessRestRouter.substExpr_var_renameM fg e)))

private theorem mapPureVar_liftRen {S₁ S₂ : Sig} (baseTy : S₁.Base → Ty S₂)
    {x0 : Ty S₁} {Γ₁ Γ₂ : List (Ty S₁)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
    (g : ∀ ⦃w⦄, Var (mapPureCtx baseTy Γ₁) w → Var (mapPureCtx baseTy Γ₂) w)
    (hfg : ∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar baseTy (f v) = g (mapPureVar baseTy v)) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u),
      mapPureVar baseTy (liftRen f v) = liftRen g (mapPureVar baseTy v)
  | _, .zero => rfl
  | _, .succ w => congrArg Var.succ (hfg w)

private theorem wkTop1_comp_liftRen {S : Sig} {a : Ty S} {Γ₁ Γ₂ : List (Ty S)}
    (f1 : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ₁) u) (f2 : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ₂) u)
    (hf1 : ∀ ⦃u⦄ (v : Var [a] u), f1 v = renId1 v) (hf2 : ∀ ⦃u⦄ (v : Var [a] u), f2 v = renId1 v)
    (g : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) : ∀ ⦃u⦄ (v : Var [a] u), liftRen g (f1 v) = f2 v
  | _, .zero => by rw [hf1 Var.zero, hf2 Var.zero]; rfl

/-- `compilePureExpr` commutes with variable renaming when `g` tracks `mapPureVar M.baseTy ∘ f`. -/
theorem compilePureExpr_renameM_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ₁ Γ₂ : List (Ty S₁)} {t : Ty S₁}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ ⦃w⦄, Var (mapPureCtx M.baseTy Γ₁) w → Var (mapPureCtx M.baseTy Γ₂) w),
      (∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar M.baseTy (f v) = g (mapPureVar M.baseTy v)) →
      ∀ (e : Expr O₁ Γ₁ t), compilePureExpr M (e.renameM f) = (compilePureExpr M e).renameM g := by
  intro Γ₁ Γ₂ t f g hfg e
  induction e generalizing Γ₂ with
  | op o a ih =>
    dsimp only [Expr.renameM, compilePureExpr, Expr.wkTop1]
    exact congrArg₂ Expr.letE (ih f g hfg)
      (renameM_comp_eq _ (liftRen g) _
        (wkTop1_comp_liftRen _ _ (fun _ v => by cases v with | zero => rfl | succ w => cases w)
          (fun _ v => by cases v with | zero => rfl | succ w => cases w) g) (M.opMacro o)).symm
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    simp only [Expr.renameM, compilePureExpr, iha f g hfg,
      ihb (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | caseOpt _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, compilePureExpr, ihc f g hfg, iha f g hfg,
      ihb (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | caseSum _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, compilePureExpr, ihc f g hfg,
      iha (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg),
      ihb (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | foldrB _ _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, compilePureExpr, ihc f g hfg, iha f g hfg,
      ihb (liftRen (liftRen f)) (liftRen (liftRen g))
        (mapPureVar_liftRen M.baseTy _ _ (mapPureVar_liftRen M.baseTy f g hfg))]
  | var _ => simp only [Expr.renameM, compilePureExpr, hfg]
  | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp only [Expr.renameM, compilePureExpr, ih f g hfg]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [Expr.renameM, compilePureExpr, iha f g hfg, ihb f g hfg]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, compilePureExpr, ihc f g hfg, iha f g hfg, ihb f g hfg]

/-- `multiMacroBundle` and `prgZeroMacroBundle` produce identical `compilePureExpr` ASTs. -/
theorem compilePureExpr_multi_eq_prgZero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ {Γ : List (Ty (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))}
      {t : Ty (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)}
      (e : Expr _ Γ t),
      compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) e =
        compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e := by
  intro Γ t e
  induction e with
  | op _ _ ih => exact congrArg₂ Expr.letE ih rfl
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp only [compilePureExpr, ih]; rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    simp only [compilePureExpr, iha, ihb]; rfl
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [compilePureExpr, ihc, iha, ihb]; rfl

section HybSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "RH(" capK ", " opW ")" =>
  RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) capK (maxWNat w) opW

/-- Compositional `SessOK` rule for `callE arg body = .letE arg body`. -/
theorem SessOK.liftCallE {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {dom cod : Ty S₁}
    (arg : Expr O₁ Γ dom) (body : Expr O₁ (dom :: Γ) cod) (body0 : Expr O₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    {P : Env (mapPureCtx M.baseTy Γ) → Prop} {Pm : Env [mapTy M.baseTy dom] → Prop}
    {Qm : Env [mapTy M.baseTy dom] → (mapTy M.baseTy cod).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy cod).denote → Prop} {Ba Bm B : ℕ}
    (hm : SessOK w enc A Wd Pm
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M body0))) Qm Bm)
    (ha : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M arg)))
      (fun _ x => Pm (.cons x .nil)) Ba)
    (hpost : ∀ ρ x y, P ρ → Pm (.cons x .nil) → Qm (.cons x .nil) y → Q ρ y) (hB : Ba + Bm ≤ B) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M (.letE arg body))))
      Q B := by
  have heq : liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M (.letE arg body)) =
      .letE (liftFsExpr (compilePureExpr M arg))
        ((liftFsExpr (compilePureExpr M body0)).renameM renId1) := by
    subst hbody
    change Expr.letE _ (liftFsExpr (compilePureExpr M (body0.renameM renId1))) = _
    rw [compilePureExpr_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0, liftFsExpr_renameM]
  rw [heq]
  exact (SessOK.liftReE_letE _ _ ha (SessOK.liftReE_renameM _ hm fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hp.2, ⟨hρ'.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ w => cases w),
      fun y hy => hpost ρ x y hp.1 hp.2 hy⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) hB

/-! ### Explicit-Budget `aeadREncExpr` and `sampleIdealComp` (`real` & `slot`) -/

/-- Explicit closed upper bound for `aeadREncExpr` (`deriveMsgKeys` + `aeadKEncExpr`). -/
@[expose] def aeadREncBudget (capK : ℕ) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  let argT := Ty.prod BV256 (.prod slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))
  let mksT := Ty.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] mksT :=
    opSym ℓ Pt C encT .deriveMsgKeys (.pair (Expr.fst (.var .zero))
      (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
        (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))
  let H := RH(capK, opW)
  aWorkL w H (.cons ((capK + 2, capK), (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
    (liftFsExpr mksE) +
  aWorkL w H (.cons (ofCaps capK 0 0 derivedMsgKeysT,
    (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
    (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf))

theorem aeadREncExpr_sessOK_le {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {capK u qR j : ℕ} (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hH : (RH(capK, opW)).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    ∃ Bre : ℕ, Bre ≤ aeadREncBudget (idOf := idOf) (w := w) capK opW ∧
      SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2)
        (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (aeadREncExpr ℓ Pt C encT idOf)))
        (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bre := by
  have hKlo := hB.2.1
  let argT := Ty.prod BV256 (.prod slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))
  let mksT := Ty.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] mksT :=
    opSym ℓ Pt C encT .deriveMsgKeys (.pair (Expr.fst (.var .zero))
      (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
        (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))
  let P0 : Env [argT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
    Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2
  have hu32Obl : LiftReExprSOK.opObl w (RH(capK, opW)) (.inl (.inl (.u32Lit 0#32))) () :=
    ⟨by have hcap := hB.fits_cap; change 768 * 1 < 2 ^ w; change capK < 2 ^ w at hcap; omega,
     hB.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩
  obtain ⟨Bmks, hBmks_le, hMks0⟩ := SessOK.opaqueB_le
    (liftReE_sound (RH(capK, opW)) hH (liftFsExpr mksE)
      (.cons ((capK + 2, capK), (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
      ⟨⟨trivial, ⟨⟨trivial, hu32Obl⟩, trivial⟩⟩, trivial⟩)
  have hMks : SessOK w (aEnc ℓ Pt) A Wd P0
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr mksE))
      (fun _ mks => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.2.1 ∧
        Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) mks.2.2.1) Bmks :=
    hMks0.conseq (fun ρ h => by rcases ρ with _ | ⟨⟨s, ad, m⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩)
      (fun _ mks _ _ => ⟨sat_bv256 (by omega) mks.1, sat_bv256 (by omega) mks.2.1,
        sat_bv128 (by omega) mks.2.2.1⟩) le_rfl
  obtain ⟨Bke, hBke_le, hKE⟩ := SessOK.opaqueB_le (aeadKEncExpr_sessOK (idOf := idOf) hB opW hH)
  let pairE : Expr FOps [mksT, argT] (.prod derivedMsgKeysT (.prod slotAdT PlainT)) :=
    .pair (.pair (.pair (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero)))))
      (.fst (.snd (.var .zero)))) (.snd (.var (.succ .zero)))
  have hPair : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [mksT, argT] => P0 (envTl ρ) ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ).2.2.1)
      (liftReE C K Dh encPt encT decT lam I hw0 pairE)
      (fun _ pr => Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) pr.1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) pr.2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) pr.2.2) 0 :=
    SessOK.liftRe_ret_pure pairE rfl (Nat.two_pow_pos w) fun ρ h _ => by
      rcases ρ with _ | ⟨mks, _ | ⟨⟨s, ad, m⟩, _ | _⟩⟩; exact ⟨⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, h.1.2.1, h.1.2.2⟩
  have hk := SessOK.liftReE_wkTop1 (Γ := [mksT, argT])
    (P := fun x : (Ty.prod (S := atomicSig ℓ Pt) derivedMsgKeysT (.prod slotAdT PlainT)).denote =>
      Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) x.1 ∧
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) x.2.1 ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x.2.2)
    (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) hKE
  have hInner := SessOK.liftReE_letE
    (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    pairE ((liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)).renameM renId1) hPair
    (hk.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  exact ⟨Bmks + Bke, Nat.add_le_add hBmks_le hBke_le,
    (SessOK.liftReE_letE (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
      (liftFsExpr mksE) (.letE pairE ((liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)).renameM renId1))
      hMks hInner).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

@[expose] def sampleIdeal_initE : Expr FOps [slotAdT] (ReductionDsl.B 32) :=
  liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit)

@[expose] def sampleIdeal_appE :
    Expr FOps [BV128, ReductionDsl.B 32, slotAdT] (ReductionDsl.B 32) :=
  liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
    (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))

@[expose] def sampleIdeal_u64E : Expr FOps [BV128, ReductionDsl.B 32, slotAdT] U64 :=
  liftFsExpr (opPure ℓ Pt C encT .bytesToU64Le
    (opPure ℓ Pt C encT (.bytesTakeK 16 8) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))

@[expose] def sampleIdeal_lHdrBody0 : Expr FOps [slotAdT] wireSignalHdrT :=
  let v : Expr (atomicFsOps ℓ Pt C encT) [slotAdT] slotAdT := .var .zero
  let srk := Expr.caseOpt (Expr.snd (Expr.fst (Expr.snd v)))
    (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey) (opPtEncPk ℓ Pt C encT (.var .zero))
  liftFsExpr (.pair
    (.pair (opPure ℓ Pt C encT (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit)
      (.pair srk (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (Expr.fst v) (.nat 1)))
        (Expr.fst (Expr.snd (Expr.snd v))))))
    (.pair (Expr.fst (Expr.snd (Expr.snd (Expr.snd v))))
      (Expr.snd (Expr.snd (Expr.snd (Expr.snd (Expr.snd v)))))))

/-- Explicit closed upper bound for `sampleIdealComp` (no `let` bindings for `O(1)` head matching). -/
@[expose] def sampleIdealBudget (capK Bs128 : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  aWorkL (Γ := [slotAdT]) w (RH(capK, opW)) (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
    (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) +
  nBlocks ℓ * (Bs128 +
    aWorkL (Γ := [BV128, ReductionDsl.B 32, slotAdT]) w (RH(capK, opW))
      (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) +
  ((Bs128 +
    aWorkL (Γ := [BV128, ReductionDsl.B 32, slotAdT]) w (RH(capK, opW))
      (.cons (capK + 2, capK) (.cons (capK + 2, capK)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_u64E (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) +
   (max
      (aWorkL (Γ := [slotAdT]) w (RH(capK, opW))
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (aWorkL (Γ := [slotAdT]) w (RH(capK, opW))
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
        (sampleIdeal_lHdrBody0 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam))) +
    aWorkL (Γ := [.prod wireSignalHdrT (ReductionDsl.B 32)]) w (RH(capK, opW))
      (.cons (wireSignalHdrShp capK, (capK + 2, capK)) .nil)
      (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT))))

section SampleIdealAndHybSubroutines

variable {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "SOF" => SessOK w (aEnc ℓ Pt) Af Wdf
local notation "LRc" c:max => liftReC C K Dh encPt encT decT lam I0 hw0 c
local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I0 hw0 e

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sampleIdeal_satBs {capK : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (k : ℕ) (bs : Bytes) (hk : k ≤ nBlocks ℓ) (hlen : bs.length = 16 * k) :
    Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) bs := by
  have : 16 * (nBlocks ℓ) ≤ ℓ + 16 := by show 16 * (ℓ / 16 + 1) ≤ ℓ + 16; omega
  exact ⟨by change (bs.length + 31) / 32 ≤ capK + 2; omega,
    by change (aEnc ℓ Pt (.bytes 32) bs).length ≤ capK; rw [aEnc_bytes_length]; omega⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sampleIdeal_satBs_tight (k : ℕ) (bs : Bytes) (hk : k ≤ nBlocks ℓ)
    (hlen : bs.length = 16 * k) :
    Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (ℓ / 32 + 2, 9 * ℓ + 256) bs := by
  have : 16 * (nBlocks ℓ) ≤ ℓ + 16 := by show 16 * (ℓ / 16 + 1) ≤ ℓ + 16; omega
  exact ⟨by change (bs.length + 31) / 32 ≤ ℓ / 32 + 2; omega,
    by change (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * ℓ + 256; rw [aEnc_bytes_length]; omega⟩

private theorem liftReE_qFree_dest {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ} (e : Expr FOps Γ t)
    (hqf : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e)
    (h : SOF P (LRe e) Q B) (ρ : Env Γ) (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork
        (fun o x => Wdf.f (.inl (.inl o)) x) e ρ ≤ B := by
  unfold liftReE at h
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 e hqf] at h
  exact ⟨(Fig8LiftReSOK.exprFitsW_liftReX C K Dh encPt encT decT lam (aEnc ℓ Pt) e ρ).1
      (SessOK.ret_dest h ρ hp hρ).1,
    by rw [← Fig8LiftReSOK.exprWork_liftReX]; exact (SessOK.ret_dest h ρ hp hρ).2.1⟩

private theorem sampleIdeal_initDest {capK uMax qR j : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hH : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Binit : ℕ,
      ShieldLe Binit (aWorkL (Γ := [slotAdT]) w (RH(capK, opW))
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
        (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) ∧
      SOF (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil) ρ)
        (LRe (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (fun _ _ => True) Binit := by
  have hKlo := hB.2.1
  have hInitObl : LiftReExprSOK.opObl w (RH(capK, opW)) (.inl (.inl (.bytesLit 32 []))) () :=
    ⟨cap_fits_small hB (by change 9 * ([] : Bytes).length + 1 ≤ _; simp only [List.length_nil]; omega),
     hB.fits_opIo (by
       change (1 + (((32 : ℕ+).val * (0 + ((32 : ℕ+).val + ([] : Bytes).length)) + 31) / 32 + 1)) + 1 ≤ _
       simp only [PNat.val_ofNat, List.length_nil, Nat.zero_add, Nat.add_zero]; omega)⟩
  obtain ⟨Binit, hB_le, h0⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH(capK, opW)) hH
      (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil) ⟨trivial, hInitObl⟩)
  exact ⟨Binit, ⟨hB_le⟩, h0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem sampleIdeal_app_aOk {capK uMax qR j : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) :
    (aExprL w (RH(capK, opW)) (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))).2 := by
  have hKlo := hB.2.1
  refine ⟨⟨trivial, ⟨trivial, ?_⟩⟩, ?_⟩
  · exact ⟨cap_fits_small hB (by change 9 * 16 + 1 ≤ _; omega),
      hB.fits_opIo (by change (1 + ((16 * ((capK + 2) + 16) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩
  · exact ⟨cap_fits_small hB (by change (9 * ℓ + 256) + 144 ≤ _; omega),
      hB.fits_opIo (by
        change (((32 * max (ℓ / 32 + 2) 1 + 31) / 32 + 1) + ((16 * max (ℓ / 32 + 2) 1 + 31) / 32 + 1) + 1 +
          ((32 * (max (ℓ / 32 + 2) 1 + 2) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩

private theorem sampleIdeal_appDest {capK uMax qR j : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hH : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Bapp : ℕ,
      ShieldLe Bapp (aWorkL (Γ := [BV128, ReductionDsl.B 32, slotAdT]) w (RH(capK, opW))
        (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
          (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
        (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) ∧
      SOF (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
          (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil))) ρ)
        (LRe (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (fun _ _ => True) Bapp := by
  obtain ⟨Bapp, hB_le, h0⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH(capK, opW)) hH
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil))) (sampleIdeal_app_aOk hB opW))
  exact ⟨Bapp, ⟨hB_le⟩, h0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl⟩

private theorem sampleIdeal_blocks_real_sessOK {capK uMax qR j Bbool Bs128 Bs256 Binit Bapp : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j) (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hInitDest : SOF (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil) ρ)
      (LRe (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      (fun _ _ => True) Binit)
    (hAppDest : SOF (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil))) ρ)
      (LRe (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      (fun _ _ => True) Bapp) :
    SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (LRc (.iter (nBlocks ℓ) (liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit))
        (.bind (Comp.sample (I := withAtomicSmp I0) (UniformSamplerTag.base .bv128) .unit)
          (.ret (liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
            (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))))))))
      (fun _ bs => bs.length = 16 * nBlocks ℓ) (Binit + nBlocks ℓ * (Bs128 + Bapp)) := by
  have hKlo := hB.2.1
  have hnbFit : Fits w (nBlocks ℓ) := cap_fits_small hB (by show ℓ / 16 + 1 ≤ 768 * (capK + ℓ); omega)
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let initE : Expr FOps [slotAdT] (ReductionDsl.B 32) := liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit)
  have hInitQ : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam initE := by
    unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl
  have hInit : SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT adShp (envHd ρ))
      (LRe initE) (fun _ bs => bs.length = 16 * 0) Binit :=
    SessOK.liftRe_ret (B := Binit) initE hInitQ
      (fun ρ hp hρ => by rcases ρ with _ | ⟨ad, _ | _⟩; exact (liftReE_qFree_dest initE hInitQ hInitDest (.cons ad .nil) ⟨hp, trivial⟩ hρ).1)
      (fun _ _ _ => rfl)
      (fun ρ hp hρ => by rcases ρ with _ | ⟨ad, _ | _⟩; exact (liftReE_qFree_dest initE hInitQ hInitDest (.cons ad .nil) ⟨hp, trivial⟩ hρ).2)
  let appE : Expr FOps [BV128, ReductionDsl.B 32, slotAdT] (ReductionDsl.B 32) :=
    liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
      (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))
  have hAppQ : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam appE := by
    unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl
  have hStep : ∀ k < nBlocks ℓ,
      SOF (fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
          Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl ρ)) ∧ (envHd ρ).length = 16 * k)
        (LRc (.bind (Comp.sample (I := withAtomicSmp I0) (UniformSamplerTag.base .bv128) .unit) (.ret appE)))
        (fun _ bs => bs.length = 16 * (k + 1)) (Bs128 + Bapp) := fun k hk => by
    have hAppRet : SOF (fun ρ : Env [BV128, ReductionDsl.B 32, slotAdT] =>
        (Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl (envTl ρ))) ∧ (envHd (envTl ρ)).length = 16 * k) ∧
        Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ))
        (LRe appE) (fun _ bs => bs.length = 16 * (k + 1)) Bapp :=
      SessOK.liftRe_ret (B := Bapp) appE hAppQ
        (fun ρ hp hρ => by
          rcases ρ with _ | ⟨bv, _ | ⟨acc, _ | ⟨ad, _ | _⟩⟩⟩
          exact (liftReE_qFree_dest appE hAppQ hAppDest (.cons bv (.cons acc (.cons ad .nil)))
            ⟨hp.2, sampleIdeal_satBs_tight k acc (Nat.le_of_lt hk) hp.1.2, hp.1.1, trivial⟩ hρ).1)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨bv, _ | ⟨acc, _ | ⟨ad, _ | _⟩⟩⟩
          change (acc ++ (CryptoGames.CBC.blockToBytesLE bv)).length = 16 * (k + 1)
          rw [List.length_append]
          have h1 : acc.length = 16 * k := hp.1.2
          have h2 : (CryptoGames.CBC.blockToBytesLE bv).length = 16 := by simp [CryptoGames.CBC.blockToBytesLE]
          omega)
        (fun ρ hp hρ => by
          rcases ρ with _ | ⟨bv, _ | ⟨acc, _ | ⟨ad, _ | _⟩⟩⟩
          exact (liftReE_qFree_dest appE hAppQ hAppDest (.cons bv (.cons acc (.cons ad .nil)))
            ⟨hp.2, sampleIdeal_satBs_tight k acc (Nat.le_of_lt hk) hp.1.2, hp.1.1, trivial⟩ hρ).2)
    exact (SessOK.liftRe_bind (Bc := 0 + Bs128) (Bk := Bapp)
      (SessOK.liftRe_sample_bv128 (Be := 0) (Bs := Bs128) .unit rfl
        (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hS.w128⟩)
        (fun _ _ _ y hy => ⟨hS.fit128 y hy, sat_bv128 (by omega) y⟩)) hAppRet).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact SessOK.liftRe_iter_any (n := nBlocks ℓ) initE (fun _ k bs => bs.length = 16 * k) hnbFit hInit hStep

private theorem sampleIdeal_fin_real_sessOK {capK uMax qR j Bu64 Bhdr Bsig : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hU64 : SOF (fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
        EnvSat (aEnc ℓ Pt) (.cons (capK + 2, capK) (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)) ρ)
      (LRc (liftFsCoinComp (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ _ => True) Bu64)
    (hHdr0 : SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (LRe (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (fun _ h => Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) h) Bhdr)
    (hSig0 : SOF (fun ρ : Env [.prod wireSignalHdrT (ReductionDsl.B 32)] =>
        Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd ρ).2)
      (LRe (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)))
      (fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser) Bsig) :
    SOF (fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd (envTl ρ)) ∧
        (envHd ρ).length = 16 * nBlocks ℓ)
      (LRc (.bind (liftFsCoinComp (sampleU64Comp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
        (.ret (.pair (.pair (.letE (.pair
              (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero))))) (.var (.succ .zero)))
            (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))))
          (.var .zero)) (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero)))))))))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) (Bu64 + (Bhdr + Bsig)) := by
  have hKlo := hB.2.1; let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let hdrE : Expr FOps [U64, ReductionDsl.B 32, slotAdT] wireSignalHdrT :=
    liftFsExpr (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero))))
  let Pf : Env [U64, ReductionDsl.B 32, slotAdT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd (envTl ρ)) ∧
    Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl (envTl ρ)))
  have hHdr := SessOK.liftReE_renameM (Γ := [slotAdT]) (Δ := [U64, ReductionDsl.B 32, slotAdT])
    (P' := Pf) (Q' := fun _ h => Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) h)
    (fun _ v => match v with | .zero => .succ (.succ .zero)) hHdr0 fun ρ hp hρ => by
      rcases ρ with _ | ⟨tag, _ | ⟨bs, _ | ⟨ad, _ | _⟩⟩⟩
      exact ⟨.cons ad .nil, hp.2, ⟨hρ.2.2.1, trivial⟩, fun ⦃_⦄ v => match v with | .zero => rfl, fun _ h => h⟩
  have hBs : SOF Pf (LRe (.var (.succ .zero)))
      (fun _ bs => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) bs) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ h _ => by
      rcases ρ with _ | ⟨_, _ | ⟨bs, _ | ⟨_, _ | _⟩⟩⟩; exact h.1
  have hSig : SOF (fun ρ : Env (Ty.prod wireSignalHdrT (ReductionDsl.B 32) :: [U64, ReductionDsl.B 32, slotAdT]) =>
        Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd ρ).2)
      (LRe (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))))
      (fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser) Bsig := by
    rw [exprWkTop1, liftFsExpr_renameM]
    exact SessOK.liftReE_renameM _ hSig0 fun ρ' hp hρ' => by
      rcases ρ' with _ | ⟨x, _⟩
      exact ⟨.cons x .nil, hp, ⟨hρ'.1, trivial⟩, fun ⦃_⦄ v => match v with | .zero => rfl, fun _ h => h⟩
  have hSer := SessOK.liftReE_letE (Q := fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser)
    (.pair hdrE (.var (.succ .zero))) (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT)))
    (SessOK.liftReE_pair hdrE (.var (.succ .zero)) hHdr hBs) (hSig.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  have hTag : SOF Pf (LRe (.var .zero : Expr FOps [U64, ReductionDsl.B 32, slotAdT] U64))
      (fun _ tag => Sat (aEnc ℓ Pt) U64 (capK + 2, capK) tag) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨tag, _⟩; exact sat_u64 (by omega) tag
  have hSalt : SOF Pf (LRe (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero))))))
      (fun _ s => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) s) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ h _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨ad, _ | _⟩⟩⟩; exact h.2.2.2.2.2.1
  have hFin := (SessOK.liftReE_pair _ _ (SessOK.liftReE_pair _ (.var .zero) hSer hTag) hSalt).conseq
    (Q' := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) (B' := Bhdr + Bsig)
    (fun _ h => h) (fun _ ct _ h => by rcases ct with ⟨⟨ser, tag⟩, s⟩; exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩) (by omega)
  exact SessOK.liftRe_bind (Qb := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    (hU64.conseq (P' := fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl ρ)) ∧ (envHd ρ).length = 16 * nBlocks ℓ)
      (Q' := fun _ _ => True)
      (fun ρ h => by rcases ρ with _ | ⟨bs, _ | ⟨ad, _ | _⟩⟩; exact ⟨sampleIdeal_satBs hKlo (nBlocks ℓ) bs le_rfl h.2, ⟨h.1, trivial⟩⟩)
      (fun _ _ _ _ => trivial) le_rfl)
    (hFin.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨bs, _ | ⟨ad, _ | _⟩⟩⟩; exact ⟨sampleIdeal_satBs hKlo (nBlocks ℓ) bs le_rfl h.1.2, h.1.1⟩)
      (fun _ _ _ h => h) le_rfl)

theorem sampleIdealComp_sessOK_le {capK uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hH : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bideal : ℕ, Bideal ≤ sampleIdealBudget (w := w) capK Bs128 opW ∧
      SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
        (LRc (liftFsCoinComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
        (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bideal := by
  obtain ⟨Binit, hBinit_le, hInitDest⟩ := sampleIdeal_initDest hB opW hH
  obtain ⟨Bapp, hBapp_le, hAppDest⟩ := sampleIdeal_appDest hB opW hH
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let u64ECtx : Expr FOps [BV128, ReductionDsl.B 32, slotAdT] U64 :=
    liftFsExpr (opPure ℓ Pt C encT .bytesToU64Le
      (opPure ℓ Pt C encT (.bytesTakeK 16 8) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))
  obtain ⟨Bu64, hBu64_le, hU64⟩ := SessOK.shieldB
    (sampleU64Comp_sessOK (Γ := [ReductionDsl.B 32, slotAdT]) hB opW hH hS.w128 hS.fit128
      (.cons (capK + 2, capK) (.cons adShp .nil))
      (aWorkL w (RH(capK, opW)) (.cons (capK + 2, capK) (.cons (capK + 2, capK) (.cons adShp .nil))) u64ECtx) le_rfl)
  obtain ⟨Bhdr, hBhdr_le, hHdr0⟩ := SessOK.shieldB (lHeaderExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) hB opW hH)
  obtain ⟨Bsig, hBsig_le, hSig0⟩ := SessOK.shieldB (signalEncodeSerOnlyExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) hB opW hH)
  have hBud : Binit + nBlocks ℓ * (Bs128 + Bapp) + (Bu64 + (Bhdr + Bsig)) ≤
      sampleIdealBudget (w := w) capK Bs128 opW :=
    Nat.add_le_add
      (Nat.add_le_add hBinit_le.out (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hBapp_le.out)))
      (Nat.add_le_add hBu64_le.out (Nat.add_le_add (hBhdr_le.out.trans (Nat.le_max_left _ _)) hBsig_le.out))
  refine ⟨Binit + nBlocks ℓ * (Bs128 + Bapp) + (Bu64 + (Bhdr + Bsig)), hBud, ?_⟩
  exact SessOK.liftRe_bind (Qb := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    (sampleIdeal_blocks_real_sessOK hB hS hInitDest hAppDest)
    (sampleIdeal_fin_real_sessOK hB hU64 hHdr0 hSig0)

end SampleIdealAndHybSubroutines

end HybSubroutines

/-! ## 2. `callC` Renaming Combinators & `noOpsB`/`pureBoundE`/`noMLoopsB` Preservation -/

section CallCCombinators

/-- Syntactic check excluding `findM`/`anyM`/`mapM`/`consumeFirstM`. -/
@[expose] def noMLoopsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noMLoopsB c && noMLoopsB k
  | _, _, .iter _ _ body | _, _, .foldM _ _ _ body => noMLoopsB body
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ => false

theorem comp_renameM_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
      (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u), (∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) →
      ∀ (c : Comp O I Γ₁ t), (c.renameM f).renameM g = c.renameM fg := by
  intro Γ₁ Γ₂ Γ₃ t f g fg h c
  induction c generalizing Γ₂ Γ₃ with
  | ret e | sample _ e | query _ e => simp only [Comp.renameM, renameM_comp_eq f g fg h e]
  | bind _ _ ihc ihk =>
    simp only [Comp.renameM, ihc f g fg h, ihk (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h)]
  | ite b _ _ ihc ihd =>
    simp only [Comp.renameM, renameM_comp_eq f g fg h b, ihc f g fg h, ihd f g fg h]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, renameM_comp_eq f g fg h e, ihn f g fg h,
      ihs (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h)]
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, renameM_comp_eq f g fg h e,
      ihl (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h),
      ihr (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h)]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [Comp.renameM, renameM_comp_eq f g fg h e,
      ih (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h)]
  | consumeFirstM _ l _ mk ihp =>
    simp only [Comp.renameM, renameM_comp_eq f g fg h l,
      ihp (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h),
      renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) mk]
  | foldM _ l z _ ihp =>
    simp only [Comp.renameM, renameM_comp_eq f g fg h l, renameM_comp_eq f g fg h z,
      ihp (liftRen (liftRen f)) (liftRen (liftRen g)) (liftRen (liftRen fg))
        (liftRen_comp _ _ _ (liftRen_comp f g fg h))]

theorem compilePureComp_renameM_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ₁ Γ₂ : List (Ty S₁)} {t : Ty S₁}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ ⦃w⦄, Var (mapPureCtx M.baseTy Γ₁) w → Var (mapPureCtx M.baseTy Γ₂) w),
      (∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar M.baseTy (f v) = g (mapPureVar M.baseTy v)) →
      ∀ (c : Comp O₁ I₁ Γ₁ t), compilePureComp M (c.renameM f) = (compilePureComp M c).renameM g := by
  intro Γ₁ Γ₂ t f g hfg c
  induction c generalizing Γ₂ with
  | ret e => exact congrArg Comp.ret (compilePureExpr_renameM_eq M f g hfg e)
  | bind _ _ ihc ihk =>
    simp only [Comp.renameM, compilePureComp, ihc f g hfg,
      ihk (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | ite b _ _ ihc ihd =>
    simp only [Comp.renameM, compilePureComp, compilePureExpr_renameM_eq M f g hfg b, ihc f g hfg, ihd f g hfg]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, compilePureComp, compilePureExpr_renameM_eq M f g hfg e, ihn f g hfg,
      ihs (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, compilePureComp, compilePureExpr_renameM_eq M f g hfg e,
      ihl (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg),
      ihr (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | sample s e =>
    dsimp only [Comp.renameM, compilePureComp, compWkTop1]
    exact congrArg₂ Comp.bind (congrArg Comp.ret (compilePureExpr_renameM_eq M f g hfg e))
      (comp_renameM_comp_eq _ (liftRen g) _
        (wkTop1_comp_liftRen _ _ (fun _ v => by cases v with | zero => rfl | succ w => cases w)
          (fun _ v => by cases v with | zero => rfl | succ w => cases w) g) (M.sampMacro s)).symm
  | query q e =>
    dsimp only [Comp.renameM, compilePureComp, compWkTop1]
    exact congrArg₂ Comp.bind (congrArg Comp.ret (compilePureExpr_renameM_eq M f g hfg e))
      (comp_renameM_comp_eq _ (liftRen g) _
        (wkTop1_comp_liftRen _ _ (fun _ v => by cases v with | zero => rfl | succ w => cases w)
          (fun _ v => by cases v with | zero => rfl | succ w => cases w) g) (M.queryMacro q)).symm
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [Comp.renameM, compilePureComp, compilePureExpr_renameM_eq M f g hfg e,
      ih (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg)]
  | consumeFirstM _ l _ mk ihp =>
    simp only [Comp.renameM, compilePureComp, compilePureExpr_renameM_eq M f g hfg l,
      ihp (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg),
      compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) mk]
  | foldM _ l z _ ihp =>
    simp only [Comp.renameM, compilePureComp, compilePureExpr_renameM_eq M f g hfg l,
      compilePureExpr_renameM_eq M f g hfg z,
      ihp (liftRen (liftRen f)) (liftRen (liftRen g))
        (mapPureVar_liftRen M.baseTy _ _ (mapPureVar_liftRen M.baseTy f g hfg))]

theorem liftFsCoinComp_renameM_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ₁ t),
      liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) (c.renameM f) =
        (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c).renameM f := by
  intro Γ₁ Γ₂ t f c
  induction c generalizing Γ₂ with
  | sample s e => rcases s with _ | N | (_ | _ | _) <;> exact congrArg (Comp.sample _) (liftFsExpr_renameM f e)
  | query g _ => nomatch g
  | _ => simp_all [Comp.renameM, liftFsCoinComp, liftFsExpr_renameM]

theorem liftFsSlotComp_renameM_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ₁ t),
      liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (c.renameM f) =
        (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c).renameM f := by
  intro Γ₁ Γ₂ t f c
  induction c generalizing Γ₂ <;> simp_all [Comp.renameM, liftFsSlotComp, liftFsExpr_renameM]

private theorem liftEnv1_precomp_eq {S : Sig} {O : Ops S} {x0 : Ty S} {Γ₁ Γ₂ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
    (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u), liftEnv1 envMap (liftRen f v) = liftEnv1 envMap' v
  | _, .zero => rfl
  | _, .succ w => congrArg exprWk1 (h w)

private theorem liftEnvFst_precomp_eq {S : Sig} {O : Ops S} {x0 rStTy : Ty S} {Γ₁ Γ₂ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
    (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u), liftEnvFst (rStTy := rStTy) envMap (liftRen f v) = liftEnvFst envMap' v
  | _, .zero => rfl
  | _, .succ w => congrArg exprWk1 (h w)

private theorem liftEnvFold_precomp_eq {S : Sig} {O : Ops S} {x0 x1 rStTy : Ty S} {Γ₁ Γ₂ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
    (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) :
    ∀ ⦃u⦄ (v : Var (x0 :: x1 :: Γ₁) u),
      liftEnvFold (rStTy := rStTy) envMap (liftRen (liftRen f) v) = liftEnvFold envMap' v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => congrArg (fun x => exprWk1 (exprWk1 x)) (h w)

theorem substExpr_comp_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ₁ Γ₂ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u) (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) →
      ∀ (e : Expr O Γ₁ t), substExpr envMap (e.renameM f) = substExpr envMap' e :=
  fun f em _ h e =>
    (AutoSessRestRouter.substExpr_renameM_eq f em e).trans (AutoSessRestRouter.substExpr_congr e h)

theorem substQueryComp_renameM_eq {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)) :
    ∀ {Γ₁ Γ₂ Δ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
      (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u) (rExpr : Expr O Δ rStTy),
      (∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) →
      ∀ (c : Comp O I₁ Γ₁ t), noMLoopsB c = true →
        substQueryComp mapSamp qImpl envMap rExpr (c.renameM f) =
          substQueryComp mapSamp qImpl envMap' rExpr c := by
  intro Γ₁ Γ₂ Δ t f em em' rE h c hm
  induction c generalizing Γ₂ Δ with
  | ret e | sample _ e | query _ e => simp only [Comp.renameM, substQueryComp, substExpr_comp_renameM f em em' h e]
  | bind _ _ ihc ihk =>
    rw [noMLoopsB, Bool.and_eq_true] at hm
    simp only [Comp.renameM, substQueryComp, ihc f em em' rE h hm.1,
      ihk (liftRen f) (liftEnvFst em) (liftEnvFst em') (.snd (.var .zero)) (liftEnvFst_precomp_eq f em em' h) hm.2]
  | ite b _ _ ihc ihd =>
    rw [noMLoopsB, Bool.and_eq_true] at hm
    simp only [Comp.renameM, substQueryComp, substExpr_comp_renameM f em em' h b,
      ihc f em em' rE h hm.1, ihd f em em' rE h hm.2]
  | caseOpt e _ _ ihn ihs =>
    rw [noMLoopsB, Bool.and_eq_true] at hm
    simp only [Comp.renameM, substQueryComp, substExpr_comp_renameM f em em' h e, ihn f em em' rE h hm.1,
      ihs (liftRen f) (liftEnv1 em) (liftEnv1 em') (exprWk1 rE) (liftEnv1_precomp_eq f em em' h) hm.2]
  | caseSum e _ _ ihl ihr =>
    rw [noMLoopsB, Bool.and_eq_true] at hm
    simp only [Comp.renameM, substQueryComp, substExpr_comp_renameM f em em' h e,
      ihl (liftRen f) (liftEnv1 em) (liftEnv1 em') (exprWk1 rE) (liftEnv1_precomp_eq f em em' h) hm.1,
      ihr (liftRen f) (liftEnv1 em) (liftEnv1 em') (exprWk1 rE) (liftEnv1_precomp_eq f em em' h) hm.2]
  | iter _ e _ ih =>
    simp only [Comp.renameM, substQueryComp, substExpr_comp_renameM f em em' h e,
      ih (liftRen f) (liftEnvFst em) (liftEnvFst em') (.snd (.var .zero)) (liftEnvFst_precomp_eq f em em' h) hm]
  | foldM _ l z _ ih =>
    simp only [Comp.renameM, substQueryComp, substExpr_comp_renameM f em em' h l,
      substExpr_comp_renameM f em em' h z,
      ih (liftRen (liftRen f)) (liftEnvFold em) (liftEnvFold em') (.snd (.var (.succ .zero)))
        (liftEnvFold_precomp_eq f em em' h) hm]
  | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ => cases hm

/-- Concrete 1-variable `envMap` projecting `.fst (.var .zero)` from `.prod a rStTy :: Δ`. -/
@[expose] def envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)} :
    ∀ ⦃u⦄, Var [a] u → Expr O (.prod a rStTy :: Δ) u
  | _, .zero => .fst (.var .zero)

theorem isWireOnly_envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)} :
    ∀ ⦃u⦄ (v : Var [a] u), isWireOnly (envTopFst (O := O) (a := a) (rStTy := rStTy) (Δ := Δ) v) = true
  | _, .zero => rfl

private theorem noMLoopsB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noMLoopsB (c.renameM f) = noMLoopsB c := by
  intro Γ₁ Γ₂ t f c
  induction c generalizing Γ₂ <;> simp_all [Comp.renameM, noMLoopsB]

theorem noMLoopsB_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (hs : ∀ s, noMLoopsB (M.sampMacro s) = true)
    (hq : ∀ q, noMLoopsB (M.queryMacro q) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      noMLoopsB (compilePureComp M c) = noMLoopsB c := by
  intro Γ t c
  induction c <;> simp_all [compilePureComp, compWkTop1, noMLoopsB, noMLoopsB_renameM]

theorem noMLoopsB_liftFsSlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) = noMLoopsB c := by
  intro Γ t c
  induction c <;> simp_all [liftFsSlotComp, noMLoopsB]

section SubstStructural

theorem noOpsB_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      noOpsB e = true → noOpsB (compilePureExpr M e) = true := by
  intro Γ t e h
  induction e <;> simp_all [compilePureExpr, noOpsB]

theorem noOpsB_liftFsExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      noOpsB (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) = noOpsB e := by
  intro Γ t e
  induction e <;> simp_all [liftFsExpr, noOpsB]

private theorem pureBoundE_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      pureBoundE (e.renameM ren) = pureBoundE e := by
  intro Γ Δ ren t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil | add _ _ | mulK _ _ | cons _ _
  | foldrB _ _ _ _ | op _ _ => rfl
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih ren
  | divK _ _ ih | modK _ _ ih => simp only [Expr.renameM, pureBoundE, ih ren]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [Expr.renameM, pureBoundE, iha ren, ihb ren]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    simp only [Expr.renameM, pureBoundE, iha ren, ihb (liftRen ren)]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, pureBoundE, ihc ren, iha ren, ihb ren]
  | caseOpt _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, pureBoundE, ihc ren, iha ren, ihb (liftRen ren)]
  | caseSum _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, pureBoundE, ihc ren, iha (liftRen ren), ihb (liftRen ren)]

theorem pureBoundE_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) {m : ℕ},
      pureBoundE e = some m → pureBoundE (compilePureExpr M e) = some m := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ h; exact h
  | add _ _ | mulK _ _ | cons _ _ | foldrB _ _ _ _ | op _ _ => intro _ h; cases h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | divK _ a ih | modK _ a ih =>
    intro m h; cases ha : pureBoundE a <;> simp_all [compilePureExpr, pureBoundE, optMax2]
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb
  | appendL _ a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    intro m h; cases ha : pureBoundE a <;> cases hb : pureBoundE b <;>
      simp_all [compilePureExpr, pureBoundE, optMax2]
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    intro m h; cases hc : pureBoundE c <;> cases ha : pureBoundE a <;> cases hb : pureBoundE b <;>
      simp_all [compilePureExpr, pureBoundE, optMax2]

theorem pureBoundE_liftFsExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      pureBoundE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) = pureBoundE e := by
  intro Γ t e
  induction e <;> simp_all [liftFsExpr, pureBoundE]

theorem exprFitsW_substExpr {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) {t : Ty S} (e : Expr O Γ t) (ρ : Env Δ)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), exprFitsW w enc (envMap v) ρ)
    (he : exprFitsW w enc e (evalEnvMap envMap ρ)) : exprFitsW w enc (substExpr envMap e) ρ :=
  RedFSAuthBody.exprFitsW_substExpr w enc envMap e ρ henv he

class PureEnvMap {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) : Prop where
  out : ∀ ⦃u⦄ (v : Var Γ u), pureBoundE (envMap v) = some 0

instance instPureEnvMap_envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)} :
    PureEnvMap (envTopFst (O := O) (a := a) (rStTy := rStTy) (Δ := Δ)) where
  out | _, .zero => rfl

instance instPureEnvMap_liftEnv1 {S : Sig} {O : Ops S} {a : Ty S} {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) [h : PureEnvMap envMap] :
    PureEnvMap (liftEnv1 (a := a) envMap) where
  out | _, .zero => rfl | _, .succ v' => (pureBoundE_renameM _ _).trans (h.out v')

instance instPureEnvMap_liftEnvFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) [h : PureEnvMap envMap] :
    PureEnvMap (liftEnvFst (a := a) (rStTy := rStTy) envMap) where
  out | _, .zero => rfl | _, .succ v' => (pureBoundE_renameM _ _).trans (h.out v')

end SubstStructural

end CallCCombinators

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst
