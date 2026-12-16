/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.E2EStateRepr  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.FreshnessSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimBranches  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.LocalSessionStep  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.LocalSessionStepAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M2Interfaces  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M3Interfaces  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSm  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.TablesHonest  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoCapTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompFitsVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesTag  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Layout  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SessLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
public meta import Lean

/-!
# Shared `SOKPre` Shape/Linearity Automation & Monotonicity Lemmas (`AutoCompHaltedPrefixSOKBase`)

Consolidates metaprogramming tactics (`dsimpUsedDecls`, `elim_large_divs`, `fast_shp_refl`,
`fast_shp_step`, `e2e_proj_tac`, `e2e_lin_tac`, `e2e_shp_tac`, `sok_ext_dsimp`) and monotonicity /
combinator lemmas shared across `CompRegimeSOK`, `HaltedPrefixReachSOKDClose`, and
`HndlPrefixFinishBounds`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (BV256 Comp Expr PB Ty Var atomicE2EOps atomicPureOps atomicSig
  e2eSessionTargetIface keyIndQT liftRen prefixCtxT sidT smQT)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eMirrorBaseTy e2eModelInstTy optSumLeft?
  optSumRight? optZipE sumLeft? sumRight?)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolXorE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE drvSetBitHaltedE
  drvTy e2ePureE e2eSpqrE emptyDrvStateHaltedE initKemFailSessionTrackE2EE initKemTrackE2EE
  initV1BraidStE2EE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftE2EExpr liftPureOp liftSessionComp
  snocAtomicE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eCaseOpt eLet e2eKeyIndStateTy ext_refl_wk
  ext_step_wk mkStepAPqxdhHooks orE v)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (listSnocE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftExpr liftSort
  liftTy liftVar)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps OpHooks Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks lenCap ofB overrideHooks)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre SatG aExprPre
  aenv_liftWk1 e2ePreOpObl e2ePureHooksG e2ePureHooksG_sound e2eTblOpShp envSatG_get ghostJoinShpOk
  ghostPartsShpOf minLayBits ofCapTight satG_mono sokG_anyM_expr sokG_bind sokG_findM_expr
  sokG_mapM_expr sokG_mono sokG_renameM sokG_ret sokG_ret_qFree sokG_tabledOp sokPre_anyM_any
  sokPre_bind sokPre_caseOpt_any sokPre_caseSum_any sokPre_findM_any sokPre_ite_any sokPre_lift1Expr
  sokPre_mono sokPre_of_aExprPre sokPre_of_qFree_ret sokPre_qFree_ret sokPre_ret_anyB_qFree
  sokPre_ret_caseOpt sokPre_ret_caseSum sokPre_ret_findB_qFree sokPre_ret_ite sokPre_ret_letE
  sokPre_ret_mapB_qFree sokPre_ret_pair tightenShp valFitsW_of_satG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  aCompCoinLin aCompCoinShp aCompGenLin aCompGenShp aCompSessLin aCompSessShp aExprLin aExprShp
  ansShpSessE2ERaw capsLinear drvStepShp drvStepShp_mono e2eCryptoOpShp e2eCurveOpShp e2ePureIoLin
  e2ePureOpDispatch e2ePureOpIo e2ePureOpIoOf e2ePureOpLinOk e2ePureOpShp e2ePureOpShpOf fitBLin
  gsStepShp gsStepShp_mono initEntryStepShp instElStepShp kiRespShp mirSendElShp mirStepShp
  natInputsLe prefixStepShp prinEntryStepShp respEntryStepShp sessHStepShp sessHStepShp_mono
  shp_zero_le smpLinOk smpShpE2ERaw sokPre_ret_and sokPre_ret_fst sokPre_ret_inl sokPre_ret_inr
  sokPre_ret_not sokPre_ret_snd sokPre_ret_some stStepShp stStepShp_mono wireTightBaseShp
  wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixPauseShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (isOuterPureExtra outerPureExtraShp
  outerPureHooks)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (isSessPureOverride ofCapAndNat sessCap
  sessPureHooks sessPureShp)

abbrev E2EExprS (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

theorem sokPre_var {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (v : Var Γ t) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.var v)) (ε.get v) :=
  sokPre_of_qFree_ret rfl fun ρ _ hS => ⟨trivial, envSatG_get ℓ Pt ε ρ v hS⟩

theorem sokPre_proj_var {Pt : Type} {inst : BitCodec Pt} {w ℓ capS : ℕ}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ} {v : Var Γ t}
    {U : Shp t} (h : ε.get v = U) :
    @SOKPre Pt inst w ℓ capS MP hw0 Γ t ε (.ret (.var v)) U :=
  h ▸ @sokPre_var w ℓ capS Pt inst MP hw0 Γ t ε v

theorem outerPureHooks_opIo_eq (ℓ : ℕ) (Pt : Type) (o : _root_.ReductionDsl.AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom o)) :
    (outerPureHooks ℓ Pt).opIo o s = (genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opIo o s := by
  dsimp only [outerPureHooks, sessPureHooks, overrideHooks]
  cases isOuterPureExtra o <;> cases isSessPureOverride o <;> simp only [Bool.false_eq_true, ↓reduceIte]

theorem pnat_add_val (a b : ℕ+) : ((a + b : ℕ+) : ℕ) = (a : ℕ) + (b : ℕ) := rfl
theorem pnat_subtype_val (x : ℕ+) : Subtype.val x = (x : ℕ) := rfl
theorem pnat_ofNat_val (n : ℕ) [NeZero n] : ((OfNat.ofNat n : ℕ+) : ℕ) = n := rfl
theorem pnat1_val : ((1 : ℕ+) : ℕ) = 1 := rfl
theorem pnat32_val : ((32 : ℕ+) : ℕ) = 32 := rfl
theorem pnat64_val : ((64 : ℕ+) : ℕ) = 64 := rfl
theorem pnat1568_val : ((1568 : ℕ+) : ℕ) = 1568 := rfl
theorem pnat3168_val : ((3168 : ℕ+) : ℕ) = 3168 := rfl

theorem liftVar_zero {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    liftVar (Pt := Pt) (Var.zero : Var (a :: Γ) a) = Var.zero := rfl

theorem liftVar_succ {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (v : Var Γ a) : liftVar (Pt := Pt) (Var.succ v : Var (b :: Γ) a) = Var.succ (liftVar v) := rfl

@[expose] def fastOuterOpShp (ℓ : ℕ) (Pt : Type) (o : _root_.ReductionDsl.AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom o)) : Shp ((atomicPureOps ℓ Pt).cod o) :=
  match isOuterPureExtra o with
  | true => outerPureExtraShp ℓ Pt o s
  | false =>
      match isSessPureOverride o with
      | true => sessPureShp ℓ Pt o s
      | false => (genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp o s

theorem outerPureHooks_opShp_eq_fast (ℓ : ℕ) (Pt : Type) (o : _root_.ReductionDsl.AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom o)) :
    (outerPureHooks ℓ Pt).opShp o s = fastOuterOpShp ℓ Pt o s := by
  dsimp only [outerPureHooks, sessPureHooks, overrideHooks, fastOuterOpShp]
  cases isOuterPureExtra o <;> cases isSessPureOverride o <;> simp only [Bool.false_eq_true, ↓reduceIte]

@[expose] def fastOuterPureHooks (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) where
  opShp o s := fastOuterOpShp ℓ Pt o s
  opIo o s := (genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opIo o s

theorem outerPureHooks_eq_fast (ℓ : ℕ) (Pt : Type) :
    outerPureHooks ℓ Pt = fastOuterPureHooks ℓ Pt :=
  congrArg₂ OpHooks.mk
    (funext fun o => funext fun s => outerPureHooks_opShp_eq_fast ℓ Pt o s)
    (funext fun o => funext fun s => outerPureHooks_opIo_eq ℓ Pt o s)

@[expose] def fastE2EPureHooksG (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) where
  opShp
    | .ghostStateSplit, s =>
        let sb : ℕ × ℕ := s
        if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then
          ghostPartsShpOf (sb.1 - 2 ^ 20)
        else (fastOuterPureHooks ℓ Pt).opShp .ghostStateSplit s
    | .ghostStateJoin, s =>
        if ghostJoinShpOk s then
          (2 ^ 20 + max (s.2.2.2.2.2.2.2.1 : ℕ) (s.2.2.2.2.2.2.2.2.1.2 : ℕ), 2 ^ 25)
        else (0, 2 ^ 193)
    | .encodeSessionRecord, s => (fastOuterPureHooks ℓ Pt).opShp .encodeSessionRecord s
    | o, s => tightenShp ℓ _ ((fastOuterPureHooks ℓ Pt).opShp o s)
  opIo
    | .ghostStateSplit, s =>
        let sb : ℕ × ℕ := s
        if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then 2 ^ 22 else 2 ^ 193
    | .ghostStateJoin, s => if ghostJoinShpOk s then 2 ^ 20 else 2 ^ 193
    | .encodeSessionRecord, _ => 2 ^ 193
    | o, s => (fastOuterPureHooks ℓ Pt).opIo o s

theorem e2ePureHooksG_eq_fast (ℓ : ℕ) (Pt : Type) :
    e2ePureHooksG ℓ Pt = fastE2EPureHooksG ℓ Pt := by
  refine congrArg₂ OpHooks.mk (funext fun o => funext fun s => ?_) (funext fun o => funext fun s => ?_)
  · cases o <;> simp only [fastOuterPureHooks, outerPureHooks_opShp_eq_fast]
  · cases o <;> simp only [fastOuterPureHooks, outerPureHooks_opIo_eq]

theorem shp_max_zero_left {S₀ : _root_.ReductionDsl.Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t (Shp.zero t) s = s
  | .base _, (_, _) => Prod.ext (Nat.zero_max _) (Nat.zero_max _)
  | .unit, () | .bool, () => rfl
  | .nat, _ => Nat.zero_max _
  | .opt t, s | .tbl t, s => shp_max_zero_left t s
  | .prod t u, (s₁, s₂) | .sum t u, (s₁, s₂) =>
      Prod.ext (shp_max_zero_left t s₁) (shp_max_zero_left u s₂)
  | .list t, (_, s) => Prod.ext (Nat.zero_max _) (shp_max_zero_left t s)

theorem shp_max_zero_right {S₀ : _root_.ReductionDsl.Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t s (Shp.zero t) = s
  | .base _, (_, _) => Prod.ext (Nat.max_zero _) (Nat.max_zero _)
  | .unit, () | .bool, () => rfl
  | .nat, _ => Nat.max_zero _
  | .opt t, s | .tbl t, s => shp_max_zero_right t s
  | .prod t u, (s₁, s₂) | .sum t u, (s₁, s₂) =>
      Prod.ext (shp_max_zero_right t s₁) (shp_max_zero_right u s₂)
  | .list t, (_, s) => Prod.ext (Nat.max_zero _) (shp_max_zero_right t s)

theorem shp_max_opt_zero_left {S₀ : _root_.ReductionDsl.Sig} (t : Ty S₀) (s : Shp (.opt t)) :
    Shp.max (.opt t) (Shp.zero t) s = s := shp_max_zero_left (.opt t) s

theorem shp_max_opt_zero_right {S₀ : _root_.ReductionDsl.Sig} (t : Ty S₀) (s : Shp (.opt t)) :
    Shp.max (.opt t) s (Shp.zero t) = s := shp_max_zero_right (.opt t) s

section ExprShpLin
variable {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
  {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}

theorem aExprShp_sumLeft? (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprShp ℓ MP ε (sumLeft? e) = (aExprShp ℓ MP ε e).1 := by
  dsimp only [sumLeft?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re; simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_right]

theorem aExprShp_sumRight? (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprShp ℓ MP ε (sumRight? e) = (aExprShp ℓ MP ε e).2 := by
  dsimp only [sumRight?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re; simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_left]

theorem aExprShp_optSumLeft? (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprShp ℓ MP ε (optSumLeft? e) = (aExprShp ℓ MP ε e).1 := by
  dsimp only [optSumLeft?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re
  simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_left, shp_max_opt_zero_right]

theorem aExprShp_optSumRight? (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprShp ℓ MP ε (optSumRight? e) = (aExprShp ℓ MP ε e).2 := by
  dsimp only [optSumRight?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re; simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_left]

theorem aExprShp_optZipE (a : E2EExprS ℓ MP Γ (.opt α)) (b : E2EExprS ℓ MP Γ (.opt β)) :
    aExprShp ℓ MP ε (optZipE a b) = (aExprShp ℓ MP ε a, aExprShp ℓ MP ε b) := by
  dsimp only [optZipE, eLet, eCaseOpt, v, Ext.wk, aExprShp, liftTy, Shp.zero]
  generalize aExprShp ℓ MP ε a = ra; generalize aExprShp ℓ MP ε b = rb
  simp only [liftVar_zero, liftVar_succ, AEnv.get_zero, AEnv.get_succ, Shp.max, shp_max_zero_left]

end ExprShpLin

section ExprLinOnly
variable {w ℓ linCap ioLinCap : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
  {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}

theorem aExprLin_sumLeft? (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprLin w ℓ linCap ioLinCap MP ε (sumLeft? e) ↔ aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [sumLeft?, Expr.v0, aExprLin]; simp only [and_true]

theorem aExprLin_sumRight? (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprLin w ℓ linCap ioLinCap MP ε (sumRight? e) ↔ aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [sumRight?, Expr.v0, aExprLin]; simp only [and_true]

theorem aExprLin_optSumLeft? (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprLin w ℓ linCap ioLinCap MP ε (optSumLeft? e) ↔ aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [optSumLeft?, Expr.v0, aExprLin]; simp only [and_true]

theorem aExprLin_optSumRight? (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprLin w ℓ linCap ioLinCap MP ε (optSumRight? e) ↔ aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [optSumRight?, Expr.v0, aExprLin]; simp only [and_true]

theorem aExprLin_optZipE (a : E2EExprS ℓ MP Γ (.opt α)) (b : E2EExprS ℓ MP Γ (.opt β)) :
    aExprLin w ℓ linCap ioLinCap MP ε (optZipE a b) ↔
      (aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b) := by
  dsimp only [optZipE, eLet, eCaseOpt, v, Ext.wk, Expr.v0, aExprLin]; simp only [and_true]

end ExprLinOnly

@[expose] def isProjExpr {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .var _ => true
  | _, _, .fst x | _, _, .snd x | _, _, .some x => isProjExpr x
  | _, _, .pair x y => isProjExpr x && isProjExpr y
  | _, _, _ => false

@[expose] def projShp {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → AEnv Γ → Expr O Γ t → Shp t
  | _, _, ε, .var v => ε.get v
  | _, _, ε, .fst x => (projShp ε x).1
  | _, _, ε, .snd x => (projShp ε x).2
  | _, _, ε, .pair x y => (projShp ε x, projShp ε y)
  | _, .opt t, ε, .some x => show Shp t from projShp ε x
  | _, t, _, _ => Shp.zero t

section ProjShpLemmas
variable {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)}
  {Γ : List (Ty (atomicSig ℓ Pt))}

theorem projShp_var {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (v : Var Γ t) :
    projShp (O := O) ε (.var v) = ε.get v := rfl
theorem projShp_fst {a b : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (x : Expr O Γ (.prod a b)) :
    projShp ε (.fst x) = (projShp ε x).1 := rfl
theorem projShp_snd {a b : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (x : Expr O Γ (.prod a b)) :
    projShp ε (.snd x) = (projShp ε x).2 := rfl
theorem projShp_pair {a b : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (x : Expr O Γ a) (y : Expr O Γ b) :
    projShp ε (.pair x y) = (projShp ε x, projShp ε y) := rfl
theorem projShp_some {a : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (x : Expr O Γ a) :
    projShp ε (.some x) = (show Shp a from projShp ε x) := rfl

end ProjShpLemmas

theorem sokPre_projExpr_raw {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : isProjExpr e = true) :
    SOKPre w ℓ capS MP hw0 ε (.ret e) (projShp ε e) := by
  induction e with
  | var v => exact sokPre_var MP hw0 ε v
  | fst x ih => exact sokPre_ret_fst (ih ε hp)
  | snd x ih => exact sokPre_ret_snd (ih ε hp)
  | some x ih => exact sokPre_ret_some (ih ε hp)
  | pair x y ihx ihy =>
      obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.1 hp
      exact sokPre_ret_pair (ihx ε hx) (ihy ε hy)
  | _ => cases hp

theorem sokPre_projExpr {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {U : Shp t} (hp : isProjExpr e = true) (hle : Shp.Le t (projShp ε e) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret e) U :=
  sokPre_mono hle (sokPre_projExpr_raw ε e hp)

theorem cost_pbytesEq (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesEq m n) = m.val + n.val := rfl
theorem cost_pbytesCat (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesCat m n) = m.val + n.val := rfl
theorem cost_bytesEq (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesEq m n) = m.val + n.val := rfl
theorem cost_bytesCat (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesCat m n) = m.val + n.val := rfl
theorem cost_bytesLtOp (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesLtOp m n) = m.val + n.val := rfl
theorem cost_pbytesWiden (ℓ : ℕ) (w d : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesWiden w d) = w.val + d.val := rfl
theorem cost_bytesWiden (ℓ : ℕ) (w d : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesWiden w d) = w.val + d.val := rfl
theorem cost_pbytesTakeK (ℓ : ℕ) (w k : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesTakeK w k) = w.val + k.val := rfl
theorem cost_bytesTakeK (ℓ : ℕ) (w k : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesTakeK w k) = w.val + k.val := rfl

theorem sessPureShp_finVal (ℓ m : ℕ) (Pt : Type) (s : Shp ((atomicPureOps ℓ Pt).dom (.finVal m))) :
    sessPureShp ℓ Pt (.finVal m) s = m - 1 := rfl

section RetListComb
variable {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
  {Γ : List (Ty (atomicSig ℓ Pt))}

local notation "SokA" ε:arg c:arg U:arg => SOKPre w ℓ capS MP hw0 ε c U

theorem sokPre_ret_cons {a : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {x : Expr _ Γ a} {xs : Expr _ Γ (.list a)} {L : ℕ} {Sel Uel : Shp a} {L' : ℕ}
    (hFit : Fits w (L + 1)) (hL : L + 1 ≤ L') (hx : SokA ε (.ret x) Uel)
    (hxs : SokA ε (.ret xs) (L, Sel)) (hax : Shp.Le a Uel Sel) :
    SokA ε (.ret (.cons x xs)) (L', Sel) := by
  have hPost : ∀ (vx : a.denote) (vxs : List a.denote),
      SatG ℓ Pt a Uel vx → SatG ℓ Pt (.list a) (L, Sel) vxs →
      (vxs.length + 1 < 2 ^ w) ∧ SatG ℓ Pt (.list a) (L', Sel) (vx :: vxs) := fun vx vxs sx sxs =>
    ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right sxs.1 1) hFit,
     (Nat.add_le_add_right sxs.1 1).trans hL, fun y hy =>
      (List.mem_cons.1 hy).elim (· ▸ satG_mono a Uel Sel _ hax sx) (sxs.2 y)⟩
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.cons x xs) = true
  · obtain ⟨hqx, hqxs⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fx, sx⟩ := sokPre_qFree_ret hqx hx hF hS
    obtain ⟨fxs, sxs⟩ := sokPre_qFree_ret hqxs hxs hF hS
    have ⟨hf, hs⟩ := hPost _ _ sx sxs; exact ⟨⟨fx, fxs, hf⟩, hs⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]; rw [ite_eq_right hqf]
    exact sokG_bind hx (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hxs)
      (sokG_ret fun ρ _ hS =>
        let ⟨hf, hs⟩ := hPost _ _ (envSatG_get ℓ Pt _ ρ (.succ .zero) hS) (envSatG_get ℓ Pt _ ρ .zero hS)
        ⟨⟨trivial, trivial, hf⟩, hs⟩))

theorem sokPre_ret_appendL {a : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {K L₁ L₂ L' : ℕ} {Sel : Shp a} {xs ys : Expr _ Γ (.list a)}
    (hK : Fits w K) (hL : min K (L₁ + L₂) ≤ L')
    (hxs : SokA ε (.ret xs) (L₁, Sel)) (hys : SokA ε (.ret ys) (L₂, Sel)) :
    SokA ε (.ret (.appendL K xs ys)) (L', Sel) := by
  have hPost : ∀ (vxs vys : List a.denote),
      SatG ℓ Pt (.list a) (L₁, Sel) vxs → SatG ℓ Pt (.list a) (L₂, Sel) vys →
      SatG ℓ Pt (.list a) (L', Sel) ((vxs ++ vys).take K) := fun vxs vys sx sy =>
    ⟨by rw [List.length_take, List.length_append]
        exact (min_le_min le_rfl (Nat.add_le_add sx.1 sy.1)).trans hL,
     fun z hz => (List.mem_append.1 (List.mem_of_mem_take hz)).elim (sx.2 z) (sy.2 z)⟩
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.appendL K xs ys) = true
  · obtain ⟨hqx, hqy⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fx, sx⟩ := sokPre_qFree_ret hqx hxs hF hS
    obtain ⟨fy, sy⟩ := sokPre_qFree_ret hqy hys hF hS
    exact ⟨⟨hK, fx, fy⟩, hPost _ _ sx sy⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]; rw [ite_eq_right hqf]
    exact sokG_bind hxs (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hys)
      (sokG_ret fun ρ _ hS => ⟨⟨hK, trivial, trivial⟩,
        hPost _ _ (envSatG_get ℓ Pt _ ρ (.succ .zero) hS) (envSatG_get ℓ Pt _ ρ .zero hS)⟩))

theorem sokPre_ret_findB_any {a : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ} {K : ℕ}
    {l : Expr _ Γ (.list a)} {p : Expr _ (a :: Γ) .bool} {Sl : Shp (.list a)} {U : Shp (.opt a)}
    (hK : Fits w K) (hl : SokA ε (.ret l) Sl) (hp : SokA (.cons Sl.2 ε) (.ret p) ())
    (hout : Shp.Le (.opt a) Sl.2 U) : SokA ε (.ret (.findB K l p)) U := by
  by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.findB K l p) = true
  · exact sokPre_ret_findB_qFree hqf hK hl hp hout
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]; rw [ite_eq_right hqf]
    exact sokG_mono hout (sokG_bind hl (sokG_findM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hp)))

theorem sokPre_ret_anyB_any {a : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ} {K : ℕ}
    {l : Expr _ Γ (.list a)} {p : Expr _ (a :: Γ) .bool} {Sl : Shp (.list a)}
    (hK : Fits w K) (hl : SokA ε (.ret l) Sl) (hp : SokA (.cons Sl.2 ε) (.ret p) ()) :
    SokA ε (.ret (.anyB K l p)) () := by
  by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.anyB K l p) = true
  · exact sokPre_ret_anyB_qFree hqf hK hl hp
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]; rw [ite_eq_right hqf]
    exact sokG_bind hl (sokG_anyM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hp))

theorem sokPre_ret_mapB_any {a b : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ} {K : ℕ}
    {l : Expr _ Γ (.list a)} {f : Expr _ (a :: Γ) b} {Sl : Shp (.list a)} {Uf : Shp b}
    {U : Shp (.list b)} (hK : Fits w K) (hl : SokA ε (.ret l) Sl)
    (hf : SokA (.cons Sl.2 ε) (.ret f) Uf) (hout : Shp.Le (.list b) ((min K Sl.1 : ℕ), Uf) U) :
    SokA ε (.ret (.mapB K l f)) U := by
  by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.mapB K l f) = true
  · exact sokPre_ret_mapB_qFree hqf hK hl hf hout
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]; rw [ite_eq_right hqf]
    exact sokG_mono hout (sokG_bind hl (sokG_mapM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hf)))

end RetListComb

theorem sokPre_op_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)}
    {Sa : Shp ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)}
    {U : Shp ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o)}
    (ha : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret a) Sa)
    (hobl : e2ePreOpObl w ℓ o Sa) (hle : Shp.Le _ (e2eTblOpShp ℓ o Sa) U) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (.op o a)) U := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512 p).trans (by decide)
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  refine sokPre_mono hle ?_
  dsimp only [SOKPre, reSampC, liftC, liftE]
  by_cases ho : (tbl o).isSome = true
  · rw [dite_eq_left ho]
    have hnh : isNonHmacE2EOp o = true := by
      rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
      · simp [tbl, modelRawTbl, e2eRawTbl] at ho
      all_goals exact hobl
    exact sokG_bind ha (sokG_tabledOp MP hw64 hw192 hPt512 hcap8ℓ hcapFit ε o ho hnh Sa)
  · rw [dite_eq_right ho]
    by_cases hqf : qFree tbl (.op o a) = true
    · rw [guardQ, ite_eq_left hqf]
      obtain ⟨_, hqa⟩ := Bool.and_eq_true_iff.1 hqf
      refine sokG_ret fun ρ hF hS => ?_
      obtain ⟨fa, sa⟩ := sokPre_qFree_ret hqa ha hF hS
      rcases o with (p | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
      · obtain ⟨sout, hio⟩ := e2ePureHooksG_sound hw64 hw192 hPt768 p Sa (a.eval ρ) sa hobl.2
        exact ⟨⟨fa, valFitsW_of_satG _ _ _ hobl.1 sout,
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio 1)) hobl.2⟩,
          sout⟩
      all_goals simp [tbl, modelRawTbl, e2eRawTbl] at ho
    · rw [guardQ, ite_eq_right hqf]
      exact sokG_bind ha (sokG_ret_qFree MP hw64 hw192 hPt768 (.cons Sa ε) (.op o (.var .zero))
        (by dsimp only [qFree]; cases h : (tbl o).isSome <;> [rfl; exact False.elim (ho h)])
        ⟨trivial, hobl⟩)

/-! ### 3.8 Step 2 Subprogram `SOKPre` Combinators -/

section E2ESokComb
variable {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
  {Γ : List (Ty (e2eSig ℓ))}

local notation "LT" t:arg => liftTy (Pt := Pt) t
local notation "SC" => Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
  (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
local notation "SokE" ε:arg e:arg U:arg =>
  SOKPre w ℓ capS MP hw0 ε (Comp.ret (liftE2EExpr (Pt := Pt) e)) U
local notation "SokC" ε:arg c:arg U:arg =>
  SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) c) U

theorem sokPre_e2e_letE {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a} {body : E2EExprS ℓ MP (a :: Γ) b} {Sa : Shp (LT a)} {U : Shp (LT b)}
    (hx : SokE ε x Sa)
    (hbody : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (.ret (liftE2EExpr (Pt := Pt) body)) U) :
    SokE ε (.letE x body) U := sokPre_ret_letE hx hbody

theorem sokPre_e2e_ite {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : E2EExprS ℓ MP Γ .bool} {t f : E2EExprS ℓ MP Γ a} {U : Shp (LT a)}
    (hc : SokE ε c ()) (ht : SokE ε t U) (hf : SokE ε f U) :
    SokE ε (.ite c t f) U := sokPre_ret_ite hc ht hf

theorem sokPre_e2e_caseOpt {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.opt a)} {n : E2EExprS ℓ MP Γ b} {s : E2EExprS ℓ MP (a :: Γ) b}
    {Sa : Shp (LT a)} {U : Shp (LT b)}
    (hx : SokE ε x (show Shp (.opt (LT a)) from Sa)) (hn : SokE ε n U)
    (hs : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (.ret (liftE2EExpr (Pt := Pt) s)) U) :
    SokE ε (.caseOpt x n s) U := sokPre_ret_caseOpt hx hn hs

theorem sokPre_e2e_caseSum {a b d : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.sum a b)} {l : E2EExprS ℓ MP (a :: Γ) d} {r : E2EExprS ℓ MP (b :: Γ) d}
    {Sa : Shp (LT a)} {Sb : Shp (LT b)} {U : Shp (LT d)} (hx : SokE ε x (Sa, Sb))
    (hl : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (.ret (liftE2EExpr (Pt := Pt) l)) U)
    (hr : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (b :: Γ)) (.cons Sb ε)
      (.ret (liftE2EExpr (Pt := Pt) r)) U) :
    SokE ε (.caseSum x l r) U := sokPre_ret_caseSum hx hl hr

theorem sokPre_e2e_pair {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a} {y : E2EExprS ℓ MP Γ b} {Sa : Shp (LT a)} {Sb : Shp (LT b)}
    (hx : SokE ε x Sa) (hy : SokE ε y Sb) : SokE ε (.pair x y) (Sa, Sb) := sokPre_ret_pair hx hy

theorem sokPre_e2e_inl {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a} {Sa : Shp (LT a)} {Sb : Shp (LT b)} (hx : SokE ε x Sa) :
    SokE ε (.inl (u := b) x) (Sa, Sb) := sokPre_ret_inl hx

theorem sokPre_e2e_inr {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {y : E2EExprS ℓ MP Γ b} {Sa : Shp (LT a)} {Sb : Shp (LT b)} (hy : SokE ε y Sb) :
    SokE ε (.inr (t := a) y) (Sa, Sb) := sokPre_ret_inr hy

theorem sokPre_e2e_not {ε : AEnv (liftCtx (Pt := Pt) Γ)} {x : E2EExprS ℓ MP Γ .bool}
    (hx : SokE ε x ()) : SokE ε (.not x) () := sokPre_ret_not hx

theorem sokPre_e2e_and {ε : AEnv (liftCtx (Pt := Pt) Γ)} {x y : E2EExprS ℓ MP Γ .bool}
    (hx : SokE ε x ()) (hy : SokE ε y ()) : SokE ε (.and x y) () := sokPre_ret_and hx hy

theorem sokPre_e2e_or {ε : AEnv (liftCtx (Pt := Pt) Γ)} {x y : E2EExprS ℓ MP Γ .bool}
    (hx : SokE ε x ()) (hy : SokE ε y ()) : SokE ε (orE x y) () :=
  sokPre_e2e_not (sokPre_e2e_and (sokPre_e2e_not hx) (sokPre_e2e_not hy))

theorem sokPre_e2e_boolXorE {ε : AEnv (liftCtx (Pt := Pt) Γ)} {x y : E2EExprS ℓ MP Γ .bool}
    (hx : SokE ε x ()) (hy : SokE ε y ()) : SokE ε (boolXorE x y) () :=
  sokPre_e2e_ite hx (sokPre_e2e_not hy) hy

theorem sokPre_e2e_fst {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.prod a b)} {Sa : Shp (LT a)} {Sb : Shp (LT b)}
    (hx : SokE ε x (Sa, Sb)) : SokE ε (.fst x) Sa := sokPre_ret_fst hx

theorem sokPre_e2e_snd {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.prod a b)} {Sa : Shp (LT a)} {Sb : Shp (LT b)}
    (hx : SokE ε x (Sa, Sb)) : SokE ε (.snd x) Sb := sokPre_ret_snd hx

theorem sokPre_e2e_anyB {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)} {p : E2EExprS ℓ MP (a :: Γ) .bool} {Sl : Shp (.list (LT a))}
    (hK : Fits w K) (hl : SokE ε l Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (.ret (liftE2EExpr (Pt := Pt) p)) ()) :
    SokE ε (.anyB K l p) () := sokPre_ret_anyB_any hK hl hp

theorem sokPre_sess_bind {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : SC Γ a} {k : SC (a :: Γ) b} {Sa : Shp (LT a)} {U : Shp (LT b)} (hc : SokC ε c Sa)
    (hk : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (liftSessionComp (Pt := Pt) k) U) :
    SokC ε (.bind c k) U := sokPre_bind hc hk

theorem sokPre_sess_ite {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : E2EExprS ℓ MP Γ .bool} {t f : SC Γ a} {U : Shp (LT a)}
    (hc : SokE ε c ()) (ht : SokC ε t U) (hf : SokC ε f U) :
    SokC ε (.ite c t f) U := sokPre_ite_any hc ht hf

theorem sokPre_sess_caseOpt {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.opt a)} {n : SC Γ b} {s : SC (a :: Γ) b}
    {Sa : Shp (LT a)} {U : Shp (LT b)}
    (hx : SokE ε x (show Shp (.opt (LT a)) from Sa)) (hn : SokC ε n U)
    (hs : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (liftSessionComp (Pt := Pt) s) U) :
    SokC ε (.caseOpt x n s) U := sokPre_caseOpt_any hx hn hs

theorem sokPre_sess_caseSum {a b d : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.sum a b)} {l : SC (a :: Γ) d} {r : SC (b :: Γ) d}
    {Sa : Shp (LT a)} {Sb : Shp (LT b)} {U : Shp (LT d)} (hx : SokE ε x (Sa, Sb))
    (hl : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (liftSessionComp (Pt := Pt) l) U)
    (hr : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (b :: Γ)) (.cons Sb ε)
      (liftSessionComp (Pt := Pt) r) U) :
    SokC ε (.caseSum x l r) U := sokPre_caseSum_any hx hl hr

theorem sokPre_e2e_some {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a} {Sa : Shp (LT a)} (hx : SokE ε x Sa) :
    SokE ε (.some x) (show Shp (.opt (LT a)) from Sa) := sokPre_ret_some hx

theorem sokPre_e2e_cons {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a} {xs : E2EExprS ℓ MP Γ (.list a)} {L L' : ℕ} {Uel Sel : Shp (LT a)}
    (hFit : Fits w (L + 1)) (hL : L + 1 ≤ L') (hx : SokE ε x Uel)
    (hxs : SokE ε xs (L, Sel)) (hax : Shp.Le (LT a) Uel Sel) :
    SokE ε (.cons x xs) (L', Sel) := sokPre_ret_cons hFit hL hx hxs hax

theorem sokPre_e2e_findB {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)} {p : E2EExprS ℓ MP (a :: Γ) .bool}
    {Sl : Shp (.list (LT a))} {U : Shp (.opt (LT a))} (hK : Fits w K) (hl : SokE ε l Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (.ret (liftE2EExpr (Pt := Pt) p)) ())
    (hout : Shp.Le (.opt (LT a)) Sl.2 U) :
    SokE ε (.findB K l p) U := sokPre_ret_findB_any hK hl hp hout

theorem sokPre_e2e_mapB {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)} {f : E2EExprS ℓ MP (a :: Γ) b}
    {Sl : Shp (.list (LT a))} {Uf : Shp (LT b)} {U : Shp (.list (LT b))}
    (hK : Fits w K) (hl : SokE ε l Sl)
    (hf : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (.ret (liftE2EExpr (Pt := Pt) f)) Uf)
    (hout : Shp.Le (.list (LT b)) ((min K Sl.1 : ℕ), Uf) U) :
    SokE ε (.mapB K l f) U := sokPre_ret_mapB_any hK hl hf hout

theorem sokPre_sess_findM {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)} {p : SC (a :: Γ) .bool}
    {Sl : Shp (.list (LT a))} {U : Shp (.opt (LT a))} (hK : Fits w K) (hl : SokE ε l Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (liftSessionComp (Pt := Pt) p) ())
    (hout : Shp.Le (.opt (LT a)) Sl.2 U) :
    SokC ε (.findM K l p) U := sokPre_findM_any hK hl hp hout

theorem sokPre_sess_anyM {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)} {p : SC (a :: Γ) .bool} {Sl : Shp (.list (LT a))}
    (hK : Fits w K) (hl : SokE ε l Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (liftSessionComp (Pt := Pt) p) ()) :
    SokC ε (.anyM K l p) () := sokPre_anyM_any hK hl hp

theorem sokPre_listSnocE {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {K L L' : ℕ} {Sel : Shp (LT a)} {xs : E2EExprS ℓ MP Γ (.list a)} {x : E2EExprS ℓ MP Γ a}
    (hK1 : Fits w (K + 1)) (h1 : Fits w 1) (hKL : min (K + 1) (L + 1) ≤ L')
    (hxs : SokE ε xs (L, Sel)) (hx : SokE ε x Sel) : SokE ε (listSnocE K xs x) (L', Sel) := by
  unfold listSnocE
  refine sokPre_ret_appendL (L₂ := 1) hK1 hKL hxs
    (sokPre_e2e_cons h1 le_rfl hx ?_ (le_refl _ Sel))
  exact sokPre_of_qFree_ret (e := liftE2EExpr (Pt := Pt) (.nil (t := a))) rfl fun _ _ _ =>
    ⟨trivial, le_rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩

end E2ESokComb

theorem sokPre_e2e_var_eq {w ℓ capS : ℕ} {Pt : Type} {inst : BitCodec Pt}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {v : Var Γ a} {U : Shp (liftTy (Pt := Pt) a)}
    (h : ε.get (liftVar v) = U) :
    @SOKPre Pt inst w ℓ capS MP hw0 _ _ ε (.ret (liftE2EExpr (Pt := Pt) (.var v))) U :=
  sokPre_proj_var h

@[expose] def extSmRShp (w ℓ capS : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt)
      (CryptoVerification.E2E.Costed.smRT (ℓ := ℓ) (CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ)))) :=
  (((capS / 9) / 32 + 1, capS),
   (((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ)))), (0, capS)))

abbrev pqxdhHk {Pt : Type} (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) :=
  mkStepAPqxdhHooks ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)

theorem aenv_get_zero {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Γ : List (Ty S₀)}
    (s : Shp a) (ε : AEnv Γ) : (AEnv.cons s ε).get (Var.zero : Var (a :: Γ) a) = s := rfl

theorem aenv_get_succ {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (s : Shp b) (ε : AEnv Γ) (v : Var Γ a) :
    (AEnv.cons s ε).get (Var.succ v : Var (b :: Γ) a) = ε.get v := rfl

private meta def mkNs (p : Lean.Name) (xs : Array String) : Array Lean.Name :=
  xs.map fun s => (s.splitOn ".").foldl Lean.Name.str p

private meta def nsPq : Lean.Name := `Computational.Proofs.E2E.Dsl.PqxdhSimTypes
private meta def nsRep : Lean.Name := `Computational.Proofs.E2E.Dsl.E2EStateRepr
private meta def nsAux : Lean.Name := `Computational.Proofs.E2E.Dsl.StartAndExtSmAux
private meta def nsE2E : Lean.Name := `CryptoVerification.E2E.Costed
private meta def nsTbl : Lean.Name := `Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
private meta def nsDsl : Lean.Name := `ReductionDsl

private meta def baseTyNames : Array String :=
  #["B", "PB", "PU32", "U8", "U32", "U64", "BV128", "BV256", "BV512", "FinT", "IdKey", "PK", "PlainT"]

private meta def extTyNames : Array String := baseTyNames ++ #["BinStT", "GhostStT"]

private meta def recTyNames : Array String :=
  #["drKeyT", "bundleT", "hdrT", "sidT", "keyIndQT", "keyIndRT", "smQT", "smRT", "recvResultT",
    "prefixCtxT", "signalHdrT", "signalParsedT", "ghostPartsT", "drSenderChainT", "drRecvChainT",
    "spqrParamsT", "spqrVnT", "spqrPrevEntryT", "spqrDirT", "spqrEpochLinkT", "spqrChainT",
    "spqrStatePartsT"]

meta def dsimpUsedDecls (decls : Array Lean.Name) (thms : Array Lean.Name := #[]) (rounds : Nat := 4) :
    Lean.Elab.Tactic.TacticM Unit := do
  for _ in [:rounds] do
    let mvar ← Lean.Elab.Tactic.getMainGoal
    let used := (← Lean.instantiateMVars (← mvar.getType)).getUsedConstantsAsSet
    let present := decls.filter used.contains
    if present.isEmpty then break
    let mut st : Lean.Meta.SimpTheorems := {}
    for c in present do st ← st.addDeclToUnfold c
    for t in thms do st ← st.addConst t
    let ctx ← Lean.Meta.Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[st])
      (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
    let (some mvar', _) ← Lean.Meta.dsimpGoal mvar ctx | break
    if mvar' == mvar then break
    Lean.Elab.Tactic.replaceMainGoal [mvar']

meta def w1Decls : Array Lean.Name :=
  #[``pqxdhHk, ``Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface,
    ``Computational.Proofs.E2E.Dsl.PqxdhSimBranches.natEqE, ``liftVar,
    ``Expr.v0, ``Expr.v1, ``Expr.v2, ``Expr.v3, ``Expr.v4, ``Expr.v5, ``Expr.v6] ++
  mkNs nsPq #["sBytes32C", "mkStepAPqxdhHooks", "E2EPqxdhHooks.pureOp", "E2EPqxdhHooks.callPrim",
    "E2EPqxdhHooks.sampBv256", "E2EPqxdhHooks.sampBool", "stepAIface",
    "eLet", "eLet2", "eCaseOpt", "eCaseSum", "eFind", "eAny", "eMap",
    "letV", "bindV", "bindV2", "caseOptV", "caseSumV", "findMV", "anyMV", "mapMV",
    "orE", "isSomeE", "isNoneE", "optMapE", "nat2EqE", "nat3EqE", "nat4EqE", "finValE",
    "sidKeyE", "sidEqE", "optEqByE", "optPu32EqE", "optPb32EqE", "v", "Ext.wk", "Ext.refl", "Ext.step"] ++
  mkNs `Computational.Proofs.E2E.Dsl.TablesHonest #["e2ePureOp", "e2eCurveOp", "e2eCryptoOp"] ++
  mkNs nsE2E #["e2eCurveCheckOps", "e2eSamplers", "e2eSessionTargetIface",
    "E2EPureOp.dom", "E2EPureOp.cod", "E2ECryptoOp.dom", "E2ECryptoOp.cod"] ++
  mkNs nsTbl #["e2eCurveCheckOps", "e2eSamplers", "e2eSessionTargetIface", "E2EUnifBase.sort",
    "E2EPureOp.dom", "E2EPureOp.cod", "E2ECryptoOp.dom", "E2ECryptoOp.cod"] ++
  mkNs nsDsl #["unifSamplers", "Samplers.sTy", "Samplers.sDom"]

meta def w1Thms : Array Lean.Name :=
  #[``ext_refl_wk, ``ext_step_wk, ``liftVar_zero, ``liftVar_succ, ``aenv_get_zero, ``aenv_get_succ]

private meta def sharedDrvAccNames : Array String :=
  #["drvBase", "drvCorrPrins", "drvRevSpks", "drvInsts", "drvInstMeta", "drvSt", "drvB",
    "miSid", "miHdr", "miIdA", "miIdB", "miSpkCoins", "imBobAccepted", "imIkACorr",
    "mbPrins", "mbBundles", "mbOpks", "mbSends"]

meta def accDecls : Array Lean.Name :=
  mkNs nsRep (sharedDrvAccNames ++ #["drvPaused", "miGs", "imRespPrin", "imOpkId",
    "kqR1", "kqR2", "kqR3", "kqR4", "kqR5", "kqR6", "kqR7", "kqR8", "kqR9", "kqR10", "kqR11", "kqR12",
    "krR1", "krR2", "krR3", "krR4", "krR5", "krR6", "krR7", "krR8", "krR9"]) ++
  mkNs nsAux sharedDrvAccNames ++
  mkNs nsPq #["stSecb", "stPrin", "stSpk", "stOpk", "stSess", "stResp", "stUsedOpk", "stUsedNoOpk",
    "stSeen", "stRo", "stAdv", "peSec0", "peIkPk", "peSecSign", "peSignPk", "peCorr",
    "beSpkSk", "beSpkPk", "beSpkSig", "bePqSk", "bePqPk", "bePqSig", "beRev",
    "oeSk", "oePk", "oeCons",
    "bndIkB", "bndSpkId", "bndSpkB", "bndSpkSig", "bndOpkB", "bndPqId", "bndPqB", "bndPqSig",
    "hdrIkA", "hdrEkA", "hdrSpkId", "hdrOpkId", "hdrPqId", "hdrKemCt",
    "ieSid", "ieHonPeer", "iePeerIk", "iePeerSpk", "iePeerOpk", "iePeerPq", "ieSpkHon", "ieOpkHon",
    "iePqHon", "ieEkSk", "ieFresh", "ieReal", "ieRand", "ieHdr", "ieTested", "ieRev",
    "reSid", "reIk", "reSpk", "reOpk", "rePq", "reHdr", "reSendHon", "reReal", "reRand", "reTested", "reRev",
    "accIkSk", "accSpkSk", "accOpkSk", "accPqSk", "accTp", "accRp", "accHdr"] ++
  mkNs `Computational.Proofs.E2E.Dsl.FreshnessSim #["gsB", "gsWin"]

meta def accThms : Array Lean.Name := #[``liftVar_zero, ``liftVar_succ, ``aenv_get_zero, ``aenv_get_succ]

elab "e2e_dsimp_walk1" : tactic => dsimpUsedDecls w1Decls w1Thms 6
elab "e2e_dsimp_acc" : tactic => dsimpUsedDecls accDecls accThms 14

theorem e2eOps_cod_pure (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (p : CryptoVerification.E2E.Costed.E2EPureOp) :
    (e2eOps ℓ P C K decT encT).cod (Sum.inl p) = p.cod ℓ := rfl

theorem e2eOps_cod_curve (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp) :
    (e2eOps ℓ P C K decT encT).cod (Sum.inr (Sum.inl cc)) = .bool := by cases cc <;> rfl

theorem e2eOps_cod_crypto (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (c : CryptoVerification.E2E.Costed.E2ECryptoOp) :
    (e2eOps ℓ P C K decT encT).cod (Sum.inr (Sum.inr c)) = c.cod ℓ := rfl

theorem bits_32 : _root_.ReductionDsl.bits 32 = 6 := by decide
theorem bits_64 : _root_.ReductionDsl.bits 64 = 7 := by decide
theorem bits_96 : _root_.ReductionDsl.bits 96 = 7 := by decide
theorem bits_128 : _root_.ReductionDsl.bits 128 = 8 := by decide
theorem bits_160 : _root_.ReductionDsl.bits 160 = 8 := by decide
theorem bits_192 : _root_.ReductionDsl.bits 192 = 8 := by decide
theorem bits_256 : _root_.ReductionDsl.bits 256 = 9 := by decide
theorem bits_1536 : _root_.ReductionDsl.bits 1536 = 11 := by decide
theorem bits_1568 : _root_.ReductionDsl.bits 1568 = 11 := by decide
theorem bits_3168 : _root_.ReductionDsl.bits 3168 = 12 := by decide
theorem decide_ghostJoin17 : decide (2 ^ 17 / 288 ≤ 10999 ∧ 2 ^ 17 ≤ 3168001) = true := by decide

section ShpLeIntro
variable {S₀ : _root_.ReductionDsl.Sig}

theorem shpLe_unit {x y : Shp (.unit : Ty S₀)} : Shp.Le .unit x y := trivial
theorem shpLe_bool {x y : Shp (.bool : Ty S₀)} : Shp.Le .bool x y := trivial
theorem shpLe_prod_mk {a b : Ty S₀} {sa₁ sa₂ : Shp a} {sb₁ sb₂ : Shp b}
    (ha : Shp.Le a sa₁ sa₂) (hb : Shp.Le b sb₁ sb₂) : Shp.Le (.prod a b) (sa₁, sb₁) (sa₂, sb₂) := ⟨ha, hb⟩
theorem shpLe_sum_mk {a b : Ty S₀} {sa₁ sa₂ : Shp a} {sb₁ sb₂ : Shp b}
    (ha : Shp.Le a sa₁ sa₂) (hb : Shp.Le b sb₁ sb₂) : Shp.Le (.sum a b) (sa₁, sb₁) (sa₂, sb₂) := ⟨ha, hb⟩
theorem shpLe_opt {a : Ty S₀} {sa₁ sa₂ : Shp a} (ha : Shp.Le a sa₁ sa₂) : Shp.Le (.opt a) sa₁ sa₂ := ha
theorem shpLe_list_mk {a : Ty S₀} {l₁ l₂ : ℕ} {sa₁ sa₂ : Shp a}
    (hl : l₁ ≤ l₂) (ha : Shp.Le a sa₁ sa₂) : Shp.Le (.list a) (l₁, sa₁) (l₂, sa₂) := ⟨hl, ha⟩
theorem shpLe_tbl {a : Ty S₀} {sa₁ sa₂ : Shp a} (ha : Shp.Le a sa₁ sa₂) : Shp.Le (.tbl a) sa₁ sa₂ := ha
theorem shpLe_nat {a b : ℕ} (h : a ≤ b) : Shp.Le (S := S₀) .nat a b := h

theorem shpLe_max_mk :
    ∀ {t : Ty S₀} {a b c : Shp t}, Shp.Le t a c → Shp.Le t b c → Shp.Le t (Shp.max t a b) c
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, ha, hb => max_le ha hb
  | .base _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ => ⟨max_le ha1 hb1, max_le ha2 hb2⟩
  | .opt t, _, _, _, ha, hb => shpLe_max_mk (t := t) ha hb
  | .tbl t, _, _, _, ha, hb => shpLe_max_mk (t := t) ha hb
  | .prod t u, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ =>
      ⟨shpLe_max_mk (t := t) ha1 hb1, shpLe_max_mk (t := u) ha2 hb2⟩
  | .sum t u, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ =>
      ⟨shpLe_max_mk (t := t) ha1 hb1, shpLe_max_mk (t := u) ha2 hb2⟩
  | .list t, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ =>
      ⟨max_le ha1 hb1, shpLe_max_mk (t := t) ha2 hb2⟩

end ShpLeIntro

theorem wireTightBaseShp_mono {ℓ b₁ b₂ : ℕ} {Pt : Type}
    (s : _root_.ReductionDsl.AtomicSort) (h : b₁ ≤ b₂) :
    Shp.Le (S := atomicSig ℓ Pt) (.base s) (wireTightBaseShp ℓ b₁ s) (wireTightBaseShp ℓ b₂ s) := by
  cases s <;> dsimp only [wireTightBaseShp, Shp.Le]
  all_goals first
    | exact ⟨le_rfl, le_rfl⟩
    | exact ⟨h, h⟩
    | exact ⟨Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_right h)) 1, h⟩

theorem wireTightShp_mono {ℓ n₁ n₂ l₁ l₂ b₁ b₂ : ℕ} {Pt : Type}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hb : b₁ ≤ b₂) :
    ∀ (t : Ty (atomicSig ℓ Pt)),
      Shp.Le t (wireTightShp ℓ n₁ l₁ b₁ t) (wireTightShp ℓ n₂ l₂ b₂ t)
  | .unit | .bool => trivial
  | .nat => hn
  | .base s => wireTightBaseShp_mono s hb
  | .prod a c | .sum a c => ⟨wireTightShp_mono hn hl hb a, wireTightShp_mono hn hl hb c⟩
  | .opt a | .tbl a => wireTightShp_mono hn hl hb a
  | .list a => ⟨hl, wireTightShp_mono hn hl hb a⟩

elab "e2e_pnat_simp" : tactic => do
  let used := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).getUsedConstantsAsSet
  if !(used.contains ``PNat || used.contains ``Subtype.val || used.contains ``PNat.val) then return
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    try simp only [pnat_subtype_val, pnat_add_val, pnat_ofNat_val,
      pnat1_val, pnat32_val, pnat64_val, pnat1568_val, pnat3168_val]))

macro "e2e_dsimp_walk" : tactic => `(tactic| (
  try dsimp only [liftSessionComp, liftE2EExpr, liftExpr, v, Ext.wk, Ext.refl, Ext.step,
    ext_refl_wk, ext_step_wk, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6];
  e2e_dsimp_acc;
  e2e_dsimp_walk1;
  try simp only [e2eOps_cod_pure, e2eOps_cod_curve, e2eOps_cod_crypto,
    aExprLin_sumLeft?, aExprLin_sumRight?, aExprLin_optSumLeft?, aExprLin_optSumRight?, aExprLin_optZipE,
    aExprShp_sumLeft?, aExprShp_sumRight?, aExprShp_optSumLeft?, aExprShp_optSumRight?, aExprShp_optZipE,
    liftVar_zero, liftVar_succ];
  try dsimp only [aCompSessLin, aCompSessShp, aCompCoinLin, aCompCoinShp, aCompGenLin, aCompGenShp,
    aExprLin, aExprShp, smpShpE2ERaw, ansShpSessE2ERaw, smpLinOk,
    e2eCurveOpShp, e2eCryptoOpShp, e2ePureOpShp, e2ePureOpShpOf, e2ePureOpIo, e2ePureOpIoOf,
    e2ePureOpDispatch, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
  try exact trivial;
  try (
    try simp only [
      aExprLin_sumLeft?, aExprLin_sumRight?, aExprLin_optSumLeft?, aExprLin_optSumRight?, aExprLin_optZipE,
      aExprShp_sumLeft?, aExprShp_sumRight?, aExprShp_optSumLeft?, aExprShp_optSumRight?, aExprShp_optZipE,
      e2ePureHooksG_eq_fast, outerPureHooks_eq_fast,
      shp_max_zero_left, shp_max_zero_right, shp_max_opt_zero_left, shp_max_opt_zero_right];
    try dsimp only [aExprShp, aExprLin, e2ePureOpShp, e2ePureOpShpOf, e2ePureOpIo, e2ePureOpIoOf,
      e2ePureOpDispatch, fastE2EPureHooksG, fastOuterPureHooks,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ])))

meta def tdefDecls : Array Lean.Name :=
  #[``CryptoGames.SM.posTy, ``Computational.Proofs.E2E.Dsl.M2Interfaces.e2eRecTy,
    ``Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy,
    ``Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
    ``drvTy, ``liftPureOp, ``liftTy, ``liftCtx, ``liftSort, ``Shp] ++
  mkNs nsRep #["e2eMirrorPrinEntryTy", "e2eMirrorBundleEntryTy", "e2eMirrorOpkEntryTy",
    "e2eMirrorSendEntryTy", "e2eMirrorBaseTy", "e2eModelInstTy", "e2eInstMetaTy", "e2eDrvStateTy"] ++
  mkNs nsPq #["e2ePrincipalEntryTy", "e2eSpkBundleEntryTy", "e2eOpkEntryTy",
    "e2eInitiatorEntryTy", "e2eRespEntryTy", "e2eKeyIndStateTy"] ++
  mkNs `Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
    #["kemCoinsT", "kemSentEntryT", "kemTrackT", "sessHTy"] ++
  mkNs nsE2E (recTyNames ++ extTyNames ++
    #["E2EPureOp.dom", "E2EPureOp.cod", "E2ECryptoOp.dom", "E2ECryptoOp.cod"]) ++
  mkNs nsTbl (extTyNames ++
    #["E2EPureOp.dom", "E2EPureOp.cod", "E2ECryptoOp.dom", "E2ECryptoOp.cod"]) ++
  mkNs nsDsl (recTyNames ++ extTyNames ++ #["PtT"])

elab "e2e_dsimp_type_defs" : tactic => dsimpUsedDecls tdefDecls #[] 6

meta def contDecls : Array Lean.Name := #[
  ``prefixStepShp, ``drvStepShp, ``mirStepShp, ``sessHStepShp, ``stStepShp, ``instElStepShp,
  ``gsStepShp, ``kiRespShp, ``extSmRShp, ``prefixPauseShp, ``mirSendElShp, ``prinEntryStepShp,
  ``initEntryStepShp, ``respEntryStepShp]
elab "e2e_dsimp_containers" : tactic => dsimpUsedDecls contDecls accThms 4

macro "e2e_dsimp_shapes1" : tactic => `(tactic| (
  try dsimp only [liftPureOp, e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureOpIo,
    e2ePureOpIoOf, e2ePureOpDispatch, e2ePureIoLin, e2eCurveOpShp, e2eCryptoOpShp];
  try simp only [cost_pbytesEq, cost_pbytesCat, cost_bytesEq, cost_bytesCat, cost_bytesLtOp,
    cost_pbytesWiden, cost_bytesWiden, cost_pbytesTakeK, cost_bytesTakeK,
    e2ePureHooksG_eq_fast, outerPureHooks_eq_fast, sessPureShp_finVal];
  e2e_dsimp_containers;
  e2e_dsimp_type_defs;
  try dsimp only [liftPureOp, fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp,
    isOuterPureExtra, isSessPureOverride, wireTightShp, wireTightBaseShp,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
  e2e_pnat_simp))

theorem div_lt_mul_add_pos (a k : ℕ) (hk : 0 < k) : a < k * (a / k) + k := by
  have := Nat.div_add_mod a k; have := Nat.mod_lt a hk; omega

theorem instElStepShp_mono {S : Setup} {ℓ u u' : ℕ} {Pt : Type} (hu : u ≤ u') :
    Shp.Le (liftTy (Pt := Pt) (e2eModelInstTy S ℓ))
      (instElStepShp S ℓ u Pt) (instElStepShp S ℓ u' Pt) := by
  dsimp only [instElStepShp]
  exact ⟨le_refl _ _, ⟨le_refl _ _, ⟨⟨le_rfl, le_rfl⟩,
    ⟨⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, gsStepShp_mono hu⟩⟩⟩⟩⟩

elab "elim_large_divs" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic1 fun mvarId => do
    let rec findInnerDiv (e : Lean.Expr) : Option (Lean.Expr × Nat) :=
      let child := match e with
        | .app f x => (findInnerDiv f).orElse fun _ => findInnerDiv x
        | .letE _ t v b _ =>
            (findInnerDiv t).orElse fun _ => (findInnerDiv v).orElse fun _ => findInnerDiv b
        | _ => none
      match child with
      | some res => some res
      | none =>
        match e.getAppFnArgs with
        | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``Nat.div, #[a, b]) =>
          match b.nat? with | some k => if k ≥ 8 then some (a, k) else none | none => none
        | _ => none
    let mut g := mvarId
    for _ in [:64] do
      let tgt ← Lean.instantiateMVars (← g.getType)
      match findInnerDiv tgt with
      | none => return g
      | some (a, k) =>
        let kExpr ← Lean.Meta.mkNumeral (Lean.mkConst ``Nat) k
        let hkPrf ← Lean.Meta.mkAppM ``Nat.zero_lt_succ #[← Lean.Meta.mkNumeral (Lean.mkConst ``Nat) (k - 1)]
        let prf ← Lean.Meta.mkAppM ``Nat.mul_div_le #[a, kExpr]
        g ← g.assert `h_mul_div (← Lean.Meta.inferType prf) prf
        let prf2 ← Lean.Meta.mkAppM ``div_lt_mul_add_pos #[a, kExpr, hkPrf]
        g ← g.assert `h_div_upper (← Lean.Meta.inferType prf2) prf2
        let (_, g1) ← g.generalize #[{ expr := ← Lean.Meta.mkAppM ``HDiv.hDiv #[a, kExpr], xName? := some `q_div }]
        let (_, g2) ← g1.intro1P
        g := g2
    return g

private meta def evalRestoreOnErr (stx : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit := do
  let saved ← Lean.saveState
  try Lean.Elab.Tactic.evalTactic stx
  catch e => saved.restore; throw e

elab "fast_shp_refl" : tactic => do
  let tgt ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  match tgt.getAppFnArgs with
  | (``Shp.Le, #[_, _, s1, s2]) =>
    if s1 == s2 || s2.isMVar || s1.isMVar then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact le_refl _ _))
    else if s1.isAppOf ``Shp.zero then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact shp_zero_le _ _))
    else if (s2.hasExprMVar || s1.hasExprMVar) && (← Lean.Meta.withReducible (Lean.Meta.isDefEq s1 s2)) then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact le_refl _ _))
    else if s1.isAppOf ``wireTightShp && s2.isAppOf ``wireTightShp &&
        s1.getAppArgs.size == 6 && s2.getAppArgs.size == 6 && s1.getAppArgs[5]! == s2.getAppArgs[5]! then
      evalRestoreOnErr (← `(tactic| (refine wireTightShp_mono ?_ ?_ ?_ _ <;> omega)))
    else if s1.isAppOf ``wireTightBaseShp && s2.isAppOf ``wireTightBaseShp &&
        s1.getAppArgs.size == 3 && s2.getAppArgs.size == 3 && s1.getAppArgs[2]! == s2.getAppArgs[2]! then
      evalRestoreOnErr (← `(tactic| (refine wireTightBaseShp_mono _ ?_; omega)))
    else if s1.isAppOf ``drvStepShp && s2.isAppOf ``drvStepShp then
      evalRestoreOnErr (← `(tactic| (refine drvStepShp_mono _ _ _ _ _ ?_; omega)))
    else if s1.isAppOf ``gsStepShp && s2.isAppOf ``gsStepShp then
      evalRestoreOnErr (← `(tactic| (refine gsStepShp_mono ?_; omega)))
    else if s1.isAppOf ``instElStepShp && s2.isAppOf ``instElStepShp then
      evalRestoreOnErr (← `(tactic| (refine instElStepShp_mono ?_; omega)))
    else if s1.isAppOf ``stStepShp && s2.isAppOf ``stStepShp then
      evalRestoreOnErr (← `(tactic| (refine stStepShp_mono _ _ _ _ ?_; omega)))
    else if s1.isAppOf ``sessHStepShp && s2.isAppOf ``sessHStepShp then
      evalRestoreOnErr (← `(tactic| (refine sessHStepShp_mono ?_; omega)))
    else if (s2.hasExprMVar || s1.hasExprMVar) &&
        (s1.getAppFn == s2.getAppFn || s2.isAppOf ``Prod.mk || s1.isAppOf ``Prod.mk) &&
        (← Lean.Meta.isDefEq s1 s2) then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact le_refl _ _))
    else Lean.Meta.throwTacticEx `fast_shp_refl (← Lean.Elab.Tactic.getMainGoal) "no match"
  | (``LE.le, #[_, _, s1, s2]) =>
    if s1 == s2 || s2.isMVar || s1.isMVar then Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.le_refl _))
    else if s1.nat? == some 0 then Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.zero_le _))
    else if (s2.hasExprMVar || s1.hasExprMVar) && (← Lean.Meta.withReducible (Lean.Meta.isDefEq s1 s2)) then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.le_refl _))
    else Lean.Meta.throwTacticEx `fast_shp_refl (← Lean.Elab.Tactic.getMainGoal) "no match"
  | _ => Lean.Meta.throwTacticEx `fast_shp_refl (← Lean.Elab.Tactic.getMainGoal) "no match"

elab "fast_shp_step" : tactic => do
  let tgt ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  if tgt.isAppOf ``True then Lean.Elab.Tactic.evalTactic (← `(tactic| exact trivial)); return
  if tgt.isAppOf ``And then Lean.Elab.Tactic.evalTactic (← `(tactic| refine And.intro ?_ ?_)); return
  match tgt.getAppFnArgs with
  | (``Shp.Le, #[_, t, s1, s2]) =>
    let saved ← Lean.saveState
    try Lean.Elab.Tactic.evalTactic (← `(tactic| fast_shp_refl)); return
    catch _ => saved.restore
    if s1.isAppOf ``Shp.max && s1.getAppArgs.size == 4 then
      let a := s1.getAppArgs
      let mvarId ← Lean.Elab.Tactic.getMainGoal
      let g1 ← Lean.Meta.mkFreshExprMVar (Lean.mkApp4 (Lean.mkConst ``Shp.Le) a[0]! a[1]! a[2]! s2)
      let g2 ← Lean.Meta.mkFreshExprMVar (Lean.mkApp4 (Lean.mkConst ``Shp.Le) a[0]! a[1]! a[3]! s2)
      mvarId.assign (Lean.mkAppN (Lean.mkConst ``shpLe_max_mk) #[a[0]!, a[1]!, a[2]!, a[3]!, s2, g1, g2])
      Lean.Elab.Tactic.replaceMainGoal [g1.mvarId!, g2.mvarId!]
    else if t.isAppOf ``Ty.unit then Lean.Elab.Tactic.evalTactic (← `(tactic| exact shpLe_unit))
    else if t.isAppOf ``Ty.bool then Lean.Elab.Tactic.evalTactic (← `(tactic| exact shpLe_bool))
    else if t.isAppOf ``Ty.nat then Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_nat ?_))
    else if t.isAppOf ``Ty.prod && s1.isAppOf ``Prod.mk && s2.isAppOf ``Prod.mk then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_prod_mk ?_ ?_))
    else if t.isAppOf ``Ty.sum && s1.isAppOf ``Prod.mk && s2.isAppOf ``Prod.mk then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_sum_mk ?_ ?_))
    else if t.isAppOf ``Ty.opt then Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_opt ?_))
    else if t.isAppOf ``Ty.tbl then Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_tbl ?_))
    else if t.isAppOf ``Ty.list && s1.isAppOf ``Prod.mk && s2.isAppOf ``Prod.mk then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_list_mk ?_ ?_))
    else Lean.Meta.throwTacticEx `fast_shp_step (← Lean.Elab.Tactic.getMainGoal) "no step"
  | (``LE.le, #[_, _, s1, s2]) =>
    if s1 == s2 || s2.isMVar || s1.isMVar then Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.le_refl _))
    else if s1.nat? == some 0 then Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.zero_le _))
    else if s1.isAppOf ``Max.max then Lean.Elab.Tactic.evalTactic (← `(tactic| refine max_le ?_ ?_))
    else Lean.Meta.throwTacticEx `fast_shp_step (← Lean.Elab.Tactic.getMainGoal) "no step"
  | _ => Lean.Meta.throwTacticEx `fast_shp_step (← Lean.Elab.Tactic.getMainGoal) "no step"

macro "e2e_omega_divs" : tactic => `(tactic| (
  first
  | (elim_large_divs;
     (try simp only [max_self, min_self, Nat.mul_add, Nat.add_mul, Nat.reduceMul, Nat.reduceAdd]);
     omega)
  | omega))

macro "e2e_proj_tac" : tactic => `(tactic| (
  try dsimp only [liftSessionComp, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6];
  e2e_dsimp_acc;
  try dsimp only [liftE2EExpr, liftExpr, liftVar_zero, liftVar_succ];
  refine sokPre_projExpr rfl
    (by dsimp only [projShp, projShp_var, projShp_fst, projShp_snd, projShp_pair, projShp_some,
          liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
        try fast_shp_refl;
        try (
          try dsimp only [prefixStepShp, drvStepShp, mirStepShp, sessHStepShp,
            Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
            Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
            drvTy, liftTy, liftSort, Shp.Le, liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
          (repeat' (first | fast_shp_step | exact Nat.min_le_min_left _ (Nat.le_succ _)));
          all_goals (
            e2e_dsimp_containers;
            try fast_shp_refl;
            try (
              e2e_dsimp_type_defs;
              try dsimp only [wireTightShp, wireTightBaseShp, liftTy, liftSort, Shp, Shp.Le];
              (repeat' fast_shp_step);
              all_goals (e2e_pnat_simp; e2e_omega_divs)))))))

meta def sh2Decls : Array Lean.Name :=
  #[``liftPureOp, ``fastE2EPureHooksG, ``fastOuterPureHooks, ``fastOuterOpShp, ``isOuterPureExtra,
    ``lenCap, ``genOpHooks, ``ofB, ``minLayBits, ``ofCapAndNat, ``ghostPartsShpOf, ``ofCapTight,
    ``e2eOpGuardCap, ``ghostJoinShpOk, ``natInputsLe, ``capsLinear, ``fitBLin, ``fitB, ``atomicSig,
    ``PrefixHeadroom.linCap, ``PrefixHeadroom.ioLinCap, ``wireTightShp, ``wireTightBaseShp,
    ``tightenShp, ``Shp.Le, ``Shp.max, ``Shp.zero] ++
  mkNs `Computational.Proofs.WordRAM.Session.OuterDFSimHooks
    #["hdrConstShp", "spqrStatePartsConstShp", "outerPureExtraShp"] ++
  mkNs `Computational.Proofs.WordRAM.Session.SessLiftSOK
    #["isSessPureOverride", "sessPureShp", "sessCap", "setBaseE"] ++
  mkNs nsDsl (baseTyNames ++
    #["GhostStT", "PtT", "hdrT", "spqrStatePartsT",
      "atomicPureOps", "AtomicPureOp.dom", "AtomicPureOp.cod", "AtomicSpqrKemOp.cod", "Ty.ioCap"])

elab "e2e_dsimp_sh2_core" : tactic => dsimpUsedDecls sh2Decls accThms 6

macro "e2e_dsimp_shapes2" : tactic => `(tactic| (
  e2e_dsimp_sh2_core;
  try simp only [_root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef];
  e2e_pnat_simp;
  e2e_dsimp_sh2_core))

meta def outerContDecls : Array Lean.Name := #[
  ``kiRespShp, ``stStepShp, ``drvStepShp, ``mirStepShp, ``prefixStepShp, ``e2eKeyIndStateTy,
  ``CryptoVerification.E2E.Costed.keyIndRT, ``_root_.ReductionDsl.keyIndRT,
  ``Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
  ``e2eMirrorBaseTy, ``drvTy, ``liftTy, ``liftSort]
elab "e2e_dsimp_outer_shp" : tactic => dsimpUsedDecls outerContDecls accThms 4

meta def recordDecls : Array Lean.Name :=
  #[``prinEntryStepShp, ``initEntryStepShp, ``respEntryStepShp, ``instElStepShp,
    ``mirSendElShp, ``kiRespShp, ``extSmRShp, ``stStepShp, ``drvStepShp, ``mirStepShp,
    ``Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy, ``drvTy,
    ``CryptoVerification.E2E.Costed.keyIndRT, ``_root_.ReductionDsl.keyIndRT,
    ``wireTightShp, ``liftTy, ``liftSort] ++
  mkNs nsPq #["e2ePrincipalEntryTy", "e2eSpkBundleEntryTy", "e2eOpkEntryTy",
    "e2eInitiatorEntryTy", "e2eRespEntryTy", "e2eKeyIndStateTy"] ++
  mkNs nsRep #["e2eModelInstTy", "e2eInstMetaTy", "e2eMirrorBaseTy", "e2eDrvStateTy"] ++
  mkNs nsE2E baseTyNames ++ mkNs nsTbl baseTyNames ++ mkNs nsDsl (baseTyNames ++ #["PtT"])

elab "e2e_dsimp_records" : tactic => dsimpUsedDecls recordDecls accThms 6

macro "e2e_shapes_norm" : tactic => `(tactic| (
  e2e_dsimp_shapes1;
  e2e_dsimp_shapes2;
  try simp only [_root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.atomicIoCoef,
    _root_.ReductionDsl.AtomicSort.ioCap,
    bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
    SignalPqxdh.F_X25519, List.length_nil, List.length_cons, List.length_replicate,
    SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_recv_tot,
    SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot];
  e2e_dsimp_containers;
  e2e_dsimp_sh2_core;
  e2e_dsimp_type_defs;
  e2e_pnat_simp))

macro "e2e_lin_tail" : tactic => `(tactic| (
  try simp only [true_and, and_true];
  (repeat' fast_shp_step);
  all_goals (
    first
    | (dsimp only [PrefixHeadroom.linCap, PrefixHeadroom.ioLinCap]; omega)
    | (e2e_dsimp_outer_shp; dsimp only [PrefixHeadroom.linCap, PrefixHeadroom.ioLinCap]; omega)
    | (e2e_shapes_norm;
       try simp only [Nat.zero_le, true_and, and_true,
         bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
         decide_ghostJoin17, Bool.false_eq_true, Bool.true_and, Bool.and_true,
         ite_self, ite_true, ite_false, max_self, min_self,
         Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub,
         Nat.reduceLeDiff];
       (repeat' fast_shp_step);
       all_goals e2e_omega_divs))))

macro "e2e_lin_tac" : tactic => `(tactic| (e2e_dsimp_walk; e2e_lin_tail))

macro "e2e_shp_step_lin" : tactic => `(tactic|
  (repeat' (first
    | fast_shp_step
    | exact Nat.mul_le_mul_left 4 (by omega)
    | exact Nat.mul_le_mul_left 2 (by omega)
    | exact (Nat.min_le_right _ _).trans (by omega)
    | exact (Nat.min_le_left _ _).trans (by omega))))

macro "e2e_shp_tail" : tactic => `(tactic| (
  (repeat' fast_shp_step);
  all_goals (
    e2e_dsimp_outer_shp;
    e2e_shp_step_lin;
    all_goals (
      e2e_dsimp_records;
      e2e_shp_step_lin;
      all_goals (
        try dsimp only [Shp.max, Shp.zero];
        (repeat' fast_shp_step);
        all_goals (
          e2e_shapes_norm;
          try simp only [Nat.zero_le, true_and, and_true,
            bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
            decide_ghostJoin17, Bool.false_eq_true, Bool.true_and, Bool.and_true,
            ite_self, ite_true, ite_false, max_self, min_self,
            Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub,
            Nat.reduceLeDiff, max_le_iff, le_min_iff, Nat.add_le_add_iff_right];
          (repeat' fast_shp_step);
          all_goals ((try refine Nat.div_le_div_right ?_); e2e_omega_divs)))))))

macro "e2e_shp_tac" : tactic => `(tactic| (e2e_dsimp_walk; e2e_shp_tail))

macro "sok_ext_dsimp" : tactic => `(tactic|
  dsimp only [Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ])

local macro "e2e_pure_obl_dsimp" : tactic => `(tactic| (
  dsimp only [e2ePureE, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
    _root_.ReductionDsl.Ops.sum, Sum.elim, aExprPre, e2ePreOpObl, e2eTblOpShp, e2ePureHooksG];
  simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq];
  dsimp only [fastOuterOpShp, isOuterPureExtra, isSessPureOverride, sessPureShp, sessCap, lenCap,
    genOpHooks, ofB, tightenShp, fitB, atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
    _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
    _root_.ReductionDsl.B, PB, _root_.ReductionDsl.U8, _root_.ReductionDsl.U32,
    _root_.ReductionDsl.U64, BV256, _root_.ReductionDsl.IdKey, Caps, Shp.Le, List.length_nil];
  try simp only [pnat32_val, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, true_and]))

section SubprogSOK
variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt]

private theorem fits_opIo_small (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {io : ℕ} (hio : io ≤ 2 ^ 48) : Fits w (opFitsK * w * (io + 1)) :=
  H.fits_opIo (by dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega)

private theorem sokPre_nil_any (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ) (t : Ty (atomicSig ℓ Pt)) (U : Shp (.list t)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.nil (t := t))) U :=
  sokPre_of_qFree_ret (e := .nil (t := t)) rfl fun _ _ _ =>
    ⟨trivial, Nat.zero_le _, fun _ hm => False.elim (List.not_mem_nil hm)⟩

section SubprogCap
variable [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
  (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
include MP H hcap8ℓ hcapFit

local notation "AO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "SokA" ε:arg e:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε (Comp.ret e) U
local notation "DrvS" u:arg => drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u

local macro "pure_obl_lit" : tactic => do
  let hId := Lean.mkIdent `H
  `(tactic| (e2e_pure_obl_dsimp; exact ⟨($hId).fits_const (by decide), fits_opIo_small $hId (by decide)⟩))

local notation "rPair" => sokPre_ret_pair

private theorem sokPre_initV1BraidStE2EE (isAlice : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} :
    SokA (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (initV1BraidStE2EE isAlice (.var .zero)) (7737, 2 ^ 21) := by
  let ε0 : AEnv (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) := .cons (1, 256) ε
  have hBytesNil : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (ε' : AEnv Δ),
      SokA ε' (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (.bytesLit 32 []) .unit) (7737, 2 ^ 21) := fun _ =>
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by pure_obl_lit) (by e2e_pure_obl_dsimp; omega)
  have hu8 : SokA ε0 (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (.u8Lit 1#8) .unit) (1, 8) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by pure_obl_lit) ⟨le_rfl, le_rfl⟩
  have hu32 : SokA ε0 (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (.u32Lit (if isAlice then 0#32 else 1#32)) .unit) (1, 32) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by pure_obl_lit) ⟨le_rfl, le_rfl⟩
  have hbv : SokA ε0 (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) .bv256ToBytes32 (.var .zero)) (2, 577) :=
    sokPre_op_any (Sa := (1, 256)) MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
      (.inl (.inl .bv256ToBytes32)) (sokPre_var MP H.hw0 _ .zero)
      (by pure_obl_lit) (by e2e_pure_obl_dsimp; omega)
  have hNeg : SokA ε0
      (.snd (e2eSpqrE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) .spqrNegotiateInit
        (.pair (e2ePureE (.u8Lit 1#8) .unit)
          (.pair (e2ePureE (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
            (e2ePureE .bv256ToBytes32 (.var .zero))))))
      (show Shp (.opt (.opt (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32))) from (7737, 2 ^ 21)) := by
    refine sokPre_ret_snd (Ua := ()) (sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
      (.inr (.inr (.inr (.inl .spqrNegotiateInit))))
      (rPair hu8 (rPair hu32 hbv)) rfl ?_)
    dsimp only [e2eTblOpShp, ofCapTight, tightenShp, e2eOpGuardCap, atomicE2EOps,
      _root_.ReductionDsl.atomicAdapterOps, _root_.ReductionDsl.atomicSymOps,
      _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.atomicSpqrKemOps,
      _root_.ReductionDsl.AtomicSpqrKemOp.cod, _root_.ReductionDsl.B, Shp.Le]
    simp only [pnat32_val, Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, true_and]; omega
  have hMaxIdem : Shp.Le (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (Shp.max (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) (7737, 2 ^ 21) (7737, 2 ^ 21))
      (7737, 2 ^ 21) := ⟨max_le le_rfl le_rfl, max_le le_rfl le_rfl⟩
  unfold initV1BraidStE2EE
  exact sokPre_mono hMaxIdem (sokPre_ret_caseOpt hNeg (hBytesNil _)
    (sokPre_mono hMaxIdem (sokPre_ret_caseOpt (sokPre_var MP H.hw0 _ .zero)
      (hBytesNil _) (sokPre_var MP H.hw0 _ .zero))))

theorem sokPre_initKemFailSessionTrackE2EE {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {pqrKeyE : Expr AO Γ (BV256 (ℓ := ℓ) (Pt := Pt))} (hpqr : SokA ε pqrKeyE (1, 256)) :
    SokA ε (initKemFailSessionTrackE2EE pqrKeyE) (sessHStepShp ℓ u Pt) := by
  have hu64 : SokA (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (e2ePureE (.u64Lit 1#64) .unit) (1, 64) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by pure_obl_lit) ⟨le_rfl, le_rfl⟩
  have ht0 : SokA (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.tconst (.nat 0)) (show Shp (.tbl .nat) from 2 * u + 2 ^ 32) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (e := .tconst (.nat 0))
      (H.fits_const (by decide)) (Nat.zero_le _)
  unfold initKemFailSessionTrackE2EE initKemTrackE2EE; dsimp only [sessHStepShp]
  refine rPair (sokPre_ret_letE hpqr ?_) (sokPre_nil_any MP H.hw0 ε _ _)
  exact rPair hu64
    (rPair (sokPre_ret_inl (sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (e := .unit) trivial trivial))
      (rPair (rPair (sokPre_initV1BraidStE2EE MP H hcap8ℓ hcapFit true)
          (sokPre_initV1BraidStE2EE MP H hcap8ℓ hcapFit false))
        (rPair (sokPre_nil_any MP H.hw0 _ _ _)
          (rPair (rPair ht0 ht0)
            (sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (e := .none) trivial (shp_zero_le _ _))))))

theorem sokPre_emptyDrvStateHaltedE {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ}
    {bE : Expr AO Γ .bool} (hb : SokA ε bE ()) :
    SokA ε (emptyDrvStateHaltedE (S := S) bE) (DrvS 0) := by
  let hnil := sokPre_nil_any (capS := capS) MP H.hw0 ε
  let hfls : SokA ε (.bool false) () :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (e := .bool false) trivial trivial
  unfold emptyDrvStateHaltedE
  exact rPair (rPair (hnil _ _) (rPair (hnil _ _) (rPair (hnil _ _) (hnil _ _))))
    (rPair (hnil _ _) (rPair (rPair (hnil _ _) (hnil _ _)) (rPair (hnil _ _) (rPair (hnil _ _)
      (rPair (rPair hfls (rPair (hnil _ _) (rPair (hnil _ _) (rPair (hnil _ _) (rPair (hnil _ _) (rPair (hnil _ _)
        (rPair (hnil _ _) (rPair (hnil _ _) (rPair (hnil _ _) (rPair (hnil _ _) (hnil _ _)))))))))))
        (rPair hb hfls))))))

theorem sokPre_drvSetBitHaltedE {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr AO Γ (drvTy S ℓ Pt)} {bE : Expr AO Γ .bool}
    (hσ : SokA ε σE (DrvS u)) (hb : SokA ε bE ()) :
    SokA ε (drvSetBitHaltedE σE bE) (DrvS u) := by
  unfold drvSetBitHaltedE
  refine sokPre_lift1Expr (rPair hσ hb) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold drvSetBitE; e2e_lin_tac)
    (by unfold drvSetBitE; e2e_dsimp_walk; dsimp only [drvStepShp]; exact le_refl _ _)

theorem sokPre_defaultPrefixCtxHaltedE {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} :
    SokA ε (defaultPrefixCtxHaltedE (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ))
      ((2, 256), ((2, 256), (1, 256))) := by
  have hPbNil : SokA ε (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (.pbytesLit 32 []) .unit) (1, 289) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by pure_obl_lit) (by e2e_pure_obl_dsimp; omega)
  have hZeroId : SokA ε (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) .idKeyOfPbytes (e2ePureE (.pbytesLit 32 []) .unit)) (2, 256) :=
    sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (.inl (.inl .idKeyOfPbytes)) hPbNil
      (by pure_obl_lit) (by e2e_pure_obl_dsimp; exact ⟨le_rfl, le_rfl⟩)
  have hBv0 : SokA ε (e2ePureE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (.bv256Lit 0#256) .unit) (1, 256) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by pure_obl_lit) ⟨le_rfl, le_rfl⟩
  unfold defaultPrefixCtxHaltedE; exact rPair hZeroId (rPair hZeroId hBv0)

end SubprogCap

theorem sokPre_snocAtomicE (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {K L L' : ℕ} {Sel : Shp τ}
    {xsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ)}
    {xE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ τ}
    (hK1 : Fits w (K + 1)) (hKL : min (K + 1) (L + 1) ≤ L')
    (hxs : SOKPre w ℓ capS MP H.hw0 ε (.ret xsE) (L, Sel)) (hx : SOKPre w ℓ capS MP H.hw0 ε (.ret xE) Sel) :
    SOKPre w ℓ capS MP H.hw0 ε (.ret (snocAtomicE K xsE xE)) (L', Sel) := by
  unfold snocAtomicE
  exact sokPre_ret_appendL (L₂ := 1) hK1 hKL hxs
    (sokPre_ret_cons (H.fits_const (by decide)) le_rfl hx (sokPre_nil_any MP H.hw0 ε τ _) (le_refl τ Sel))

end SubprogSOK

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
