/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.HybridInv
import Computational.Proofs.ReductionDsl.FSAEAD.HybridRedBase
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.E2E.SessionAuthQueries
import Computational.Proofs.HeadlineV1.Stage2RouterHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
import Computational.Proofs.ReductionDsl.SessionIoFacts

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Var Expr Comp Ops Iface GameCodec CostedReduction
  UniformSamplerTag AtomicUnifBase OTCCATag FSAEADTag bits reductionSizeBudget
  atomicSig atomicFsOps atomicFig8Ops atomicSamplers
  coinOnlyBaseIface slotOtccaTargetIface fsaeadHeaderIface fig8SmCodec fig8SmCodecDF
  IdKey PlainT fig8PubAdT lctT fsSendStT fsRecvStT fsRrT
  atomicFig8Ops_sizeHonest atomicSamplers_sizeHonest)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.PRFPRNG (prngSMCodec prngSMCodecDF FSHdrTag)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lChainPRG lAeadR lIdeal)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSession (LCt ratchetCostBudget GRedBounded)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compCostW
  compilePureAuxExpr compilePureAuxComp compilePureAuxRed compilePureAuxRed_totalCost_le
  compilePureAuxRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec lPubOfExpr)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureExpr compilePureComp
  compCostBound compilePureExpr_cost_le compilePureComp_cost_le compilePureComp_queries_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (prgZeroMacroBundle multiMacroBundle
  slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters ckaDFToFig8Adapters
  fig8SplitIn_size fig8AdaptQ_size fig8AdaptR_size fig8AdaptQDF_size fig8AdaptRDF_size)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow ckaOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesAuxSize (exprSizeW compSizeW ckaOpS ckaSampS
  compilePureAuxRed_size_le ckaOpMacro_size_le)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (
  fsMultiQueryC fsMultiQueryC_tr fsMultiQueryC_ch fsMultiQueryC_cs fsMultiQueryC_cr
  fsMultiQueryC_dl fsMultiQueryC_ij fsMultiQueryS fsMultiQueryS_apply
  exprWk1 liftEnv1 liftEnv2 liftEnvFst liftEnvFold liftEnvPred2 liftEnvMk3 substExpr
  exprWk1_cost substExpr_cost_le substNoQueryComp renSwap2 envId1 envFst2 envSwapFst2
  callBinaryComp substQueryComp substQueryRed compListMNodes compQueryCount
  comp_renameM_cost comp_renameM_queries callBinaryComp_cost
  envMap_liftEnv1_cost envMap_liftEnvFst_cost envSwapFst2_cost
  substQueryComp_queries_le substQueryRed_totalQueries_le substQueryRed_totalCost_le
  liftFsExpr liftBaseSamp liftFsCoinComp liftFsSlotComp liftNoQuerySlotComp
  liftFsExpr_cost liftBaseSamp_cost liftBaseSamp_queries liftFsCoinComp_cost liftFsCoinComp_queries
  liftFsSlotComp_cost liftFsSlotComp_queries liftNoQuerySlotComp_cost liftNoQuerySlotComp_queries
  hybSessStTy initHybSessStExpr emptySaltSlotAtomExpr
  realTrStep realChStep realCsStep realCrStep realDlStep realIjStep
  slotOtccaImpl slotSessStTy liftSlotHybStep
  slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep
  initRouterStExpr ensureSessInit initRealSessComp initSlotSessComp
  mapRrWithPubExpr runLazyPubSess toFsTag routerQueryMacro fsaeadMultiAtomicIface
  fsMultiSampMacro fsMultiPureAuxBundle compileFsMultiAtomic compileFsMultiDFAtomic)

namespace Computational.Proofs.SessionCostedFig8.BundlesMultiFsRouterCostB

local macro "unfold_hyb_vars" : tactic =>
  `(tactic| try dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7])

section SharedHelpers

private abbrev HSigR (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt

private abbrev HSampR (Pt : Type) (ℓ : ℕ) :=
  ReductionDsl.unifSamplers (S := HSigR Pt ℓ)
    CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)

private abbrev HOpsR (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := HSigR Pt ℓ)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps (S := HSigR Pt ℓ)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

private abbrev I₀PR (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) :=
  Iface.withSamp (CryptoGames.PRG.Costed.prgIface (HSigR Pt ℓ))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev slotI₀S (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) :=
  CryptoGames.OTCCA.Costed.otccaIface (S := HSigR Pt ℓ)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
    (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1

private def optPred {α : Type _} (o : Option α) (P : α → Prop) : Prop :=
  match o with | none => True | some f => P f

@[local simp] private theorem compListMNodes_renameM {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    compListMNodes (c.renameM ξ) = compListMNodes c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compListMNodes, *]

private theorem compListMNodes_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hSamp : ∀ s, compListMNodes (M.sampMacro s) = 0)
    (hQuery : ∀ g, compListMNodes (M.queryMacro g) = 0)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compListMNodes (compilePureAuxComp M c) ≤ compListMNodes c := by
  induction c with
  | sample s _ =>
    simp only [compilePureAuxComp, compListMNodes,
      Computational.Proofs.ReductionDsl.MacroLift.callMacroAux, compListMNodes_renameM, hSamp s]
    omega
  | query g _ =>
    simp only [compilePureAuxComp, compListMNodes,
      Computational.Proofs.ReductionDsl.MacroLift.callMacroAux, compListMNodes_renameM, hQuery g]
    omega
  | _ => simp only [compilePureAuxComp, compListMNodes]; omega

end SharedHelpers

/-! ## 8. AST `.size` Bounds -/

section SizeBounds

private theorem one_le_exprSize {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  cases e with
  | nat n => exact ReductionDsl.one_le_bits n
  | mulK k _ | divK k _ | modK k _ =>
    have := ReductionDsl.one_le_bits k; simp only [Expr.size]; omega
  | _ => simp only [Expr.size]; omega

@[simp] private theorem exprWk1_size {S : Sig} {O : Ops S} {a t : Ty S} {Γ : List (Ty S)}
    (e : Expr O Γ t) : (exprWk1 (a := a) e).size = e.size :=
  Expr.renameM_size _ e

private theorem liftEnv1_size_le {S : Sig} {O : Ops S} {a : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (liftEnv1 envMap v).size ≤ 2
  | _, .zero => by simp [liftEnv1, Expr.size]
  | _, .succ w => by simp only [liftEnv1, exprWk1_size]; exact hEnv w

private theorem liftEnv2_size_le {S : Sig} {O : Ops S} {a b : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), (liftEnv2 envMap v).size ≤ 2
  | _, .zero | _, .succ .zero => by simp [liftEnv2, Expr.size]
  | _, .succ (.succ w) => by simp only [liftEnv2, exprWk1_size]; exact hEnv w

private theorem liftEnvFst_size_le {S : Sig} {O : Ops S} {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (liftEnvFst (rStTy := rStTy) envMap v).size ≤ 2
  | _, .zero => by simp [liftEnvFst, Expr.size]
  | _, .succ w => by simp only [liftEnvFst, exprWk1_size]; exact hEnv w

private theorem liftEnvFold_size_le {S : Sig} {O : Ops S} {a b rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), (liftEnvFold (rStTy := rStTy) envMap v).size ≤ 2
  | _, .zero | _, .succ .zero => by simp [liftEnvFold, Expr.size]
  | _, .succ (.succ w) => by simp only [liftEnvFold, exprWk1_size]; exact hEnv w

private theorem liftEnvPred2_size_le {S : Sig} {O : Ops S} {a x : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (liftEnvPred2 (x := x) envMap v).size ≤ 2
  | _, .zero => by simp [liftEnvPred2, Expr.size]
  | _, .succ w => by simp only [liftEnvPred2, exprWk1_size]; exact hEnv w

private theorem liftEnvMk3_size_le {S : Sig} {O : Ops S} {a y x : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (liftEnvMk3 (y := y) (x := x) envMap v).size ≤ 2
  | _, .zero => by simp [liftEnvMk3, Expr.size]
  | _, .succ w => by simp only [liftEnvMk3, exprWk1_size]; exact hEnv w

private theorem substExpr_size_le {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2)
    {t : Ty S} (e : Expr O Γ t) :
    (substExpr envMap e).size ≤ 2 * e.size := by
  induction e generalizing Δ with
  | var v => have := hEnv v; simp only [substExpr, Expr.size]; omega
  | unit | bool _ | nat _ | none | nil => simp only [substExpr, Expr.size]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
    have := ih1 hEnv; have := ih2 hEnv; simp only [substExpr, Expr.size]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih | op _ _ ih =>
    have := ih hEnv; simp only [substExpr, Expr.size]; omega
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    have := ihc hEnv; have := iha hEnv; have := ihb hEnv; simp only [substExpr, Expr.size]; omega
  | caseOpt _ _ _ ihe ihn ihs =>
    have := ihe hEnv; have := ihn hEnv; have := ihs (liftEnv1_size_le hEnv)
    simp only [substExpr, Expr.size]; omega
  | caseSum _ _ _ ihe ihl ihr =>
    have := ihe hEnv; have := ihl (liftEnv1_size_le hEnv); have := ihr (liftEnv1_size_le hEnv)
    simp only [substExpr, Expr.size]; omega
  | letE _ _ ihe ihb | findB _ _ _ ihe ihb | anyB _ _ _ ihe ihb | mapB _ _ _ ihe ihb =>
    have := ihe hEnv; have := ihb (liftEnv1_size_le hEnv); simp only [substExpr, Expr.size]; omega
  | foldrB _ _ _ _ ihl ihz ihf =>
    have := ihl hEnv; have := ihz hEnv; have := ihf (liftEnv2_size_le hEnv)
    simp only [substExpr, Expr.size]; omega

@[simp] private theorem callBinaryComp_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {a b c : Ty S} {Δ : List (Ty S)} (m : Comp O I [a, b] c) :
    (callBinaryComp (Δ := Δ) m).size = m.size + 8 := by
  simp only [callBinaryComp, Comp.size, Comp.renameM_size, Expr.size]; omega

@[simp] private theorem liftFsExpr_size {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e).size = e.size := by
  induction e with
  | op o a ih =>
    change (liftFsExpr a).size + (atomicFsOps ℓ Pt C encT).opSize o + 1 =
      a.size + (atomicFsOps ℓ Pt C encT).opSize o + 1
    rw [ih]
  | _ => simp only [liftFsExpr, Expr.size, *]

@[simp] private theorem liftBaseSamp_size {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ
      ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s)) :
    (liftBaseSamp s e).size = e.size + 1 := by
  rcases s with _ | _ | (_ | _ | _) <;> simp [liftBaseSamp, Comp.size]

@[simp] private theorem liftFsCoinComp_size {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) :
    (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c).size = c.size := by
  induction c with | query g _ => exact nomatch g | _ => simp [liftFsCoinComp, Comp.size, *]

@[simp] private theorem liftFsSlotComp_size {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c).size = c.size := by
  induction c <;> simp [liftFsSlotComp, Comp.size, *]

private theorem liftNoQuerySlotComp_none_size_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    (liftNoQuerySlotComp (Dh := Dh) (encPt := encPt) (lam := lam) .none .none c).size ≤ c.size := by
  induction c with
  | query g e =>
    have := one_le_exprSize e
    cases g <;> (simp only [liftNoQuerySlotComp, Comp.size, Expr.renameM_size, Expr.size]; omega)
  | _ => simp only [liftNoQuerySlotComp, Comp.size, liftFsExpr_size, liftBaseSamp_size]; omega

private theorem compilePureExpr_sizeW_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (opS : O₁.Op → ℕ) (hOp : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    (compilePureExpr M e).size ≤ exprSizeW opS e := by
  induction e with
  | op o _ _ =>
    have := hOp o
    simp only [compilePureExpr, Expr.size, Expr.wkTop1, Expr.renameM_size, exprSizeW]; omega
  | _ => simp only [compilePureExpr, Expr.size, exprSizeW]; omega

private theorem compilePureComp_sizeW_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (opS : O₁.Op → ℕ) (sS : I₁.smp.Samp → ℕ) (qS : I₁.Tag → ℕ)
    (hOp : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    (hSamp : ∀ s, (M.sampMacro s).size + 2 ≤ sS s)
    (hQuery : ∀ g, (M.queryMacro g).size + 2 ≤ qS g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (compilePureComp M c).size ≤ compSizeW opS sS qS c := by
  induction c with
  | ret e | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
    have := compilePureExpr_sizeW_le M opS hOp e
    simp only [compilePureComp, Comp.size, compSizeW]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
    have := compilePureExpr_sizeW_le M opS hOp b
    simp only [compilePureComp, Comp.size, compSizeW]; omega
  | bind _ _ _ _ => simp only [compilePureComp, Comp.size, compSizeW]; omega
  | sample s e =>
    have := compilePureExpr_sizeW_le M opS hOp e; have := hSamp s
    simp only [compilePureComp, Comp.size,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM_size, compSizeW]
    omega
  | query g e =>
    have := compilePureExpr_sizeW_le M opS hOp e; have := hQuery g
    simp only [compilePureComp, Comp.size,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM_size, compSizeW]
    omega
  | consumeFirstM _ l _ mk _ =>
    have := compilePureExpr_sizeW_le M opS hOp l; have := compilePureExpr_sizeW_le M opS hOp mk
    simp only [compilePureComp, Comp.size, compSizeW]; omega
  | foldM _ l z _ _ =>
    have := compilePureExpr_sizeW_le M opS hOp l; have := compilePureExpr_sizeW_le M opS hOp z
    simp only [compilePureComp, Comp.size, compSizeW]; omega

private def compQuerySum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query g _ => qW g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compQuerySum qW c + compQuerySum qW k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQuerySum qW b

@[simp] private theorem compQuerySum_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) :
    compQuerySum qW (c.renameM ξ) = compQuerySum qW c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compQuerySum, *]

@[simp] private theorem compQuerySum_liftFsSlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} (qW : OTCCATag → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    compQuerySum qW (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) =
      compQuerySum qW c := by
  induction c <;> simp [liftFsSlotComp, compQuerySum, *]

private theorem compQuerySum_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (qW₁ : I₁.Tag → ℕ) (qW₂ : I₂.Tag → ℕ)
    (hSamp : ∀ s, compQuerySum qW₂ (M.sampMacro s) = 0)
    (hQuery : ∀ g, compQuerySum qW₂ (M.queryMacro g) ≤ qW₁ g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compQuerySum qW₂ (compilePureComp M c) ≤ compQuerySum qW₁ c := by
  induction c with
  | sample s _ =>
    simp only [compilePureComp, compQuerySum,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, compQuerySum_renameM, hSamp s]
    omega
  | query g _ =>
    have := hQuery g
    simp only [compilePureComp, compQuerySum,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, compQuerySum_renameM]
    omega
  | _ => simp only [compilePureComp, compQuerySum]; omega

@[simp] private theorem compListMNodes_liftFsSlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    compListMNodes (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) =
      compListMNodes c := by
  induction c <;> simp [liftFsSlotComp, compListMNodes, *]

private theorem compListMNodes_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (hSamp : ∀ s, compListMNodes (M.sampMacro s) = 0)
    (hQuery : ∀ g, compListMNodes (M.queryMacro g) = 0)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compListMNodes (compilePureComp M c) ≤ compListMNodes c := by
  induction c with
  | sample s _ =>
    simp only [compilePureComp, compListMNodes,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, compListMNodes_renameM, hSamp s]
    omega
  | query g _ =>
    simp only [compilePureComp, compListMNodes,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, compListMNodes_renameM, hQuery g]
    omega
  | _ => simp only [compilePureComp, compListMNodes]; omega

private theorem substNoQueryComp_size_le {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), (mapSamp s e).size ≤ e.size + 2)
    {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2)
    (c : Comp O I₁ Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    (substNoQueryComp mapSamp envMap c hc).size ≤ 4 * c.size := by
  induction c generalizing Δ with
  | ret e => have := substExpr_size_le hEnv e; simp only [substNoQueryComp, Comp.size]; omega
  | bind _ _ ihc ihk =>
    have := ihc hEnv (by simp [Comp.queries] at hc; omega)
    have := ihk (liftEnv1_size_le hEnv) (by simp [Comp.queries] at hc; omega)
    simp only [substNoQueryComp, Comp.size]; omega
  | ite b _ _ ihc ihd =>
    have := substExpr_size_le hEnv b
    have := ihc hEnv (by simp [Comp.queries] at hc; omega)
    have := ihd hEnv (by simp [Comp.queries] at hc; omega)
    simp only [substNoQueryComp, Comp.size]; omega
  | caseOpt e _ _ ihn ihs =>
    have := substExpr_size_le hEnv e
    have := ihn hEnv (by simp [Comp.queries] at hc; omega)
    have := ihs (liftEnv1_size_le hEnv) (by simp [Comp.queries] at hc; omega)
    simp only [substNoQueryComp, Comp.size]; omega
  | caseSum e _ _ ihl ihr =>
    have := substExpr_size_le hEnv e
    have := ihl (liftEnv1_size_le hEnv) (by simp [Comp.queries] at hc; omega)
    have := ihr (liftEnv1_size_le hEnv) (by simp [Comp.queries] at hc; omega)
    simp only [substNoQueryComp, Comp.size]; omega
  | sample s e =>
    have := substExpr_size_le hEnv e; have := one_le_exprSize e; have := hSamp s (substExpr envMap e)
    simp only [substNoQueryComp, Comp.size]; omega
  | query _ _ => exfalso; simp [Comp.queries] at hc
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    have := substExpr_size_le hEnv e
    cases n with
    | zero => simp only [substNoQueryComp, Comp.size, Expr.size]; omega
    | succ _ =>
      have := ih (liftEnv1_size_le hEnv) (by simp [Comp.queries] at hc; omega)
      simp only [substNoQueryComp, Comp.size]; omega
  | foldM K l z _ ih =>
    have := substExpr_size_le hEnv l; have := substExpr_size_le hEnv z
    cases K with
    | zero => simp only [substNoQueryComp, Comp.size, Expr.size]; omega
    | succ _ =>
      have := ih (liftEnv2_size_le hEnv) (by simp [Comp.queries] at hc; omega)
      simp only [substNoQueryComp, Comp.size]; omega
  | consumeFirstM K l _ mk ih =>
    have := substExpr_size_le hEnv l; have := substExpr_size_le (liftEnv1_size_le hEnv) mk
    cases K with
    | zero => simp only [substNoQueryComp, Comp.size, Expr.size]; omega
    | succ _ =>
      have := ih (liftEnv1_size_le hEnv) (by simp [Comp.queries] at hc; omega)
      simp only [substNoQueryComp, Comp.size]; omega

private theorem compQuerySum_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (qW₁ : I₁.Tag → ℕ) (qW₂ : I₂.Tag → ℕ)
    (hSamp : ∀ s, compQuerySum qW₂ (M.sampMacro s) = 0)
    (hQuery : ∀ g, compQuerySum qW₂ (M.queryMacro g) ≤ qW₁ g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compQuerySum qW₂ (compilePureAuxComp M c) ≤ compQuerySum qW₁ c := by
  induction c with
  | sample s _ =>
    simp only [compilePureAuxComp, compQuerySum,
      Computational.Proofs.ReductionDsl.MacroLift.callMacroAux, compQuerySum_renameM, hSamp s]
    omega
  | query g _ =>
    have := hQuery g
    simp only [compilePureAuxComp, compQuerySum,
      Computational.Proofs.ReductionDsl.MacroLift.callMacroAux, compQuerySum_renameM]
    omega
  | _ => simp only [compilePureAuxComp, compQuerySum]; omega

private theorem compQuerySum_const {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compQuerySum (fun _ => w) c = w * compQueryCount c := by
  induction c with
  | query _ _ => simp only [compQuerySum, compQueryCount, Nat.mul_one]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compQuerySum, compQueryCount, ih1, ih2, Nat.left_distrib]
  | iter _ _ _ ih | foldM _ _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih => simp only [compQuerySum, compQueryCount, ih]
  | ret _ | sample _ _ => simp only [compQuerySum, compQueryCount, Nat.mul_zero]

private theorem compSizeW_ten_add_queryCount {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opS : O.Op → ℕ) (sS : I.smp.Samp → ℕ) (qS : I.Tag → ℕ) (q₀ : ℕ)
    (hQ : ∀ g, q₀ + 10 ≤ qS g) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSizeW opS sS (fun _ => 10) c + q₀ * compQueryCount c ≤ compSizeW opS sS qS c := by
  induction c with
  | query g _ => have := hQ g; simp only [compSizeW, compQueryCount, Nat.mul_one]; omega
  | bind _ _ _ _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ =>
    simp only [compSizeW, compQueryCount, Nat.left_distrib]; omega
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => simp only [compSizeW, compQueryCount]; omega
  | ret _ | sample _ _ => simp only [compSizeW, compQueryCount, Nat.mul_zero]; omega

private theorem substQueryComp_size_le_5 {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (qW : I₁.Tag → ℕ)
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), (mapSamp s e).size ≤ e.size + 1)
    (hQuery : ∀ g, (qImpl g).size + 6 ≤ qW g)
    {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).size ≤ 2) (rExpr : Expr O Δ rStTy) (hR : rExpr.size ≤ 3)
    (c : Comp O I₁ Γ t) :
    (substQueryComp mapSamp qImpl envMap rExpr c).size ≤
      5 * c.size + 100 * compListMNodes c + compQuerySum qW c := by
  have hSamp2 : ∀ s {Δ} (e : Expr O Δ _), (mapSamp s e).size ≤ e.size + 2 :=
    fun s {_} e => (hSamp s e).trans (Nat.le_succ _)
  induction c generalizing Δ with
  | ret e =>
    have := substExpr_size_le hEnv e; have := one_le_exprSize e
    simp only [substQueryComp, Comp.size, Expr.size, compListMNodes, compQuerySum]; omega
  | bind _ _ ihc ihk =>
    have := ihc hEnv rExpr hR
    have := ihk (liftEnvFst_size_le hEnv) (.snd (.var .zero)) (by dsimp only [Expr.size]; omega)
    simp only [substQueryComp, Comp.size, compListMNodes, compQuerySum]; omega
  | ite b _ _ ihc ihd =>
    have := substExpr_size_le hEnv b; have := ihc hEnv rExpr hR; have := ihd hEnv rExpr hR
    simp only [substQueryComp, Comp.size, compListMNodes, compQuerySum]; omega
  | caseOpt e _ _ ihn ihs =>
    have := substExpr_size_le hEnv e; have := ihn hEnv rExpr hR
    have := ihs (liftEnv1_size_le hEnv) (exprWk1 rExpr) ((exprWk1_size rExpr).trans_le hR)
    simp only [substQueryComp, Comp.size, compListMNodes, compQuerySum]; omega
  | caseSum e _ _ ihl ihr =>
    have := substExpr_size_le hEnv e
    have := ihl (liftEnv1_size_le hEnv) (exprWk1 rExpr) ((exprWk1_size rExpr).trans_le hR)
    have := ihr (liftEnv1_size_le hEnv) (exprWk1 rExpr) ((exprWk1_size rExpr).trans_le hR)
    simp only [substQueryComp, Comp.size, compListMNodes, compQuerySum]; omega
  | sample s e =>
    have := substExpr_size_le hEnv e; have := one_le_exprSize e; have := hSamp s (substExpr envMap e)
    simp only [substQueryComp, Comp.size, Expr.size, exprWk1_size, compListMNodes, compQuerySum]
    omega
  | query g e =>
    have := substExpr_size_le hEnv e; have := one_le_exprSize e; have := hQuery g
    simp only [substQueryComp, Comp.size, Expr.size, callBinaryComp_size, compListMNodes,
      compQuerySum]
    omega
  | iter _ e _ ihb =>
    have := substExpr_size_le hEnv e
    have := ihb (liftEnvFst_size_le hEnv) (.snd (.var .zero)) (by dsimp only [Expr.size]; omega)
    simp only [substQueryComp, Comp.size, Expr.size, compListMNodes, compQuerySum]; omega
  | foldM _ l z _ ihf =>
    have := substExpr_size_le hEnv l; have := substExpr_size_le hEnv z
    have := ihf (liftEnvFold_size_le hEnv) (.snd (.var (.succ .zero)))
      (by dsimp only [Expr.size]; omega)
    simp only [substQueryComp, Comp.size, Expr.size, compListMNodes, compQuerySum]; omega
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    cases K with
    | zero => simp only [substQueryComp, Comp.size, Expr.size, compListMNodes, compQuerySum]; omega
    | succ _ =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · have hn := substNoQueryComp_size_le mapSamp hSamp2 hEnv _ hc0
        simp only [Comp.size, Expr.size, exprWk1_size, compListMNodes, compQuerySum] at hn ⊢; omega
      · have := substExpr_size_le hEnv l
        simp only [Comp.size, Expr.size, compListMNodes, compQuerySum]
        generalize hsq : (substQueryComp mapSamp qImpl _ _ p).size = sq
        have : sq ≤ 5 * p.size + 100 * compListMNodes p + compQuerySum qW p := by
          rw [← hsq]; exact ihp (liftEnvPred2_size_le hEnv) _ (by simp only [Expr.size]; omega)
        omega
  | consumeFirstM K l p mk ihp =>
    cases K with
    | zero => simp only [substQueryComp, Comp.size, Expr.size, compListMNodes, compQuerySum]; omega
    | succ _ =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · have hn := substNoQueryComp_size_le mapSamp hSamp2 hEnv _ hc0
        simp only [Comp.size, Expr.size, exprWk1_size, compListMNodes, compQuerySum] at hn ⊢; omega
      · have := substExpr_size_le hEnv l
        simp only [Comp.size, Expr.size, compListMNodes, compQuerySum]
        generalize hsmk : (substExpr _ mk).size = smk
        have : smk ≤ 2 * mk.size := by
          rw [← hsmk]; exact substExpr_size_le (liftEnvMk3_size_le hEnv) mk
        generalize hsq : (substQueryComp mapSamp qImpl _ _ p).size = sq
        have : sq ≤ 5 * p.size + 100 * compListMNodes p + compQuerySum qW p := by
          rw [← hsq]; exact ihp (liftEnvPred2_size_le hEnv) _ (by simp only [Expr.size]; omega)
        omega

private theorem substQueryRed_compilePureAuxRed_size_le_6
    {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι₁ ι₂ κ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {G : OracleSpec κ}
    {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₁} {I₃ : Iface S₂ T₂}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT rStTy : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters
      M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    (rInit : Expr O₂ [rIn₂] rStTy) (hrInit : rInit.size ≤ 9)
    (mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty S₂)},
      Expr O₂ Δ (I₂.smp.sDom s) → Comp O₂ I₃ Δ (I₂.smp.sTy s))
    (qImpl : (g : I₂.Tag) → Comp O₂ I₃ [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy))
    (opS : O₁.Op → ℕ) (sS : I₁.smp.Samp → ℕ) (qS : I₁.Tag → ℕ) (q₀ Q_max : ℕ)
    (hOp : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    (hSamp : ∀ s, (M.sampMacro s).size + 2 ≤ sS s)
    (hQuery0 : ∀ g, (M.queryMacro g).size + 2 ≤ 10)
    (hMapSamp : ∀ s {Δ} (e : Expr O₂ Δ _), (mapSamp s e).size ≤ e.size + 1)
    (hQImpl : ∀ g, (qImpl g).size + 6 ≤ Q_max)
    (hSampQ : ∀ s, compQuerySum (fun _ => Q_max) (M.sampMacro s) = 0)
    (hQueryQ : ∀ g, compQuerySum (fun _ => Q_max) (M.queryMacro g) ≤ Q_max)
    (hSampL : ∀ s, compListMNodes (M.sampMacro s) = 0)
    (hQueryL : ∀ g, compListMNodes (M.queryMacro g) = 0)
    (hqS : ∀ g, q₀ + 10 ≤ qS g) (hQMax : Q_max ≤ 5 * q₀ + 101000)
    (hAd : A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size ≤ 340) :
    (substQueryRed rInit mapSamp qImpl (compilePureAuxRed M A R)).size ≤
      5 * (compSizeW opS sS qS R.init + compSizeW opS sS qS R.handle +
        compSizeW opS sS qS R.finish + 400) + 200 +
      100 * (compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish) +
      101000 * (compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish) := by
  let R' := compilePureAuxRed M A R
  have hEnv1 : ∀ ⦃u⦄ (v : Var [rIn₂] u), (envId1 (O := O₂) v).size ≤ 2
    | _, .zero => by simp only [envId1, Expr.size]; omega
  have hEnv2 : ∀ {a b : Ty S₂} ⦃u⦄ (v : Var [a, b] u),
      (envFst2 (O := O₂) (r := rStTy) v).size ≤ 2
    | _, _, _, .zero | _, _, _, .succ .zero => by simp only [envFst2, Expr.size]; omega
  have hi : (substQueryComp mapSamp qImpl envId1 rInit R'.init).size ≤
      5 * R'.init.size + 100 * compListMNodes R'.init + compQuerySum (fun _ => Q_max) R'.init := by
    dsimp only [R', compilePureAuxRed]
    generalize Comp.bind (.ret (.snd (.var .zero))) _ = k_init
    have := one_le_exprSize A.splitIn; have := substExpr_size_le hEnv1 A.splitIn
    have := substQueryComp_size_le_5 mapSamp qImpl (fun _ => Q_max) hMapSamp hQImpl
      (liftEnvFst_size_le hEnv1) (.snd (.var .zero)) (by dsimp only [Expr.size]; omega) k_init
    simp only [substQueryComp, Comp.size, Expr.size, compListMNodes, compQuerySum]; omega
  have hh := substQueryComp_size_le_5 mapSamp qImpl (fun _ => Q_max) hMapSamp hQImpl hEnv2
    (.snd (.var .zero)) (by dsimp only [Expr.size]; omega) R'.handle
  have hf := substQueryComp_size_le_5 mapSamp qImpl (fun _ => Q_max) hMapSamp hQImpl hEnv2
    (.snd (.var .zero)) (by dsimp only [Expr.size]; omega) R'.finish
  have hRsize := compilePureAuxRed_size_le M A R opS sS (fun _ => 10) hOp hSamp hQuery0
  have hRsum : R'.init.size + R'.handle.size + R'.finish.size = R'.size := rfl
  have hLi : compListMNodes R'.init ≤ compListMNodes R.init := by
    dsimp [R', compilePureAuxRed, Comp.wkTop2]; simp only [compListMNodes_renameM, zero_add]
    exact compListMNodes_compilePureAuxComp_le M hSampL hQueryL R.init
  have hLh : compListMNodes R'.handle ≤ compListMNodes R.handle := by
    dsimp [R', compilePureAuxRed, Comp.wkTop3]; simp only [compListMNodes_renameM, zero_add]
    exact compListMNodes_compilePureAuxComp_le M hSampL hQueryL R.handle
  have hLf : compListMNodes R'.finish ≤ compListMNodes R.finish := by
    dsimp [R', compilePureAuxRed, Comp.wkTop3]; simp only [compListMNodes_renameM, zero_add]
    exact compListMNodes_compilePureAuxComp_le M hSampL hQueryL R.finish
  have hQi : compQuerySum (fun _ => Q_max) R'.init ≤ Q_max * compQueryCount R.init := by
    dsimp [R', compilePureAuxRed, Comp.wkTop2]
    simp only [compQuerySum, compQuerySum_renameM, zero_add, add_zero]
    exact (compQuerySum_compilePureAuxComp_le M (fun _ => Q_max) (fun _ => Q_max)
      hSampQ hQueryQ R.init).trans_eq (compQuerySum_const Q_max R.init)
  have hQh : compQuerySum (fun _ => Q_max) R'.handle ≤ Q_max * compQueryCount R.handle := by
    dsimp [R', compilePureAuxRed, Comp.wkTop3]
    simp only [compQuerySum, compQuerySum_renameM, zero_add, add_zero]
    exact (compQuerySum_compilePureAuxComp_le M (fun _ => Q_max) (fun _ => Q_max)
      hSampQ hQueryQ R.handle).trans_eq (compQuerySum_const Q_max R.handle)
  have hQf : compQuerySum (fun _ => Q_max) R'.finish ≤ Q_max * compQueryCount R.finish := by
    dsimp [R', compilePureAuxRed, Comp.wkTop3]
    simp only [compQuerySum, compQuerySum_renameM, zero_add, add_zero]
    exact (compQuerySum_compilePureAuxComp_le M (fun _ => Q_max) (fun _ => Q_max)
      hSampQ hQueryQ R.finish).trans_eq (compQuerySum_const Q_max R.finish)
  have hBi := compSizeW_ten_add_queryCount opS sS qS q₀ hqS R.init
  have hBh := compSizeW_ten_add_queryCount opS sS qS q₀ hqS R.handle
  have hBf := compSizeW_ten_add_queryCount opS sS qS q₀ hqS R.finish
  have hQsum : Q_max * compQueryCount R.init + Q_max * compQueryCount R.handle +
      Q_max * compQueryCount R.finish ≤
      5 * (q₀ * compQueryCount R.init + q₀ * compQueryCount R.handle +
        q₀ * compQueryCount R.finish) +
      101000 * (compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish) := by
    calc Q_max * compQueryCount R.init + Q_max * compQueryCount R.handle +
          Q_max * compQueryCount R.finish
      _ = Q_max * (compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish) := by
          ring
      _ ≤ (5 * q₀ + 101000) *
          (compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish) :=
          Nat.mul_le_mul_right _ hQMax
      _ = 5 * (q₀ * compQueryCount R.init + q₀ * compQueryCount R.handle +
            q₀ * compQueryCount R.finish) +
          101000 * (compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish) := by
          ring
  generalize q₀ * compQueryCount R.init = qci at hBi hQsum
  generalize q₀ * compQueryCount R.handle = qch at hBh hQsum
  generalize q₀ * compQueryCount R.finish = qcf at hBf hQsum
  generalize Q_max * compQueryCount R.init = qmi at hQi hQsum
  generalize Q_max * compQueryCount R.handle = qmh at hQh hQsum
  generalize Q_max * compQueryCount R.finish = qmf at hQf hQsum
  dsimp only [R'] at hi hh hf hRsum hLi hLh hLf hQi hQh hQf
  dsimp only [CostedReduction.size, substQueryRed]
  simp only [Comp.size, Expr.size]; omega

section ConcreteRouterSize

open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_mul_le)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (hybOpMacro_size_le swOpMacro_size_le
  prgSampMacro_size_le multiSampMacro_size_le multiQueryMacro_size_le
  slotSwSampMacro_size_le slotSwQueryMacro_size_le lPubOfExpr_size)
open _root_.CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  appendKcE callC callE chainFromBody chainFromC challengeBody challsContainsBody challsContainsE
  corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody
  findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin initHSE injectBody
  isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE prependNewSkippedBody prgGenE recAd
  recCt recIdx recMatchesE recMsg receiveBody removeFromTransitBody removeFromTransitE revealBody
  senderKeyBody skippedContainsE skippedRemoveBody skippedRemoveE stTy transmitBody withKcE
  withSkippedE)

private abbrev HybSize {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (qW : I.Tag → ℕ) (c : Comp O I Γ t) (U Q : ℕ) : Prop :=
  compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) c ≤ U ∧
    compListMNodes c = 0 ∧ compQuerySum qW c ≤ Q

private theorem bits_router_params {j qep qR B0 : ℕ} (la stage : Bool)
    (hj : j ≤ (qep + 2) * B0 + B0 * B0) (hqR : qR ≤ B0) :
    let P := qep + qR + B0 + 1
    let N := authHopCutoff maxForwardJumps qR la
    let qSim := 2 * qR + 4
    let jPosR := if stage then N else 0
    bits N ≤ bits P + 16 ∧ bits qSim ≤ bits P + 3 ∧
      bits jPosR ≤ bits P + 16 ∧ bits j ≤ 2 * bits P + 2 := by
  intro P N qSim jPosR
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN_le : N ≤ P * 25003 := by
    have : N ≤ P + 25002 := by dsimp [N, authHopCutoff, P]; rw [hmfj]; split_ifs <;> omega
    have : 1 ≤ P := by dsimp [P]; omega
    nlinarith
  have hbN : bits N ≤ bits P + 16 := by
    have h15 : bits 25003 = 15 := by decide
    have := (bits_mono hN_le).trans (bits_mul_le P 25003); omega
  have hbqSim : bits qSim ≤ bits P + 3 := by
    have h6 : bits 6 = 3 := by decide
    have := (bits_mono (show qSim ≤ P * 6 by dsimp [qSim, P]; omega)).trans (bits_mul_le P 6)
    omega
  have hbjPos : bits jPosR ≤ bits P + 16 := by
    dsimp [jPosR]; split_ifs
    · exact hbN
    · have : bits 0 = 1 := rfl; omega
  have hbj : bits j ≤ 2 * bits P + 2 := by
    have h2 : bits 2 = 2 := by decide
    have := (bits_mono (show j ≤ 2 * (P * P) by dsimp [P]; nlinarith)).trans (bits_mul_le 2 (P * P))
    have := bits_mul_le P P; omega
  exact ⟨hbN, hbqSim, hbjPos, hbj⟩

private theorem slotOtccaImpl_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (nf : Bool) {qSim P : ℕ} (hqS : bits qSim ≤ bits P + 3) (g : OTCCATag) :
    (slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim g).size ≤ 9500 + 2 * bits P := by
  have hLift : ∀ {Γ t} (c : Comp _ _ Γ t),
      compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) c ≤ 9450 + 2 * bits P →
      (liftNoQuerySlotComp (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c)).size ≤
          9450 + 2 * bits P := fun c hc =>
    (liftNoQuerySlotComp_none_size_le _).trans
      ((compilePureComp_sizeW_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
        (fun _ => 650) (fun _ => 650) (fun _ => 650) (swOpMacro_size_le C ℓ encT idOf)
        (slotSwSampMacro_size_le C ℓ encT idOf hℓ) (slotSwQueryMacro_size_le C ℓ encT idOf) c).trans
        hc)
  cases g with
  | enc =>
    dsimp only [slotOtccaImpl]; simp only [Comp.size, Expr.size]; erw [Comp.renameM_size]
    have h1 := hLift
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := []) C
        clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim) (by
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC,
        CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
        CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE]
      unfold_hyb_vars; dsimp only [compSizeW, exprSizeW]; omega)
    omega
  | dec =>
    dsimp only [slotOtccaImpl]; simp only [Comp.size, Expr.size]; erw [Comp.renameM_size]
    have h1 := hLift
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := []) C
        clampedProtoSignalCodec ℓ encT idOf 1 1 nf false qSim) (by
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE,
        CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
        CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
        CryptoGames.Ratchet.LibsignalInst.Costed.decKE]
      unfold_hyb_vars
      cases nf <;> (simp only [Bool.false_eq_true, ite_true, ite_false]; dsimp only [compSizeW, exprSizeW]; omega))
    omega

private theorem genUpToC_sizeW_q_le {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {jPos P : ℕ} (hj : bits jPos ≤ bits P + 16)
    (qW : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ)
    (i : Expr _ Γ .nat) (s : Expr _ Γ stTy) :
    HybSize qW
      (genUpToC (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 maxForwardJumps jPos i s)
      (exprSizeW (fun _ => 650) i + exprSizeW (fun _ => 650) s + 8500 + 2 * bits P) 0 := by
  have hb1 : bits 1 = 1 := rfl; have hb25001 : bits 25001 = 15 := by decide
  have hmfj : maxForwardJumps = 25000 := rfl
  have hstep : ∀ {Δ}, HybSize qW
      (genStepKcBody (I₀ := I₀) (Γ := Δ)
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1) 6000 0 := by
    intro Δ; dsimp only [HybSize, genStepKcBody, appendKcE, prgGenE]; unfold_hyb_vars
    dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
    simp only [Nat.reduceAdd, hb1]; exact ⟨by omega, trivial, Nat.zero_le _⟩
  dsimp only [HybSize, genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
  generalize hbs : genStepKcBody (I₀ := I₀)
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (Γ := _) = bs
  have ⟨hs1, hs2, hs3⟩ : HybSize qW bs 6000 0 := by rw [← hbs]; exact hstep
  unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
  simp only [hmfj, Nat.reduceAdd, hb25001, hs2]
  generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) bs = sbs at hs1 ⊢
  exact ⟨by omega, trivial, by omega⟩

private theorem receiveBody_sizeW_q_le {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {jPos mSlot P Q₀ : ℕ} (hj : bits jPos ≤ bits P + 16) (hm : bits mSlot ≤ bits P + 16)
    (la : Bool) (qW : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _))
    (hDec : optPred specialDec (fun f => ∀ {Δ} (x : Expr _ Δ _),
      HybSize qW (f x) (exprSizeW (fun _ => 650) x + 700) Q₀)) :
    HybSize qW
      (receiveBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 maxForwardJumps jPos mSlot la specialDec (Γ := Γ)) (16500 + 6 * bits P) (2 * Q₀) := by
  have hmfj : maxForwardJumps = 25000 := rfl; have hb0 : bits 0 = 1 := rfl
  have hb1 : bits 1 = 1 := rfl; have hb25000 : bits 25000 = 15 := by decide
  have hdecB : ∀ {Δ}, HybSize qW
      (decIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec
        (Γ := Δ)) (2000 + 2 * bits P) Q₀ := by
    intro Δ
    dsimp only [HybSize, decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
      aeadDecE, callE]
    cases specialDec with
    | none =>
      unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
      simp only [hb0, hb1]; exact ⟨by omega, by simp, by omega⟩
    | some sD =>
      have ⟨hs1, hs2, hs3⟩ := hDec (Δ := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (CryptoGames.FSAEAD.Costed.bt .ct)))) hsTy :: Δ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
          (.snd (.snd (.snd (.fst .v0)))))
      dsimp only [Expr.v0, exprSizeW] at hs1 hs2 hs3
      unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
      simp only [hb0, hb1, hs2]
      generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) (sD _) = sdx at hs1 ⊢
      generalize compQuerySum qW (sD _) = sdq at hs3 ⊢
      exact ⟨by omega, by simp, by omega⟩
  dsimp only [HybSize, receiveBody, skippedContainsE, skippedRemoveE, skippedRemoveBody,
    withSkippedE, isCompromisedE, isCompromisedBody, prependNewSkippedBody,
    orE, hsLastSent, hsCorrAt, hsRecvIdx, hsSkipped, callE, callC]
  generalize hgc : genUpToC (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 maxForwardJumps jPos _ _ = gc
  have ⟨hg1, hg2, hg3⟩ : HybSize qW gc (8520 + 2 * bits P) 0 := by
    rw [← hgc]
    refine And.imp_left (fun u1 => ?_) (genUpToC_sizeW_q_le (I₀ := I₀) C ℓ encT idOf hj qW _ _)
    unfold_hyb_vars; dsimp only [Expr.v0, exprSizeW] at u1; omega
  unfold_hyb_vars; dsimp only [Expr.v0, compSizeW, exprSizeW, compListMNodes, compQuerySum]
  generalize hd1 : decIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec
    (Γ := stTy :: _) = d1
  have ⟨hd1s, hd1l, hd1q⟩ : HybSize qW d1 (2000 + 2 * bits P) Q₀ := by rw [← hd1]; exact hdecB
  generalize hd2 : decIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec
    (Γ := _) = d2
  have ⟨hd2s, hd2l, hd2q⟩ : HybSize qW d2 (2000 + 2 * bits P) Q₀ := by rw [← hd2]; exact hdecB
  simp only [hmfj, hb1, hb25000, Nat.reduceAdd, hg2, hd1l, hd2l]
  generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) gc = sgc at hg1 ⊢
  generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) d1 = sd1 at hd1s ⊢
  generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) d2 = sd2 at hd2s ⊢
  generalize compQuerySum qW gc = qgc at hg3 ⊢
  generalize compQuerySum qW d1 = qd1 at hd1q ⊢
  generalize compQuerySum qW d2 = qd2 at hd2q ⊢
  exact ⟨by omega, by simp, by omega⟩

private theorem encIdxBody_sizeW_q_le {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Δ}
    {mSlot P Q₀ : ℕ} (hm : bits mSlot ≤ bits P + 16)
    (qW : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ)
    (sampleIdeal : ∀ {Δ'}, Expr _ Δ' _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ' _)
    (specialEnc : Option (∀ {Δ'}, Expr _ Δ' _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ' _))
    (hId : ∀ {Δ'} (ia : Expr _ Δ' _),
      HybSize qW (sampleIdeal ia) (exprSizeW (fun _ => 650) ia + 700) 0)
    (hEnc : optPred specialEnc (fun f => ∀ {Δ'} (x : Expr _ Δ' _),
      HybSize qW (f x) (2 * exprSizeW (fun _ => 650) x + 1400) Q₀)) :
    HybSize qW
      (encIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sampleIdeal
        specialEnc (Γ := Δ)) (3700 + 2 * bits P) Q₀ := by
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl
  let Δ0 : List (Ty (HSigR Pt ℓ)) :=
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ
  have ⟨hi1, hi2, hi3⟩ := hId (Δ' := Δ0) (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  dsimp only [Δ0, HybSize, encIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
    aeadEncE, callE, Expr.v0, exprSizeW] at hi1 hi2 hi3 ⊢
  cases specialEnc with
  | none =>
    unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
    simp only [hb0, hb1, hi2]
    generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) (sampleIdeal _) = idx at hi1 ⊢
    generalize compQuerySum qW (sampleIdeal _) = qid at hi3 ⊢
    exact ⟨by omega, trivial, by omega⟩
  | some sE =>
    have ⟨hs1, hs2, hs3⟩ := hEnc (Δ' := Δ0)
      (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
    dsimp only [Δ0, Expr.v0, exprSizeW] at hs1 hs2 hs3
    unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
    simp only [hb0, hb1, hi2, hs2]
    generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) (sampleIdeal _) = idx at hi1 ⊢
    generalize compQuerySum qW (sampleIdeal _) = qid at hi3 ⊢
    generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) (sE _) = sex at hs1 ⊢
    generalize compQuerySum qW (sE _) = seq at hs3 ⊢
    exact ⟨by omega, trivial, by omega⟩

private theorem transmitOrChallenge_sizeW_q_le {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {jPos mSlot P Q₀ : ℕ} (hj : bits jPos ≤ bits P + 16) (hm : bits mSlot ≤ bits P + 16)
    (qW : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ)
    (sampleIdeal : ∀ {Δ'}, Expr _ Δ' _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ' _)
    (specialEnc : Option (∀ {Δ'}, Expr _ Δ' _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ' _))
    (hId : ∀ {Δ'} (ia : Expr _ Δ' _),
      HybSize qW (sampleIdeal ia) (exprSizeW (fun _ => 650) ia + 700) 0)
    (hEnc : optPred specialEnc (fun f => ∀ {Δ'} (x : Expr _ Δ' _),
      HybSize qW (f x) (2 * exprSizeW (fun _ => 650) x + 1400) Q₀)) :
    HybSize qW
      (transmitBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 maxForwardJumps jPos mSlot sampleIdeal specialEnc (Γ := Γ))
      (15000 + 5 * bits P) Q₀ ∧
    HybSize qW
      (challengeBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 maxForwardJumps jPos mSlot sampleIdeal specialEnc (Γ := Γ))
      (15000 + 5 * bits P) Q₀ := by
  have hb1 : bits 1 = 1 := rfl
  constructor <;>
    (dsimp only [HybSize, transmitBody, challengeBody, isSomeE, orE, mkHS, hsB, hsLastSent,
       hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT,
       hsCorrKey, hsSkipped, callC];
     generalize hgc : genUpToC (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
       (lChainPRG C.F) 1 1 maxForwardJumps jPos _ _ = gc;
     have ⟨hg1, hg2, hg3⟩ : HybSize qW gc (8520 + 2 * bits P) 0 := by
       rw [← hgc]
       refine And.imp_left (fun u1 => ?_) (genUpToC_sizeW_q_le (I₀ := I₀) C ℓ encT idOf hj qW _ _)
       unfold_hyb_vars; dsimp only [Expr.v0, hsLastSent, exprSizeW] at u1; simp only [hb1] at u1
       omega
     generalize hex : encIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
       (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sampleIdeal
       specialEnc (Γ := _) = ex;
     have ⟨he1, he2, he3⟩ : HybSize qW ex (3700 + 2 * bits P) Q₀ := by
       rw [← hex]; exact encIdxBody_sizeW_q_le C ℓ encT idOf hm qW sampleIdeal specialEnc hId hEnc
     unfold_hyb_vars
     dsimp only [Expr.v0, hsLastSent, compSizeW, exprSizeW, compListMNodes, compQuerySum]
     simp only [hb1, hg2, he2]
     generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) gc = sgc at hg1 ⊢
     generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) ex = sex at he1 ⊢
     generalize compQuerySum qW gc = qgc at hg3 ⊢
     generalize compQuerySum qW ex = qex at he3 ⊢
     exact ⟨by omega, trivial, by omega⟩)

private theorem deliverOrInject_sizeW_q_le {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {qSim jPos mSlot P Q₀ : ℕ} (_hqS : bits qSim ≤ bits P + 3)
    (hj : bits jPos ≤ bits P + 16) (hm : bits mSlot ≤ bits P + 16)
    (la : Bool) (qW : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ)
    (specialDec : Option (∀ {Δ'}, Expr _ Δ' _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ' _))
    (hDec : optPred specialDec (fun f => ∀ {Δ'} (x : Expr _ Δ' _),
      HybSize qW (f x) (exprSizeW (fun _ => 650) x + 700) Q₀)) :
    HybSize qW
      (deliverBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 maxForwardJumps qSim jPos mSlot la specialDec (Γ := Γ))
      (23000 + 10 * bits P) (2 * Q₀) ∧
    HybSize qW
      (injectBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 maxForwardJumps qSim jPos mSlot la specialDec (Γ := Γ))
      (23000 + 10 * bits P) (2 * Q₀) := by
  have hmfj : maxForwardJumps = 25000 := rfl; have hb1 : bits 1 = 1 := rfl
  have hb2 : bits 2 = 2 := rfl; have hb25000 : bits 25000 = 15 := by decide
  constructor <;>
    (dsimp only [HybSize, deliverBody, injectBody, findInTransitE, findInTransitBody,
       anyInTransitE, anyInTransitBody, recMatchesE, challsContainsE, challsContainsBody,
       removeFromTransitE, removeFromTransitBody, isCompromisedE, isCompromisedBody,
       eqAdE, eqME, eqCE, orE, maxNatE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
       hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped,
       recIdx, recAd, recMsg, recCt, callE, callC];
     generalize hrx : receiveBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
       (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la specialDec (Γ := _) = rx;
     have ⟨hr1, hr2, hr3⟩ : HybSize qW rx (16500 + 6 * bits P) (2 * Q₀) := by
       rw [← hrx]; exact receiveBody_sizeW_q_le C ℓ encT idOf hj hm la qW specialDec hDec
     unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, compListMNodes, compQuerySum]
     simp only [hmfj, hb1, hb2, hb25000, Nat.reduceAdd, hr2]
     generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) rx = srx at hr1 ⊢
     generalize compQuerySum qW rx = qrx at hr3 ⊢
     exact ⟨by omega, trivial, by omega⟩)

private theorem initHybSessStExpr_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).size ≤ 250 := by
  have hb0 : bits 0 = 1 := rfl
  dsimp only [initHybSessStExpr]
  refine (liftFsExpr_size (Dh := Dh) (encPt := encPt) (lam := lam) _).trans_le ?_
  refine (compilePureExpr_sizeW_le (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (fun _ => 650) (hybOpMacro_size_le C ℓ encT idOf) _).trans ?_
  dsimp only [initHSE, mkHS, exprSizeW]; simp only [hb0]; omega

private theorem liftSlotHybStep_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (nf : Bool) {qSim P : ℕ} (hqS : bits qSim ≤ bits P + 3)
    {qTy rTy : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim c).size ≤
      5 * c.size + 100 * compListMNodes c + compQuerySum (fun _ => 9506 + 2 * bits P) c + 15 := by
  have hEnv : ∀ ⦃u⦄ (v : Var [qTy, hybSessStTy ℓ Pt] u),
      (envSwapFst2 v :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [qTy, slotSessStTy ℓ Pt] u).size ≤ 2 := by
    intro _ v; rcases v with _ | (_ | v)
    · simp only [envSwapFst2, Expr.size]; omega
    · simp only [envSwapFst2, Expr.size]; omega
    · nomatch v
  have hSub := substQueryComp_size_le_5 (I₁ := slotOtccaTargetIface ℓ Pt)
    (I₂ := fsaeadHeaderIface ℓ Pt) (fun s {_} e => liftBaseSamp s e)
    (slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim) (fun _ => 9506 + 2 * bits P)
    (fun s {_} e => by rw [liftBaseSamp_size])
    (fun g => by have := slotOtccaImpl_size_le ℓ Pt C Dh encPt encT idOf lam hℓ nf hqS g; omega)
    hEnv (.snd (.var (.succ .zero))) (by simp only [Expr.size]; omega)
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  simp only [liftFsSlotComp_size, compListMNodes_liftFsSlotComp,
    compQuerySum_liftFsSlotComp] at hSub
  dsimp only [liftSlotHybStep]; simp only [Comp.size, Expr.size]; omega

private theorem runLazyPubSess_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (lam : Pt) {sTy : Ty (atomicSig ℓ Pt)}
    (mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS chS csS crS dlS ijS) {B_init B_step : ℕ}
    (hInit : mkInit.size ≤ B_init) (htr : trS.size ≤ B_step) (hch : chS.size ≤ B_step)
    (hcs : csS.size ≤ B_step) (hcr : crS.size ≤ B_step) (hdl : dlS.size ≤ B_step)
    (hij : ijS.size ≤ B_step) (g : FSAEADTag) :
    (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).size ≤
      B_init + B_step + 150 := by
  have hpubDl : (lPubOfExpr ℓ Pt C encT
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
      (.snd (.snd (.var .zero)))).size ≤ 43 := by
    have := lPubOfExpr_size C ℓ encT
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)]) (.snd (.snd (.var .zero)))
    dsimp only [Expr.size] at this; omega
  have hpubIj : (lPubOfExpr ℓ Pt C encT
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
      (.snd (.snd (.var .zero)))).size ≤ 43 := by
    have := lPubOfExpr_size C ℓ encT
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)]) (.snd (.snd (.var .zero)))
    dsimp only [Expr.size] at this; omega
  cases g <;>
    (dsimp only [runLazyPubSess, ensureSessInit, mapRrWithPubExpr]
     simp only [Comp.size, Comp.renameM_size, liftFsExpr_size, exprWk1_size, Expr.size]; omega)

private theorem routerQueryMacro_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) {j qep qR B0 : ℕ}
    (hj : j ≤ (qep + 2) * B0 + B0 * B0) (hqR : qR ≤ B0) (g : FSHdrTag) :
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g).size ≤
      160500 + 68 * bits (qep + qR + B0 + 1) := by
  let P := qep + qR + B0 + 1
  have ⟨hbN, hbqSim, hbjPos, hbj⟩ := bits_router_params (la := la) (stage := stage) hj hqR
  change bits (authHopCutoff maxForwardJumps qR la) ≤ bits P + 16 at hbN
  change bits (2 * qR + 4) ≤ bits P + 3 at hbqSim
  change bits (if stage then authHopCutoff maxForwardJumps qR la else 0) ≤ bits P + 16 at hbjPos
  change bits j ≤ 2 * bits P + 2 at hbj
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  have _ := initHybSessStExpr_size_le ℓ Pt C Dh encPt encT idOf lam
  have hInitR : (initRealSessComp ℓ Pt C Dh encPt encT idOf lam).size ≤ 260 := by
    dsimp only [initRealSessComp]; simp only [Comp.size, Expr.size]; omega
  have hInitS : (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam).size ≤ 270 := by
    dsimp only [initSlotSessComp, emptySaltSlotAtomExpr]; simp only [Comp.size, Expr.size]; omega
  have hOp0 := hybOpMacro_size_le (Pt := Pt) C ℓ encT idOf
  have hSamp0 := prgSampMacro_size_le (Pt := Pt) C ℓ encT idOf hℓ
  have hSampM := multiSampMacro_size_le (Pt := Pt) C ℓ encT idOf hℓ
  have hQueryM := multiQueryMacro_size_le (Pt := Pt) C ℓ encT idOf
  have hSampML : ∀ s, compListMNodes ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = 0 := by
    intro s; rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;> rfl
  have hQueryML : ∀ g', compListMNodes ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g') = 0 := by
    intro g'; cases g' <;> rfl
  have hSampMQ : ∀ s, compQuerySum (fun _ => 9506 + 2 * bits P)
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = 0 := by
    intro s; rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;> rfl
  have hQueryMQ : ∀ g', compQuerySum (fun _ => 9506 + 2 * bits P)
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g') ≤ 9506 + 2 * bits P := by
    intro g'; cases g' <;>
      (dsimp [multiMacroBundle, Iface.withSamp, CryptoGames.OTCCA.Costed.otccaIface, compQuerySum]
       omega)
  have hRealBind : ∀ {τ₁ τ_in τ₂ : Ty (HSigR Pt ℓ)} {B : ℕ}
      (pre : Expr (HOpsR Pt C ℓ encT idOf) [τ₁, stTy] τ_in)
      (hpre : exprSizeW (fun _ => 650) pre ≤ 4)
      (body : Comp (HOpsR Pt C ℓ encT idOf) ((I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ))
        [τ_in, τ₁, stTy] (.prod (.opt τ₂) stTy)),
      compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) body ≤ B →
      (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (.bind (.ret pre) body))).size ≤ B + 10 := fun pre hpre body hB =>
    (liftFsCoinComp_size _).trans_le
      ((compilePureComp_sizeW_le (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (fun _ => 650) (fun _ => 650) (fun _ => 650) hOp0 hSamp0 (fun e => nomatch e) _).trans
        ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hpre 1) hB) 1).trans
          (by omega)))
  have hRealTrChB := fun {Γ} => transmitOrChallenge_sizeW_q_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀PR Pt C ℓ encT) (P := P) (Q₀ := 0) (Γ := Γ) hbjPos hbjPos (fun _ => 0)
    (fun a => Comp.sample (I := (I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ)) (Sum.inl (Sum.inr ())) a)
    (some fun x => Comp.sample (I := (I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ))
      (Sum.inl (Sum.inr ())) (.fst x))
    (fun _ => ⟨Nat.add_le_add_left (by omega : 650 ≤ 700) _, rfl, le_rfl⟩)
    (fun x => ⟨by
      change exprSizeW (fun _ => 650) x + 1 + 650 ≤ 2 * exprSizeW (fun _ => 650) x + 1400
      omega, rfl, le_rfl⟩)
  have hRealTr : (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR jPosR).size ≤
      24000 + 10 * bits P :=
    (hRealBind _ (by dsimp [exprSizeW]; omega) _ hRealTrChB.1.1).trans (by omega)
  have hRealCh : (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR jPosR).size ≤
      24000 + 10 * bits P :=
    (hRealBind _ (by dsimp [exprSizeW]; omega) _ hRealTrChB.2.1).trans (by omega)
  have hRealCs : (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).size ≤ 24000 + 10 * bits P := by
    have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl
    refine (hRealBind (B := 23000 + 10 * bits P) _ (by dsimp [exprSizeW]; omega) _ ?_).trans
      (by omega)
    dsimp only [corruptSenderBody, senderKeyBody, revealBody, chainFromC, chainFromBody,
      mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls,
      hsNKeys, hsKeysT, hsCorrKey, hsSkipped, prgGenE, callC]
    unfold_hyb_vars; dsimp only [compSizeW, exprSizeW, qSim]; simp only [hb0, hb1, Nat.reduceAdd]
    omega
  have hRealCr : (realCrStep ℓ Pt C Dh encPt encT lam).size ≤ 24000 + 10 * bits P := by
    dsimp only [realCrStep, Comp.size, Expr.size]; omega
  have hRealDlIjB := fun {Γ} => deliverOrInject_sizeW_q_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀PR Pt C ℓ encT) (P := P) (Q₀ := 0) (Γ := Γ) hbqSim hbjPos hbjPos la (fun _ => 0)
    (some fun _ => .ret .none)
    (fun _ => ⟨by change 1 + 1 ≤ exprSizeW (fun _ => 650) _ + 700; omega, rfl, le_rfl⟩)
  have hRealDl : (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR jPosR la).size ≤
      24000 + 10 * bits P :=
    (hRealBind _ (by dsimp [exprSizeW]; omega) _ hRealDlIjB.1.1).trans (by omega)
  have hRealIj : (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR jPosR la).size ≤
      24000 + 10 * bits P :=
    (hRealBind _ (by dsimp [exprSizeW]; omega) _ hRealDlIjB.2.1).trans (by omega)
  have hSlotBind : ∀ {τ₁ τ₂ : Ty (HSigR Pt ℓ)} {S_b Q_b : ℕ}
      (body : Comp _ ((slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ))
        [.prod τ₁ stTy, τ₁, stTy] (.prod (.opt τ₂) stTy)),
      HybSize (fun _ => 9506 + 2 * bits P) body S_b Q_b →
      (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))).size ≤
        5 * (5 + S_b) + Q_b + 15 := fun body ⟨ht1, ht2, ht3⟩ => by
    refine (liftSlotHybStep_size_le ℓ Pt C Dh encPt encT idOf lam hℓ stage hbqSim _).trans ?_
    generalize hret : Comp.ret (Expr.pair (Expr.var Var.zero) (Expr.var (Var.succ Var.zero))) = r0
    have ⟨hr1, hr2, hr3⟩ : compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) r0 = 4 ∧
        compListMNodes r0 = 0 ∧ compQuerySum (fun _ => 9506 + 2 * bits P) r0 = 0 := by
      rw [← hret]; exact ⟨rfl, rfl, rfl⟩
    have hcs := compilePureComp_sizeW_le (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      (fun _ => 650) (fun _ => 650) (fun _ => 650) hOp0 hSampM hQueryM (.bind r0 body)
    have hcl := compListMNodes_compilePureComp_le (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      hSampML hQueryML (.bind r0 body)
    have hcq := compQuerySum_compilePureComp_le (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      (fun _ => 9506 + 2 * bits P) (fun _ => 9506 + 2 * bits P) hSampMQ hQueryMQ (.bind r0 body)
    dsimp only [compSizeW, compListMNodes, compQuerySum] at hcs hcl hcq
    simp only [hr1, hr2, hr3, ht2, zero_add] at hcs hcl hcq
    generalize compSizeW (fun _ => 650) (fun _ => 650) (fun _ => 650) body = sb at ht1 hcs
    generalize compQuerySum (fun _ => 9506 + 2 * bits P) body = qb at ht3 hcq
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 5 hcs) (Nat.mul_le_mul_left 100 hcl)) hcq) (Nat.le_refl 15)).trans ?_
    omega
  have hSlotTrChB := fun {Γ} => transmitOrChallenge_sizeW_q_le (Pt := Pt) C ℓ encT idOf
    (I₀ := slotI₀S Pt C ℓ encT) (Γ := Γ) (P := P) (Q₀ := 9506 + 2 * bits P) hbN hbN
    (fun _ => 9506 + 2 * bits P)
    (fun ia => Comp.sample (I := (slotI₀S Pt C ℓ encT).withSamp _) (Sum.inl ()) ia)
    (some fun x => .bind (.query (I := (slotI₀S Pt C ℓ encT).withSamp _)
      CryptoGames.OTCCA.Costed.OtccaTag.enc x)
      (.caseOpt (.var .zero) (Comp.sample (I := (slotI₀S Pt C ℓ encT).withSamp _)
        (Sum.inl ()) (.fst (exprWk1 x))) (.ret (.var .zero))))
    (fun _ => ⟨Nat.add_le_add_left (by omega : 650 ≤ 700) _, rfl, le_rfl⟩)
    (fun x => ⟨by
      change (exprSizeW (fun _ => 650) x + 650) +
        (1 + ((exprSizeW (fun _ => 650) (exprWk1 x) + 1) + 650) + (1 + 1) + 1) + 1 ≤
        2 * exprSizeW (fun _ => 650) x + 1400
      dsimp only [exprWk1]
      rw [Computational.Proofs.SessionCostedFig8.BundlesAuxSize.exprSizeW_renameM]; omega,
      rfl, (Nat.add_zero _).le⟩)
  have hSlotTr : (slotTrStep ℓ Pt C Dh encPt encT idOf lam stage qSim N).size ≤
      135000 + 54 * bits P := (hSlotBind _ hSlotTrChB.1).trans (by omega)
  have hSlotCh : (slotChStep ℓ Pt C Dh encPt encT idOf lam stage qSim N).size ≤
      135000 + 54 * bits P := (hSlotBind _ hSlotTrChB.2).trans (by omega)
  have hSlotCs : (slotCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).size ≤
      135000 + 54 * bits P := by
    dsimp only [slotCsStep]; simp only [Comp.size, Expr.size]
    erw [Comp.renameM_size]; omega
  have hSlotCr : (slotCrStep ℓ Pt C Dh encPt encT lam).size ≤ 135000 + 54 * bits P := by
    dsimp only [slotCrStep, Comp.size, Expr.size]; omega
  have hSlotDlIjB := fun {Γ} => deliverOrInject_sizeW_q_le (Pt := Pt) C ℓ encT idOf
    (I₀ := slotI₀S Pt C ℓ encT) (Γ := Γ) (P := P) (Q₀ := 9506 + 2 * bits P) hbqSim hbN hbN la
    (fun _ => 9506 + 2 * bits P)
    (some fun x => .query (I := (slotI₀S Pt C ℓ encT).withSamp _)
      CryptoGames.OTCCA.Costed.OtccaTag.dec x)
    (fun _ => ⟨Nat.add_le_add_left (by omega : 650 ≤ 700) _, rfl, le_rfl⟩)
  have hSlotDl : (slotDlStep ℓ Pt C Dh encPt encT idOf lam stage qSim N la).size ≤
      135000 + 54 * bits P := (hSlotBind _ hSlotDlIjB.1).trans (by omega)
  have hSlotIj : (slotIjStep ℓ Pt C Dh encPt encT idOf lam stage qSim N la).size ≤
      135000 + 54 * bits P := (hSlotBind _ hSlotDlIjB.2).trans (by omega)
  have hRealLazy := runLazyPubSess_size_le ℓ Pt C Dh encPt encT lam
    (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) _ _ _ _ _ _
    hInitR hRealTr hRealCh hRealCs hRealCr hRealDl hRealIj (toFsTag g)
  have hSlotLazy := runLazyPubSess_size_le ℓ Pt C Dh encPt encT lam
    (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) _ _ _ _ _ _
    hInitS hSlotTr hSlotCh hSlotCs hSlotCr hSlotDl hSlotIj (toFsTag g)
  cases stage <;>
    (dsimp only [routerQueryMacro, P, N, qSim, jPosR] at *
     simp only [Bool.false_eq_true, eq_self, ite_true, ite_false, Comp.size, Expr.size] at *
     repeat erw [Comp.renameM_size]
     omega)

private theorem compileFsMulti_size_le_aux (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qep qR B0 q : ℕ)
    {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (hAd : A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size ≤ 340)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G C₁ .unit .unit .bool .bool)
    (hSize : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.finish + 400 ≤
        1400000 + 810 * bits (ratchetCostBudget q qep))
    (hP : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0)
    (hListM : compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50)
    (hqCount : compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60) :
    (substQueryRed
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam)
      (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR)
      (compilePureAuxRed
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
        A R)).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  rcases hP with ⟨hℓ, hj, hqR⟩
  let bP := bits (qep + qR + B0 + 1)
  have hMain := substQueryRed_compilePureAuxRed_size_le_6
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) A R
    (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    (by dsimp [initRouterStExpr]; simp only [Expr.size]; omega)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR)
    (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) (11990 + 16 * bP) (160506 + 68 * bP)
    (ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by
      cases s <;> (dsimp [fsMultiPureAuxBundle, fsMultiSampMacro, ckaSampS, Comp.size, Expr.size]
                   omega))
    (fun g => by cases g <;> (dsimp [fsMultiPureAuxBundle, Comp.size, Expr.size]; omega))
    (fun _ {_} _ => le_rfl)
    (fun g => (Nat.add_le_add_right
      (routerQueryMacro_size_le ℓ Pt C Dh encPt encT idOf lam hℓ stage la hj hqR g) 6).trans
      (by dsimp [bP]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp [fsMultiPureAuxBundle, compQuerySum]; omega))
    (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
    (fun g => by simp only [fsMultiQueryS_apply]; dsimp [bP]; omega)
    (by dsimp [bP]; omega) hAd
  have hBud : reductionSizeBudget = 16777216 := rfl
  omega

private theorem compileFsMulti_dflt_size_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {rTy uTy : Ty (atomicSig ℓ Pt)} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {lam : Pt} :
    ((Expr.unit (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Γ := [])).size + 3) +
      ((@Expr.inl _ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt uTy) rTy .none).size + 3) +
      ((Expr.bool (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Γ := []) false).size + 1) ≤
      reductionSizeBudget := by
  have hBud : reductionSizeBudget = 16777216 := rfl; dsimp [Expr.size]; omega

end ConcreteRouterSize

end SizeBounds

/-! ## 9. Concrete Router Cost & Query Bounds + `GRedBounded` -/

section RouterCostBounds

private theorem ite_fallback_gRedBounded {P : Prop} [Decidable P]
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {C : GameCodec S G} {dfltRTy₁ dfltRTy₂ : Ty S}
    (realR : CostedReduction O I G C .unit .unit .bool .bool)
    (dfltAIn : Expr O [] .unit) (dfltRCostE : Expr O [] dfltRTy₁) (dfltOut : Expr O [] .bool)
    (dfltRSizeE : Expr O [] dfltRTy₂) {dfltR_ctx : Expr O [.unit, C.Q] C.R}
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q qOut costBudget : ℕ)
    (hCostPos : P → realR.totalCost q ≤ costBudget)
    (hCostNeg : (dfltAIn.cost + 3) + q * max I.uCost (dfltRCostE.cost + 3 + C.codecCost) +
      (dfltOut.cost + 1) ≤ costBudget)
    (hSizePos : P → realR.size ≤ reductionSizeBudget + 2 ^ 12 * ReductionDsl.bits costBudget)
    (hSizeNeg : (dfltAIn.size + 3) + (dfltRSizeE.size + 3) + (dfltOut.size + 1) ≤
      reductionSizeBudget)
    (hQueriesPos : P → realR.totalQueries wTag wSamp q ≤ qOut)
    (hO : ReductionDsl.OpsSizeHonest O) (hS : ReductionDsl.SampSizeHonest I.smp)
    (hSig : ReductionDsl.SigIoCapSound S) (hNoTbl : ReductionDsl.OpsNoTbl O)
    (hIo : ReductionDsl.IoHonest O I C)
    (hdfltAIn : dfltAIn = .unit := by rfl) (hdfltOut : dfltOut = .bool false := by rfl)
    (hdfltRCost : dfltR_ctx.cost = dfltRCostE.cost := by rfl)
    (hdfltRSize : dfltR_ctx.size = dfltRSizeE.size := by rfl) :
    GRedBounded
      (if P then realR else
        { σ := .unit
          init := .ret (.pair .unit .unit)
          handle := .ret (.pair dfltR_ctx .unit)
          finish := .ret (.bool false) })
      wTag wSamp q qOut costBudget := by
  subst hdfltAIn; subst hdfltOut
  split_ifs with hP
  · exact CryptoVerification.E2E.Costed.gRedBounded_of_bounds realR wTag wSamp q qOut costBudget
      (hCostPos hP) (hSizePos hP) (hQueriesPos hP) hO hS hSig hNoTbl hIo
  · apply CryptoVerification.E2E.Costed.gRedBounded_of_bounds
    · simp only [CostedReduction.totalCost, Comp.cost, Expr.cost] at hCostNeg ⊢
      rw [hdfltRCost]
      have hmul := Nat.mul_le_mul_left q
        (max_le_max_left I.uCost (show (dfltRCostE.cost + 1 + 1) + 1 + C.codecCost ≤
          dfltRCostE.cost + 3 + C.codecCost by omega))
      omega
    · simp only [CostedReduction.size, Comp.size, Expr.size] at hSizeNeg ⊢; rw [hdfltRSize]; omega
    · simp only [CostedReduction.totalQueries, Comp.queries]; exact Nat.zero_le qOut
    · exact hO
    · exact hS
    · exact hSig
    · exact hNoTbl
    · exact hIo

private def compHasListMOrFold {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} : Comp O I Γ t → Bool
  | .ret _ | .sample _ _ | .query _ _ => false
  | .bind c k | .ite _ c k | .caseOpt _ c k | .caseSum _ c k =>
    compHasListMOrFold c || compHasListMOrFold k
  | .iter _ _ body => compHasListMOrFold body
  | .foldM _ _ _ _ | .findM _ _ _ | .anyM _ _ _ | .mapM _ _ _ | .consumeFirstM _ _ _ _ => true

private def compSimpleOvh {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} : Comp O I Γ t → ℕ
  | .ret _ => 1
  | .bind c k => compSimpleOvh c + compSimpleOvh k + 1
  | .ite _ c d | .caseOpt _ c d | .caseSum _ c d => max (compSimpleOvh c) (compSimpleOvh d) + 1
  | .sample _ _ => 5
  | .query _ _ => 8
  | .iter n _ body => n * (compSimpleOvh body + 1)
  | .foldM _ _ _ _ | .findM _ _ _ | .anyM _ _ _ | .mapM _ _ _ | .consumeFirstM _ _ _ _ => 0

private theorem substQueryComp_simple_cost_le {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), (mapSamp s e).cost ≤ e.cost + I₁.smp.sCost s + 1)
    {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).cost ≤ 2) (rExpr : Expr O Δ rStTy)
    (c : Comp O I₁ Γ t) (hSimple : compHasListMOrFold c = false) :
    (substQueryComp mapSamp qImpl envMap rExpr c).cost ≤
      2 * c.cost + rExpr.cost + compSimpleOvh c +
        c.queries (fun g => (qImpl g).cost + 8) (fun _ => 0) := by
  induction c generalizing Δ with
  | ret e =>
    have := substExpr_cost_le envMap hEnv e
    simp only [substQueryComp, Comp.cost, Expr.cost, compSimpleOvh, Comp.queries]; omega
  | bind _ _ ihc ihk =>
    simp only [compHasListMOrFold, Bool.or_eq_false_iff] at hSimple
    have hc := ihc envMap hEnv rExpr hSimple.1
    have hk := ihk (liftEnvFst envMap) (envMap_liftEnvFst_cost hEnv) (.snd (.var .zero)) hSimple.2
    simp only [substQueryComp, Comp.cost, Expr.cost, compSimpleOvh, Comp.queries] at hc hk ⊢; omega
  | ite b _ _ ihc ihd =>
    simp only [compHasListMOrFold, Bool.or_eq_false_iff] at hSimple
    have := substExpr_cost_le envMap hEnv b
    have := ihc envMap hEnv rExpr hSimple.1; have := ihd envMap hEnv rExpr hSimple.2
    simp only [substQueryComp, Comp.cost, compSimpleOvh, Comp.queries]; omega
  | caseOpt e _ _ ihn ihs =>
    simp only [compHasListMOrFold, Bool.or_eq_false_iff] at hSimple
    have := substExpr_cost_le envMap hEnv e; have := ihn envMap hEnv rExpr hSimple.1
    have hs := ihs (liftEnv1 envMap) (envMap_liftEnv1_cost hEnv) (exprWk1 rExpr) hSimple.2
    simp only [substQueryComp, Comp.cost, exprWk1_cost, compSimpleOvh, Comp.queries] at hs ⊢; omega
  | caseSum e _ _ ihl ihr =>
    simp only [compHasListMOrFold, Bool.or_eq_false_iff] at hSimple
    have := substExpr_cost_le envMap hEnv e
    have hl := ihl (liftEnv1 envMap) (envMap_liftEnv1_cost hEnv) (exprWk1 rExpr) hSimple.1
    have hr := ihr (liftEnv1 envMap) (envMap_liftEnv1_cost hEnv) (exprWk1 rExpr) hSimple.2
    simp only [substQueryComp, Comp.cost, exprWk1_cost, compSimpleOvh, Comp.queries] at hl hr ⊢
    omega
  | sample s e =>
    have := substExpr_cost_le envMap hEnv e; have := hSamp s (substExpr envMap e)
    simp only [substQueryComp, Comp.cost, Expr.cost, exprWk1_cost, compSimpleOvh, Comp.queries]
    omega
  | query _ e =>
    have := substExpr_cost_le envMap hEnv e
    simp only [substQueryComp, Comp.cost, Expr.cost, callBinaryComp_cost, compSimpleOvh,
      Comp.queries]
    omega
  | iter n e body ih =>
    simp only [compHasListMOrFold] at hSimple
    have := substExpr_cost_le envMap hEnv e
    have hb := ih (liftEnvFst envMap) (envMap_liftEnvFst_cost hEnv) (.snd (.var .zero)) hSimple
    simp only [Expr.cost] at hb
    set qf : I₁.Tag → ℕ := fun g => (qImpl g).cost + 8
    have hm : n * ((substQueryComp mapSamp qImpl (liftEnvFst envMap)
        (.snd (.var .zero)) body).cost + 1) ≤
        n * (2 * (body.cost + 1) + (compSimpleOvh body + 1) + body.queries qf (fun _ => 0)) :=
      Nat.mul_le_mul_left n (by omega)
    have hr : n * (2 * (body.cost + 1) + (compSimpleOvh body + 1) + body.queries qf (fun _ => 0)) =
        2 * (n * (body.cost + 1)) + n * (compSimpleOvh body + 1) +
          n * body.queries qf (fun _ => 0) := by ring
    simp only [substQueryComp, Comp.cost, Expr.cost, compSimpleOvh, Comp.queries]; omega
  | foldM _ _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ =>
    simp [compHasListMOrFold] at hSimple

private theorem compHasListMOrFold_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compHasListMOrFold (c.renameM f) = compHasListMOrFold c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compHasListMOrFold, *]

private theorem compSimpleOvh_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compSimpleOvh (c.renameM f) = compSimpleOvh c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compSimpleOvh, *]

private theorem compHasListMOrFold_liftFsSlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    compHasListMOrFold (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) =
      compHasListMOrFold c := by
  induction c <;> simp [liftFsSlotComp, compHasListMOrFold, *]

private theorem compSimpleOvh_liftFsSlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    compSimpleOvh (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) =
      compSimpleOvh c := by
  induction c <;> simp [liftFsSlotComp, compSimpleOvh, *]

private theorem compHasListMOrFold_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (hSamp : ∀ s, compHasListMOrFold (M.sampMacro s) = false)
    (hQuery : ∀ g, compHasListMOrFold (M.queryMacro g) = false)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compHasListMOrFold (compilePureComp M c) = compHasListMOrFold c := by
  induction c with
  | sample s _ =>
    simp [compilePureComp, compHasListMOrFold,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      compHasListMOrFold_renameM, hSamp s]
  | query g _ =>
    simp [compilePureComp, compHasListMOrFold,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      compHasListMOrFold_renameM, hQuery g]
  | _ => simp [compilePureComp, compHasListMOrFold, *]

private theorem compSimpleOvh_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compSimpleOvh (compilePureComp M c) ≤
      compSimpleOvh c +
        c.queries (fun g => compSimpleOvh (M.queryMacro g))
          (fun s => compSimpleOvh (M.sampMacro s)) := by
  induction c with
  | sample _ _ | query _ _ =>
    simp only [compilePureComp, compSimpleOvh, Comp.queries,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, compSimpleOvh_renameM]
    omega
  | iter n _ body ih =>
    set qM := fun g => compSimpleOvh (M.queryMacro g)
    set sM := fun s => compSimpleOvh (M.sampMacro s)
    have hm : n * (compSimpleOvh (compilePureComp M body) + 1) ≤
        n * ((compSimpleOvh body + 1) + body.queries qM sM) :=
      Nat.mul_le_mul_left n (by omega)
    have hr : n * ((compSimpleOvh body + 1) + body.queries qM sM) =
        n * (compSimpleOvh body + 1) + n * body.queries qM sM := by ring
    simp only [compilePureComp, compSimpleOvh, Comp.queries]; omega
  | foldM _ _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ =>
    simp [compilePureComp, compSimpleOvh]
  | _ => simp only [compilePureComp, compSimpleOvh, Comp.queries]; omega

private theorem comp_queries_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w₁ w₂ : I.Tag → ℕ} {s₁ s₂ : I.smp.Samp → ℕ}
    (hw : ∀ g, w₁ g ≤ w₂ g) (hs : ∀ s, s₁ s ≤ s₂ s)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries w₁ s₁ ≤ c.queries w₂ s₂ := by
  induction c with
  | ret _ => rfl
  | sample s _ => exact hs s
  | query g _ => exact hw g
  | bind _ _ _ _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ =>
    simp only [Comp.queries]; omega
  | iter n _ _ ih | foldM n _ _ _ ih | findM n _ _ ih | anyM n _ _ ih
  | mapM n _ _ ih | consumeFirstM n _ _ _ ih =>
    simp only [Comp.queries]; exact Nat.mul_le_mul_left n ih

private theorem comp_queries_const_mul {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (K : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries (fun _ => K) (fun _ => 0) = K * c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => simp [Comp.queries]
  | bind _ _ ih1 ih2 => simp only [Comp.queries, ih1, ih2]; ring
  | ite _ c d ih1 ih2 | caseOpt _ c d ih1 ih2 | caseSum _ c d ih1 ih2 =>
    simp only [Comp.queries, ih1, ih2]
    rcases le_total (c.queries (fun _ => 1) (fun _ => 0))
      (d.queries (fun _ => 1) (fun _ => 0)) with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left K h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left K h)]
  | iter n _ _ ih | foldM n _ _ _ ih | findM n _ _ ih | anyM n _ _ ih
  | mapM n _ _ ih | consumeFirstM n _ _ _ ih =>
    simp only [Comp.queries, ih]; ring

section HybTightCost

open _root_.CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  appendKcE callC callE chainFromBody chainFromC challengeBody challsContainsBody challsContainsE
  corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody
  findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin initHSE injectBody
  isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE prependNewSkippedBody prgGenE recAd
  recCt recIdx recMatchesE recMsg receiveBody removeFromTransitBody removeFromTransitE revealBody
  senderKeyBody skippedContainsE skippedRemoveBody skippedRemoveE stTy transmitBody withKcE
  withSkippedE)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (exprCostBoundUB compCostBoundUB
  exprCostBound_le_UB compCostBound_le_UB hybOpCU prgSC multiSC multiQC swOpCU slotSwSC slotSwQC
  hybOpMacro_cost_le prgSampMacro_cost_le multiSampMacro_cost_le multiQueryMacro_cost_le
  swOpMacro_cost_le slotSwSampMacro_cost_le slotSwQueryMacro_cost_le
  slotSaltEncC_cost_le slotSaltDecC_cost_le bits_le_qR_add_15)

private abbrev HybTight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (oC : O.Op → ℕ) (sC sO : I.smp.Samp → ℕ)
    (qC w : I.Tag → ℕ) (c : Comp O I Γ t) (U Ovh Q QO : ℕ) : Prop :=
  compCostBoundUB oC sC qC c ≤ U ∧ compHasListMOrFold c = false ∧ compSimpleOvh c ≤ Ovh ∧
    c.queries w (fun _ => 0) ≤ Q ∧ c.queries (fun _ => 20) sO ≤ QO

private lemma genUpToC_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {sC sO : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC w : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 10)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 10)
    (hsO : ∀ u, sO (Sum.inr u) ≤ 20)
    {jPos qR : ℕ} (hj : jPos ≤ qR + 25002) (i : Expr _ Γ .nat) (s : Expr _ Γ stTy) :
    HybTight hybOpCU sC sO qC w
      (genUpToC (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxForwardJumps jPos i s)
      (exprCostBoundUB hybOpCU i + exprCostBoundUB hybOpCU s + 23000000 + 2 * qR)
      600000 0 1000100 := by
  have hbJ := bits_le_qR_add_15 hj; have hb1 : bits 1 = 1 := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hstep : ∀ {Δ}, HybTight hybOpCU sC sO qC w
      (genStepKcBody (I₀ := I₀) (Γ := Δ)
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1) 900 20 0 40 := by
    intro Δ; have := hsO (.base false); have := hsO (.base true)
    dsimp only [genStepKcBody, appendKcE, prgGenE, Ops.sum,
      CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps, Iface.withSamp]
    unfold_hyb_vars
    dsimp only [HybTight, compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    simp only [hb1]; exact ⟨by omega, rfl, by omega, by omega, by omega⟩
  dsimp only [HybTight, genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
  generalize hbs : genStepKcBody (I₀ := I₀)
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (Γ := _) = bs
  have ⟨hsU, hsS, hsOvh, hsQ0, hsQO⟩ : HybTight hybOpCU sC sO qC w bs 900 20 0 40 := by
    rw [← hbs]; exact hstep
  unfold_hyb_vars
  dsimp only [compCostBoundUB, exprCostBoundUB, compHasListMOrFold, compSimpleOvh, Comp.queries]
  simp only [hmfj, hsS]
  generalize compCostBoundUB hybOpCU sC qC bs = ubs at hsU ⊢
  generalize compSimpleOvh bs = obs at hsOvh ⊢
  generalize bs.queries w (fun _ => 0) = qbs at hsQ0 ⊢
  generalize bs.queries (fun _ => 20) sO = qbsO at hsQO ⊢
  exact ⟨by omega, rfl, by omega, by omega, by omega⟩

private lemma decIdxBody_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {sC sO : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC w : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    {mSlot qR : ℕ} (hm : mSlot ≤ qR + 25002)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _))
    (hDec : optPred specialDec (fun f => ∀ {Δ} (x : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (f x) (exprCostBoundUB hybOpCU x + 70000) 20 1 20)) :
    HybTight hybOpCU sC sO qC w
      (decIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec
        (Γ := Γ)) (600000 + 2 * qR) 60 1 20 := by
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl
  have hbM := bits_le_qR_add_15 hm
  dsimp only [HybTight, decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
    aeadDecE, callE]
  cases specialDec with
  | none =>
    unfold_hyb_vars
    dsimp only [compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    simp only [hb0, hb1]; exact ⟨by omega, rfl, by omega, by omega, by omega⟩
  | some sD =>
    have ⟨hsU, hsS, hsOvh, hsQ, hsQO⟩ := hDec (Δ := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
      (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (CryptoGames.FSAEAD.Costed.bt .ct)))) hsTy :: Γ)
      (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
        (.snd (.snd (.snd (.fst .v0)))))
    dsimp only [Expr.v0, exprCostBoundUB] at hsU hsS hsOvh hsQ hsQO
    unfold_hyb_vars
    dsimp only [compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    simp only [hb0, hb1, hsS]
    generalize compCostBoundUB hybOpCU sC qC (sD _) = sdx at hsU ⊢
    generalize compSimpleOvh (sD _) = so at hsOvh ⊢
    generalize (sD _).queries w (fun _ => 0) = sq at hsQ ⊢
    generalize (sD _).queries (fun _ => 20) sO = sqO at hsQO ⊢
    exact ⟨by omega, by simp, by omega, by omega, by omega⟩

private lemma encIdxBody_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {sC sO : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC w : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    {mSlot qR : ℕ} (hm : mSlot ≤ qR + 25002)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (sampleIdeal ia) (exprCostBoundUB hybOpCU ia + 3000000) 20 0 500100)
    (hEnc : optPred specialEnc (fun f => ∀ {Δ} (x : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (f x) (2 * exprCostBoundUB hybOpCU x + 3100000) 30 1 500120)) :
    HybTight hybOpCU sC sO qC w
      (encIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
        sampleIdeal specialEnc (Γ := Γ)) (12000000 + 2 * qR) 80 1 1000300 := by
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl
  have hbM := bits_le_qR_add_15 hm
  let Δ0 : List (Ty (HSigR Pt ℓ)) :=
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Γ
  have ⟨hiU, hiS, hiO, hiQ, hiQO⟩ := hId (Δ := Δ0) (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  dsimp only [Δ0, HybTight, encIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
    aeadEncE, callE, Expr.v0, exprCostBoundUB] at hiU hiS hiO hiQ hiQO ⊢
  cases specialEnc with
  | none =>
    unfold_hyb_vars
    dsimp only [compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    simp only [hb0, hb1, hiS]
    generalize compCostBoundUB hybOpCU sC qC (sampleIdeal _) = idx at hiU ⊢
    generalize compSimpleOvh (sampleIdeal _) = io at hiO ⊢
    generalize (sampleIdeal _).queries w (fun _ => 0) = iq at hiQ ⊢
    generalize (sampleIdeal _).queries (fun _ => 20) sO = iqO at hiQO ⊢
    exact ⟨by omega, by simp, by omega, by omega, by omega⟩
  | some sE =>
    have ⟨hsU, hsS, hsOvh, hsQ, hsQO⟩ := hEnc (Δ := Δ0)
      (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
    dsimp only [Δ0, Expr.v0, exprCostBoundUB] at hsU hsS hsOvh hsQ hsQO
    unfold_hyb_vars
    dsimp only [compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    simp only [hb0, hb1, hiS, hsS]
    generalize compCostBoundUB hybOpCU sC qC (sampleIdeal _) = idx at hiU ⊢
    generalize compSimpleOvh (sampleIdeal _) = io at hiO ⊢
    generalize (sampleIdeal _).queries w (fun _ => 0) = iq at hiQ ⊢
    generalize (sampleIdeal _).queries (fun _ => 20) sO = iqO at hiQO ⊢
    generalize compCostBoundUB hybOpCU sC qC (sE _) = sex at hsU ⊢
    generalize compSimpleOvh (sE _) = so at hsOvh ⊢
    generalize (sE _).queries w (fun _ => 0) = sq at hsQ ⊢
    generalize (sE _).queries (fun _ => 20) sO = sqO at hsQO ⊢
    exact ⟨by omega, by simp, by omega, by omega, by omega⟩

private lemma receiveBody_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {sC sO : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC w : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 10)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 10)
    (hsO : ∀ u, sO (Sum.inr u) ≤ 20)
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _))
    (hDec : optPred specialDec (fun f => ∀ {Δ} (x : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (f x) (exprCostBoundUB hybOpCU x + 70000) 20 1 20)) :
    HybTight hybOpCU sC sO qC w
      (receiveBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxForwardJumps jPos mSlot la specialDec (Γ := Γ)) (28000000 + 10 * qR) 700000 1 1000200 := by
  have hmfj : maxForwardJumps = 25000 := rfl; have hb1 : bits 1 = 1 := rfl
  have hbS : bits 25000 ≤ 16 := Computational.Proofs.ReductionDsl.FsAtomicBounds.bits_25000_le
  dsimp only [HybTight, receiveBody, skippedContainsE, skippedRemoveE, skippedRemoveBody,
    withSkippedE, isCompromisedE, isCompromisedBody, prependNewSkippedBody,
    orE, hsLastSent, hsCorrAt, hsRecvIdx, hsSkipped, callE, callC]
  generalize hgc : genUpToC (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 maxForwardJumps jPos _ _ = gc
  have ⟨hgU, hgS, hgO, hgQ, hgQO⟩ : HybTight hybOpCU sC sO qC w gc
      (23000050 + 2 * qR) 600000 0 1000100 := by
    rw [← hgc]
    refine And.imp_left (fun hU => hU.trans ?_) (genUpToC_tight C ℓ encT idOf hsMK hsCK hsO hj _ _)
    unfold_hyb_vars; dsimp only [Expr.v0, exprCostBoundUB]; omega
  generalize hd1 : decIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec
    (Γ := stTy :: _) = d1
  have ⟨hd1U, hd1S, hd1O, hd1Q, hd1QO⟩ : HybTight hybOpCU sC sO qC w d1 (600000 + 2 * qR) 60 1 20 := by
    rw [← hd1]; exact decIdxBody_tight C ℓ encT idOf hm specialDec hDec
  generalize hd2 : decIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec
    (Γ := _) = d2
  have ⟨hd2U, hd2S, hd2O, hd2Q, hd2QO⟩ : HybTight hybOpCU sC sO qC w d2 (600000 + 2 * qR) 60 1 20 := by
    rw [← hd2]; exact decIdxBody_tight C ℓ encT idOf hm specialDec hDec
  unfold_hyb_vars
  dsimp only [Expr.v0, compCostBoundUB, exprCostBoundUB, compHasListMOrFold,
    compSimpleOvh, Comp.queries]
  generalize compCostBoundUB hybOpCU sC qC gc = ugc at hgU ⊢
  generalize compCostBoundUB hybOpCU sC qC d1 = ud1 at hd1U ⊢
  generalize compCostBoundUB hybOpCU sC qC d2 = ud2 at hd2U ⊢
  generalize compSimpleOvh gc = ogc at hgO ⊢
  generalize compSimpleOvh d1 = od1 at hd1O ⊢
  generalize compSimpleOvh d2 = od2 at hd2O ⊢
  generalize gc.queries w (fun _ => 0) = qgc at hgQ ⊢
  generalize d1.queries w (fun _ => 0) = qd1 at hd1Q ⊢
  generalize d2.queries w (fun _ => 0) = qd2 at hd2Q ⊢
  generalize gc.queries (fun _ => 20) sO = qgcO at hgQO ⊢
  generalize d1.queries (fun _ => 20) sO = qd1O at hd1QO ⊢
  generalize d2.queries (fun _ => 20) sO = qd2O at hd2QO ⊢
  simp only [hmfj, hb1, hgS, hd1S, hd2S, Nat.reduceAdd]
  exact ⟨by clear *- hgU hd1U hd2U hbS; omega, by simp,
    by clear *- hgO hd1O hd2O; omega, by clear *- hgQ hd1Q hd2Q; omega,
    by clear *- hgQO hd1QO hd2QO; omega⟩

private lemma transmitOrChallenge_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T}
    {sC sO : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC w : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 10)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 10)
    (hsO : ∀ u, sO (Sum.inr u) ≤ 20)
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (sampleIdeal ia) (exprCostBoundUB hybOpCU ia + 3000000) 20 0 500100)
    (hEnc : optPred specialEnc (fun f => ∀ {Δ} (x : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (f x) (2 * exprCostBoundUB hybOpCU x + 3100000) 30 1 500120)) :
    (∀ {Γ}, HybTight hybOpCU sC sO qC w
      (transmitBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxForwardJumps jPos mSlot sampleIdeal specialEnc (Γ := Γ))
      (35500000 + 10 * qR) 650000 1 2000500) ∧
    (∀ {Γ}, HybTight hybOpCU sC sO qC w
      (challengeBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxForwardJumps jPos mSlot sampleIdeal specialEnc (Γ := Γ))
      (35500000 + 10 * qR) 650000 1 2000500) := by
  have hb1 : bits 1 = 1 := rfl
  constructor <;> (
    intro Γ
    dsimp only [HybTight, transmitBody, challengeBody, isSomeE, orE, mkHS, hsB, hsLastSent,
      hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT,
      hsCorrKey, hsSkipped, callC]
    generalize hgc : genUpToC (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 maxForwardJumps jPos _ _ = gc
    have ⟨hgU, hgS, hgO, hgQ, hgQO⟩ : HybTight hybOpCU sC sO qC w gc
        (23000050 + 2 * qR) 600000 0 1000100 := by
      rw [← hgc]
      refine And.imp_left (fun hU => hU.trans ?_) (genUpToC_tight C ℓ encT idOf hsMK hsCK hsO hj _ _)
      unfold_hyb_vars; dsimp only [Expr.v0, hsLastSent, exprCostBoundUB]; simp only [hb1]; omega
    generalize hex : encIdxBody (I := I₀.withSamp (HSampR Pt ℓ))
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sampleIdeal
      specialEnc (Γ := _) = ex
    have ⟨heU, heS, heO, heQ, heQO⟩ : HybTight hybOpCU sC sO qC w ex
        (12000000 + 2 * qR) 80 1 1000300 := by
      rw [← hex]; exact encIdxBody_tight C ℓ encT idOf hm sampleIdeal specialEnc hId hEnc
    unfold_hyb_vars
    dsimp only [Expr.v0, hsLastSent, compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    simp only [hb1, hgS, heS]
    generalize compCostBoundUB hybOpCU sC qC gc = ugc at hgU ⊢
    generalize compCostBoundUB hybOpCU sC qC ex = uex at heU ⊢
    generalize compSimpleOvh gc = ogc at hgO ⊢
    generalize compSimpleOvh ex = oex at heO ⊢
    generalize gc.queries w (fun _ => 0) = qgc at hgQ ⊢
    generalize ex.queries w (fun _ => 0) = qex at heQ ⊢
    generalize gc.queries (fun _ => 20) sO = qgcO at hgQO ⊢
    generalize ex.queries (fun _ => 20) sO = qexO at heQO ⊢
    clear hgc hex hId hEnc hsO
    exact ⟨by omega, by simp, by omega, by omega, by omega⟩)

private lemma corruptSenderBody_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260) (qSim : ℕ) (la : Bool) :
    compCostBoundUB hybOpCU sC qC
      (corruptSenderBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 qSim la (Γ := Γ)) ≤ 5000 + 200 * qSim := by
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl
  have hsk : ∀ {Δ}, compCostBoundUB hybOpCU sC qC
      (senderKeyBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        1 1 qSim (Γ := Δ)) ≤ 2000 + 150 * qSim := by
    intro Δ
    dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
      hsLastSent, prgGenE, callC, Ops.sum,
      CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps, Iface.withSamp]
    unfold_hyb_vars; dsimp only [compCostBoundUB, exprCostBoundUB, hybOpCU]
    simp only [hb0, hb1, Nat.reduceAdd]; omega
  dsimp only [corruptSenderBody, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin,
    hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
  unfold_hyb_vars; dsimp only [compCostBoundUB, exprCostBoundUB]
  generalize hsx : compCostBoundUB hybOpCU sC qC (senderKeyBody _ _ _ _ _) = sx
  have : sx ≤ 2000 + 150 * qSim := by rw [← hsx]; exact hsk
  omega

private lemma deliverOrInject_tight {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSigR Pt ℓ) T}
    {sC sO : (I₀.withSamp (HSampR Pt ℓ)).smp.Samp → ℕ}
    {qC w : (I₀.withSamp (HSampR Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 10)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 10)
    (hsO : ∀ u, sO (Sum.inr u) ≤ 20)
    {qSim jPos mSlot qR : ℕ} (hqS : qSim ≤ 2 * qR + 4)
    (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSampR Pt ℓ)) Δ _))
    (hDec : optPred specialDec (fun f => ∀ {Δ} (x : Expr _ Δ _),
      HybTight hybOpCU sC sO qC w (f x) (exprCostBoundUB hybOpCU x + 70000) 20 1 20)) :
    (∀ {Γ}, HybTight hybOpCU sC sO qC w
      (deliverBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxForwardJumps qSim jPos mSlot la specialDec (Γ := Γ))
      (29100000 + 950 * qR) 750000 1 1000300) ∧
    (∀ {Γ}, HybTight hybOpCU sC sO qC w
      (injectBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxForwardJumps qSim jPos mSlot la specialDec (Γ := Γ))
      (29100000 + 950 * qR) 750000 1 1000300) := by
  have hmfj : maxForwardJumps = 25000 := rfl; have hb1 : bits 1 = 1 := rfl
  have hb2 : bits 2 = 2 := rfl
  have hbS : bits 25000 ≤ 16 := Computational.Proofs.ReductionDsl.FsAtomicBounds.bits_25000_le
  constructor <;> (
    intro Γ
    dsimp only [HybTight, deliverBody, injectBody, findInTransitE, findInTransitBody,
      anyInTransitE, anyInTransitBody, recMatchesE, challsContainsE, challsContainsBody,
      removeFromTransitE, removeFromTransitBody, isCompromisedE, isCompromisedBody,
      eqAdE, eqME, eqCE, orE, maxNatE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
      hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped,
      recIdx, recAd, recMsg, recCt, callE, callC]
    generalize hrx : receiveBody (I₀ := I₀) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la specialDec (Γ := _) = rx
    have ⟨hrU, hrS, hrO, hrQ, hrQO⟩ : HybTight hybOpCU sC sO qC w rx
        (28000000 + 10 * qR) 700000 1 1000200 := by
      rw [← hrx]; exact receiveBody_tight C ℓ encT idOf hsMK hsCK hsO hj hm la specialDec hDec
    unfold_hyb_vars
    dsimp only [compCostBoundUB, exprCostBoundUB, hybOpCU,
      compHasListMOrFold, compSimpleOvh, Comp.queries]
    generalize compCostBoundUB hybOpCU sC qC rx = urx at hrU ⊢
    generalize compSimpleOvh rx = orx at hrO ⊢
    generalize rx.queries w (fun _ => 0) = qrx at hrQ ⊢
    generalize rx.queries (fun _ => 20) sO = qrxO at hrQO ⊢
    clear hrx hDec hsO
    exact ⟨by simp only [hmfj, hb1, hb2, Nat.reduceAdd]; omega, by simp [hrS],
      by omega, by omega, by omega⟩)

end HybTightCost

section StepCostBounds

open Computational.Proofs.ReductionDsl.FsAtomicBounds (exprCostBoundUB compCostBoundUB
  exprCostBound_le_UB compCostBound_le_UB hybOpCU prgSC multiSC multiQC swOpCU slotSwSC slotSwQC
  hybOpMacro_cost_le prgSampMacro_cost_le multiSampMacro_cost_le multiQueryMacro_cost_le
  swOpMacro_cost_le slotSwSampMacro_cost_le slotSwQueryMacro_cost_le
  slotSaltEncC_cost_le slotSaltDecC_cost_le)

private theorem initHybSessStExpr_cost_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6) :
    (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).cost ≤ 100 := by
  have hb0 : bits 0 = 1 := rfl
  dsimp only [initHybSessStExpr]
  let e0 : Expr (HOpsR Pt C ℓ encT idOf) [.bool] CryptoGames.FSAEAD.Thm5.Costed.stTy :=
    (CryptoGames.FSAEAD.Thm5.Costed.initHSE (.var .zero)).pair (Expr.inl .unit)
  have h1 := (liftFsExpr_cost (Dh := Dh) (encPt := encPt) (lam := lam)
    (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e0)).le
  have h2 := compilePureExpr_cost_le (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    hybOpCU (hybOpMacro_cost_le C ℓ encT idOf hℓ) e0
  have h3 := exprCostBound_le_UB hybOpCU e0
  refine (h1.trans (h2.trans h3)).trans ?_
  dsimp only [e0, CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
    exprCostBoundUB]
  simp only [hb0]; omega

private theorem slotOtccaImpl_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (nf : Bool) (qSim : ℕ)
    (w : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (g : OTCCATag) :
    (slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim g).cost ≤
      (match g with | .enc => 3000300 | .dec => 1000300) + 50 * qSim ∧
    (slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim g).queries w (fun _ => 0) = 0 := by
  have hLift : ∀ {Γ t} (c : Comp _ _ Γ t) (B : ℕ),
      compCostBound swOpCU slotSwSC slotSwQC c ≤ B →
      (liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤ B ∧
      (liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c)).queries w (fun _ => 0) = 0 :=
    fun c B hB =>
      ⟨(liftNoQuerySlotComp_cost .none .none rfl rfl _).trans
        ((compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) swOpCU slotSwSC
          slotSwQC (swOpMacro_cost_le C ℓ encT idOf hℓ) (slotSwSampMacro_cost_le C ℓ encT idOf hℓ)
          (slotSwQueryMacro_cost_le C ℓ encT idOf hℓ) _).trans hB),
       liftNoQuerySlotComp_queries (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam)
         .none .none _ w⟩
  cases g with
  | enc =>
    have ⟨hc, hq⟩ := hLift (c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
      C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim) _
      (slotSaltEncC_cost_le C ℓ encT idOf false qSim)
    dsimp only [slotOtccaImpl]
    generalize liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none _
      = innerF at hc hq ⊢
    dsimp only [slotSwMacroBundle, ReductionDsl.FsAtomicMacros.mapPureCtx] at hc hq innerF ⊢
    simp only [Comp.cost, Expr.cost, Comp.queries]; rw [comp_renameM_cost, comp_renameM_queries, hq]
    exact ⟨by omega, by omega⟩
  | dec =>
    have ⟨hc, hq⟩ := hLift (c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
      C clampedProtoSignalCodec ℓ encT idOf 1 1 nf false qSim) _
      (slotSaltDecC_cost_le C ℓ encT idOf nf false qSim)
    dsimp only [slotOtccaImpl]
    generalize liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none _
      = innerF at hc hq ⊢
    dsimp only [slotSwMacroBundle, ReductionDsl.FsAtomicMacros.mapPureCtx] at hc hq innerF ⊢
    simp only [Comp.cost, Expr.cost, Comp.queries]; rw [comp_renameM_cost, comp_renameM_queries, hq]
    exact ⟨by omega, by omega⟩

private theorem liftSlotHybStep_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (nf : Bool) (qSim : ℕ) (w : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {qTy rTy : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
    (hSimple : compHasListMOrFold c = false) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim c).cost ≤
      2 * c.cost + compSimpleOvh c +
        c.queries (fun g => (match g with | .enc => 3000308 | .dec => 1000308) + 50 * qSim)
          (fun _ => 0) + 50 ∧
    (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim c).queries w (fun _ => 0) = 0 := by
  have hQ0 : ∀ {Γ t} (c' : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      c'.queries (fun _ => 0) (fun _ => 0) = 0 := fun c' => by
    induction c' <;> simp [Comp.queries, *]
  dsimp only [liftSlotHybStep]
  generalize hqI : slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim = qI
  have hQmono : c.queries (fun g => (qI g).cost + 8) (fun _ => 0) ≤
      c.queries (fun g => (match g with | .enc => 3000308 | .dec => 1000308) + 50 * qSim)
        (fun _ => 0) :=
    comp_queries_mono (fun g => by
      have hg := (slotOtccaImpl_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ nf qSim w g).1
      rw [hqI] at hg; cases g <;> (dsimp only at hg ⊢; omega)) (fun _ => le_rfl) c
  simp only [Comp.cost, Expr.cost, Comp.queries, Nat.add_zero]
  refine ⟨?_, Nat.eq_zero_of_le_zero ((substQueryComp_queries_le
    (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => liftBaseSamp s e) qI (fun _ => 0) w
    (fun s {_} e => liftBaseSamp_queries s e w)
    (fun g => by
      have hg2 := (slotOtccaImpl_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ nf qSim w g).2
      rw [hqI] at hg2; rw [hg2])
    envSwapFst2 (.snd (.var (.succ .zero)))
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)).trans
    (by rw [liftFsSlotComp_queries, hQ0 c]))⟩
  refine (Nat.add_le_add_right (Nat.add_le_add_right (substQueryComp_simple_cost_le
    (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => liftBaseSamp s e) qI
    (fun s {_} e => by rw [liftBaseSamp_cost]; dsimp [slotOtccaTargetIface]; omega)
    envSwapFst2 envSwapFst2_cost (.snd (.var (.succ .zero)))
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
    (by rw [compHasListMOrFold_liftFsSlotComp]; exact hSimple)) _) _).trans ?_
  simp only [Expr.cost]
  rw [liftFsSlotComp_cost (Dh := Dh) (encPt := encPt) (lam := lam),
    compSimpleOvh_liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam),
    liftFsSlotComp_queries (Dh := Dh) (encPt := encPt) (lam := lam)]
  dsimp only [slotOtccaTargetIface] at hQmono ⊢; omega

private theorem exprCostBoundUB_renameM {S : Sig} {O : Ops S} (oC : O.Op → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    exprCostBoundUB oC (e.renameM f) = exprCostBoundUB oC e := by
  induction e generalizing Δ <;> simp [Expr.renameM, exprCostBoundUB, *]

private lemma ub_sample_3m {n : ℕ} : n + 2190000 ≤ n + 3000000 := by omega
private lemma ub_fst_sample_le {n : ℕ} : (n + 1) + 2190000 ≤ 2 * n + 3100000 := by omega

private theorem realStep_bind_cq (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (w : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) {τ₁ τ_in τ₂ : Ty (HSigR Pt ℓ)} {B : ℕ}
    (pre : Expr (HOpsR Pt C ℓ encT idOf) [τ₁, CryptoGames.FSAEAD.Thm5.Costed.stTy] τ_in)
    (hPre : exprCostBoundUB hybOpCU pre ≤ 5)
    (body : Comp (HOpsR Pt C ℓ encT idOf) ((I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ))
      [τ_in, τ₁, CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt τ₂) CryptoGames.FSAEAD.Thm5.Costed.stTy))
    (hU : compCostBoundUB hybOpCU prgSC Empty.elim body ≤ B) :
    (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (.bind (.ret pre) body))).cost ≤ B + 100 ∧
    (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (.bind (.ret pre) body))).queries w (fun _ => 0) = 0 :=
  ⟨(liftFsCoinComp_cost (Dh := Dh) (encPt := encPt) (lam := lam) _).le.trans
    ((compilePureComp_cost_le (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) hybOpCU prgSC Empty.elim
      (hybOpMacro_cost_le C ℓ encT idOf hℓ) (prgSampMacro_cost_le C ℓ encT idOf hℓ)
      (fun e => nomatch e) _).trans
      ((compCostBound_le_UB _ _ _ _).trans (by dsimp only [compCostBoundUB]; omega))),
   liftFsCoinComp_queries _ w⟩

private theorem realCsStep_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (qSim : ℕ) (la : Bool) (w : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).cost ≤ 5100 + 200 * qSim ∧
    (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).queries w (fun _ => 0) = 0 := by
  dsimp only [realCsStep]
  refine And.imp_left (fun h => h.trans (by omega))
    (realStep_bind_cq ℓ Pt C Dh encPt encT idOf lam hℓ w (.var (.succ .zero))
      (by dsimp [exprCostBoundUB]; omega) _
      (corruptSenderBody_tight C ℓ encT idOf (I₀ := I₀PR Pt C ℓ encT)
        (sC := prgSC) (qC := Empty.elim) (by dsimp [prgSC]; omega) qSim la))

private theorem runLazyPubSess_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6) {sTy : Ty (atomicSig ℓ Pt)}
    (mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (stepB : FSAEADTag → ℕ) (w : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    (hInit : mkInit.cost ≤ 150 ∧ mkInit.queries w (fun _ => 0) = 0)
    (hTr : trS.cost ≤ stepB .tr ∧ trS.queries w (fun _ => 0) = 0)
    (hCh : chS.cost ≤ stepB .ch ∧ chS.queries w (fun _ => 0) = 0)
    (hCs : csS.cost ≤ stepB .cs ∧ csS.queries w (fun _ => 0) = 0)
    (hCr : crS.cost ≤ stepB .cr ∧ crS.queries w (fun _ => 0) = 0)
    (hDl : dlS.cost ≤ stepB .dl ∧ dlS.queries w (fun _ => 0) = 0)
    (hIj : ijS.cost ≤ stepB .ij ∧ ijS.queries w (fun _ => 0) = 0) (g : FSAEADTag) :
    (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).cost ≤
      stepB g + 32000 ∧
    (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).queries
      w (fun _ => 0) = 0 := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hpub : (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
        (.snd (.snd (.var .zero))))).cost ≤ 31320 := by
    refine (liftFsExpr_cost (Dh := Dh) (encPt := encPt) (lam := lam) _).le.trans ?_
    have hp := Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr_cost ℓ Pt C encT
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)]) (.snd (.snd (.var .zero)))
    simp only [Expr.cost] at hp; omega
  cases g <;>
    (dsimp only [runLazyPubSess, ensureSessInit, mapRrWithPubExpr, exprWk1]
     simp only [Comp.cost, Expr.cost, Expr.renameM_cost, comp_renameM_cost,
       Comp.queries, comp_renameM_queries,
       hInit.2, hTr.2, hCh.2, hCs.2, hCr.2, hDl.2, hIj.2]
     exact ⟨by omega, by omega⟩)

private def multiSampOvh {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} :
    ((slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ)).smp.Samp → ℕ
  | Sum.inl _ => 500100
  | Sum.inr _ => 20

private theorem slotBind_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (nf : Bool) (qSim : ℕ) (w : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {τ₁ τ₂ : Ty (HSigR Pt ℓ)} {U_b O_b QO_b : ℕ}
    (body : Comp _ ((slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ))
      [.prod τ₁ CryptoGames.FSAEAD.Thm5.Costed.stTy, τ₁, CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt τ₂) CryptoGames.FSAEAD.Thm5.Costed.stTy))
    (hBody : HybTight hybOpCU multiSC (multiSampOvh (Pt := Pt) (C := C) (ℓ := ℓ) (encT := encT))
      multiQC (fun _ => 1) body U_b O_b 1 QO_b) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim
      (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))).cost ≤
      2 * (U_b + 5) + (O_b + QO_b + 2) + (3000308 + 50 * qSim) + 50 ∧
    (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim
      (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))).queries
      w (fun _ => 0) = 0 := by
  rcases hBody with ⟨hU, hS, hO, hQ, hQO⟩
  have hnb : CryptoGames.CBC.nBlocks ℓ ≤ 62502 := by unfold CryptoGames.CBC.nBlocks; omega
  have hSampS : ∀ s, compHasListMOrFold ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = false := by
    intro s; rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;> rfl
  have hQueryS : ∀ g, compHasListMOrFold ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) = false := by
    intro g; cases g <;> rfl
  have hSampO : ∀ s, compSimpleOvh ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤
      multiSampOvh (Pt := Pt) (C := C) (ℓ := ℓ) (encT := encT) s := by
    intro s; rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;>
      (dsimp [multiMacroBundle, Iface.withSamp, ReductionDsl.Samplers.sum, Sum.elim,
        CryptoGames.OTCCA.Costed.otccaIface, CryptoGames.OTCCA.Costed.idealSamplers,
        Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp,
        Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
        Computational.Proofs.ReductionDsl.FsAtomicOps.sampleMsgKeyComp,
        slotOtccaTargetIface, ReductionDsl.atomicBaseSamplers, ReductionDsl.unifSamplers,
        compSimpleOvh, multiSampOvh]; omega)
  have hQueryO : ∀ g, compSimpleOvh ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ 20 := by
    intro g; cases g <;>
      (dsimp [multiMacroBundle, Iface.withSamp, CryptoGames.OTCCA.Costed.otccaIface, compSimpleOvh]
       omega)
  let src := Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body
  generalize hcP : compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) src = cP
  have hSimpleC : compHasListMOrFold cP = false := by
    rw [← hcP, compHasListMOrFold_compilePureComp _ hSampS hQueryS]
    dsimp [src, compHasListMOrFold]; exact hS
  have ⟨hLC, hLQ⟩ := liftSlotHybStep_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ nf qSim w cP
    hSimpleC
  refine ⟨hLC.trans ?_, hLQ⟩
  have hCostC : cP.cost ≤ U_b + 5 := by
    rw [← hcP]
    refine (compilePureComp_cost_le (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      hybOpCU multiSC multiQC (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (multiSampMacro_cost_le C ℓ encT idOf hℓ) (multiQueryMacro_cost_le C ℓ encT idOf hℓ) src).trans ?_
    refine (compCostBound_le_UB _ _ _ src).trans ?_
    dsimp only [src, compCostBoundUB, exprCostBoundUB]; omega
  have hOvhC : compSimpleOvh cP ≤ O_b + QO_b + 2 := by
    rw [← hcP]
    refine (compSimpleOvh_compilePureComp_le _ src).trans ?_
    refine (Nat.add_le_add
      (show compSimpleOvh src ≤ O_b + 2 by dsimp only [src, compSimpleOvh]; omega)
      ((comp_queries_mono hQueryO hSampO src).trans
        (show src.queries (fun _ => 20) (multiSampOvh (Pt := Pt) (C := C) (ℓ := ℓ) (encT := encT)) ≤ QO_b by
          dsimp only [src, Comp.queries]; omega))).trans (by omega)
  have hQC : cP.queries
      (fun g => (match g with | .enc => 3000308 | .dec => 1000308) + 50 * qSim) (fun _ => 0) ≤
      3000308 + 50 * qSim := by
    rw [← hcP]
    refine (comp_queries_mono (w₂ := fun _ => 3000308 + 50 * qSim)
      (fun g => by cases g <;> dsimp <;> omega) (fun _ => le_rfl) _).trans ?_
    refine (compilePureComp_queries_le (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      (fun _ => 3000308 + 50 * qSim) (fun _ => 0) (fun _ => 3000308 + 50 * qSim) (fun _ => 0)
      (fun s => by
        rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;>
          (dsimp [multiMacroBundle, Iface.withSamp, ReductionDsl.Samplers.sum, Sum.elim,
            CryptoGames.OTCCA.Costed.otccaIface, CryptoGames.OTCCA.Costed.idealSamplers,
            Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp,
            Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
            Computational.Proofs.ReductionDsl.FsAtomicOps.sampleMsgKeyComp,
            slotOtccaTargetIface, ReductionDsl.atomicBaseSamplers, ReductionDsl.unifSamplers,
            Comp.queries]; omega))
      (fun g => by
        cases g <;>
          (dsimp [multiMacroBundle, Iface.withSamp, CryptoGames.OTCCA.Costed.otccaIface,
            Comp.queries]; omega)) src).trans ?_
    rw [comp_queries_const_mul]
    have : src.queries (fun _ => 1) (fun _ => 0) ≤ 1 := by dsimp only [src, Comp.queries]; omega
    nlinarith
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hCostC) hOvhC) hQC)
    le_rfl

private theorem bits_j_le_qep_B0 {j qep B0 : ℕ} (hj : j ≤ (qep + 2) * B0 + B0 * B0) :
    bits j ≤ bits (qep + 1) + 2 * B0 + 4 := by
  open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_mul_le) in
  open Computational.Proofs.ReductionDsl.Fig8WeightedParts (bits_le_add_one) in
  have h1 := (bits_mono (show j ≤ B0 * ((qep + 1) * (B0 + 2)) by nlinarith)).trans
    (bits_mul_le B0 ((qep + 1) * (B0 + 2)))
  have h2 := bits_mul_le (qep + 1) (B0 + 2)
  have h3 := bits_le_add_one B0; have h4 := bits_le_add_one (B0 + 2); omega

private def slotSIdeal {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {Δ}
    (a : Expr (HOpsR Pt C ℓ encT idOf) Δ (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))) :
    Comp (HOpsR Pt C ℓ encT idOf) ((slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ)) Δ
      (CryptoGames.FSAEAD.Costed.bt .ct) :=
  Comp.sample (O := HOpsR Pt C ℓ encT idOf)
    (I := (slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ)) (Sum.inl ()) a

private def slotSEnc {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {Δ}
    (iam : Expr (HOpsR Pt C ℓ encT idOf) Δ
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg))) :
    Comp (HOpsR Pt C ℓ encT idOf) ((slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ)) Δ
      (CryptoGames.FSAEAD.Costed.bt .ct) :=
  .bind (Comp.query (O := HOpsR Pt C ℓ encT idOf)
      (I := (slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ))
      CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
    (.caseOpt (.var .zero) (slotSIdeal (.fst (exprWk1 iam))) (.ret (.var .zero)))

private def slotSDec {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {Δ}
    (iae : Expr (HOpsR Pt C ℓ encT idOf) Δ
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct))) :
    Comp (HOpsR Pt C ℓ encT idOf) ((slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ)) Δ
      (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) :=
  Comp.query (O := HOpsR Pt C ℓ encT idOf)
    (I := (slotI₀S Pt C ℓ encT).withSamp (HSampR Pt ℓ))
    CryptoGames.OTCCA.Costed.OtccaTag.dec iae

private lemma ub_slotSEnc_le {a b : ℕ} (h : b = a) :
    (a + 63000) + (1 + ((b + 1) + 2190000) + (1 + 1) + 1) + 1 ≤ 2 * a + 3100000 := by omega

private def routerStepB (qR : ℕ) : FSAEADTag → ℕ
  | .tr | .ch => 76700000 + 120 * qR
  | .cs | .cr => 6000 + 400 * qR
  | .dl | .ij => 63500000 + 2000 * qR

private theorem routerRealLazy_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (qR : ℕ) (g : FSHdrTag) :
    let jp := if stage then authHopCutoff maxForwardJumps qR la else 0
    let c := runLazyPubSess ℓ Pt C Dh encPt encT lam
      (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
      (realTrStep ℓ Pt C Dh encPt encT idOf lam jp jp)
      (realChStep ℓ Pt C Dh encPt encT idOf lam jp jp)
      (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la)
      (realCrStep ℓ Pt C Dh encPt encT lam)
      (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jp jp la)
      (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jp jp la) (toFsTag g)
    c.cost ≤ routerStepB qR (toFsTag g) + 32000 ∧ c.queries (fun _ => 1) (fun _ => 0) = 0 := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hjPos : (if stage then authHopCutoff maxForwardJumps qR la else 0) ≤ qR + 25002 := by
    dsimp [authHopCutoff]; rw [hmfj]; split_ifs <;> omega
  have hInitR : (initRealSessComp ℓ Pt C Dh encPt encT idOf lam).cost ≤ 150 ∧
      (initRealSessComp ℓ Pt C Dh encPt encT idOf lam).queries (fun _ => 1) (fun _ => 0) = 0 := by
    have := initHybSessStExpr_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ
    dsimp only [initRealSessComp, fsaeadHeaderIface, atomicSamplers, ReductionDsl.unifSamplers]
    simp only [Comp.cost, Expr.cost, Comp.queries]; exact ⟨by omega, trivial⟩
  have ⟨hTrB, hChB⟩ := transmitOrChallenge_tight C ℓ encT idOf (I₀ := I₀PR Pt C ℓ encT)
    (sC := prgSC) (sO := fun _ => 0) (qC := Empty.elim) (w := Empty.elim)
    (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (fun _ => by omega) hjPos hjPos
    (fun a => Comp.sample (I := (I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ)) (Sum.inl (Sum.inr ())) a)
    (some fun x => Comp.sample (I := (I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ))
      (Sum.inl (Sum.inr ())) (.fst x))
    (fun _ => ⟨ub_sample_3m, rfl, by dsimp [compSimpleOvh]; omega, by dsimp [Comp.queries]; omega,
      by dsimp [Comp.queries]; omega⟩)
    (fun _ => ⟨ub_fst_sample_le, rfl, by dsimp [compSimpleOvh]; omega,
      by dsimp [Comp.queries]; omega, by dsimp [Comp.queries]; omega⟩)
  have ⟨hDlB, hIjB⟩ := deliverOrInject_tight C ℓ encT idOf (I₀ := I₀PR Pt C ℓ encT)
    (sC := prgSC) (sO := fun _ => 0) (qC := Empty.elim) (w := Empty.elim)
    (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (fun _ => by omega)
    (le_refl (2 * qR + 4)) hjPos hjPos la
    (some fun _ => Comp.ret (O := HOpsR Pt C ℓ encT idOf)
      (I := (I₀PR Pt C ℓ encT).withSamp (HSampR Pt ℓ)) .none)
    (fun _ => ⟨by dsimp [compCostBoundUB, exprCostBoundUB]; omega, rfl,
      by dsimp [compSimpleOvh]; omega, by dsimp [Comp.queries]; omega,
      by dsimp [Comp.queries]; omega⟩)
  have hRCs := realCsStep_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ (2 * qR + 4) la (fun _ => 1)
  exact runLazyPubSess_cost_queries ℓ Pt C Dh encPt encT lam hℓ _ _ _ _ _ _ _
    (routerStepB qR) (fun _ => 1) hInitR
    (by dsimp only [realTrStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (realStep_bind_cq ℓ Pt C Dh encPt encT idOf lam hℓ (fun _ => 1) _
            (by dsimp [exprCostBoundUB]; omega) _ hTrB.1))
    (by dsimp only [realChStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (realStep_bind_cq ℓ Pt C Dh encPt encT idOf lam hℓ (fun _ => 1) _
            (by dsimp [exprCostBoundUB]; omega) _ hChB.1))
    ⟨hRCs.1.trans (by dsimp [routerStepB]; omega), hRCs.2⟩
    ⟨by dsimp [realCrStep, Comp.cost, Expr.cost, routerStepB]; omega, rfl⟩
    (by dsimp only [realDlStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (realStep_bind_cq ℓ Pt C Dh encPt encT idOf lam hℓ (fun _ => 1) _
            (by dsimp [exprCostBoundUB]; omega) _ hDlB.1))
    (by dsimp only [realIjStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (realStep_bind_cq ℓ Pt C Dh encPt encT idOf lam hℓ (fun _ => 1) _
            (by dsimp [exprCostBoundUB]; omega) _ hIjB.1))
    (toFsTag g)

private theorem routerSlotLazy_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (qR : ℕ) (g : FSHdrTag) :
    let N := authHopCutoff maxForwardJumps qR la
    let c := runLazyPubSess ℓ Pt C Dh encPt encT lam
      (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam)
      (slotTrStep ℓ Pt C Dh encPt encT idOf lam stage (2 * qR + 4) N)
      (slotChStep ℓ Pt C Dh encPt encT idOf lam stage (2 * qR + 4) N)
      (slotCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la)
      (slotCrStep ℓ Pt C Dh encPt encT lam)
      (slotDlStep ℓ Pt C Dh encPt encT idOf lam stage (2 * qR + 4) N la)
      (slotIjStep ℓ Pt C Dh encPt encT idOf lam stage (2 * qR + 4) N la) (toFsTag g)
    c.cost ≤ routerStepB qR (toFsTag g) + 32000 ∧ c.queries (fun _ => 1) (fun _ => 0) = 0 := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN : authHopCutoff maxForwardJumps qR la ≤ qR + 25002 := by
    dsimp [authHopCutoff]; rw [hmfj]; split_ifs <;> omega
  have hInitS : (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam).cost ≤ 150 ∧
      (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam).queries (fun _ => 1) (fun _ => 0) = 0 := by
    have := initHybSessStExpr_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ
    dsimp only [initSlotSessComp, emptySaltSlotAtomExpr, fsaeadHeaderIface, atomicSamplers,
      ReductionDsl.unifSamplers]
    simp only [Comp.cost, Expr.cost, Comp.queries]; exact ⟨by omega, trivial⟩
  have ⟨hTrB, hChB⟩ := transmitOrChallenge_tight C ℓ encT idOf (I₀ := slotI₀S Pt C ℓ encT)
    (sC := multiSC) (sO := multiSampOvh (Pt := Pt) (C := C) (ℓ := ℓ) (encT := encT))
    (qC := multiQC) (w := fun _ => 1)
    (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega)
    (fun _ => by dsimp [multiSampOvh]; omega) hN hN
    (@slotSIdeal Pt _ C ℓ encT idOf) (some (@slotSEnc Pt _ C ℓ encT idOf))
    (fun _ => ⟨ub_sample_3m, rfl, by dsimp [slotSIdeal, compSimpleOvh]; omega,
      by dsimp [slotSIdeal, Comp.queries]; omega,
      by dsimp [slotSIdeal, Comp.queries, multiSampOvh]; omega⟩)
    (fun x => ⟨ub_slotSEnc_le (exprCostBoundUB_renameM hybOpCU _ x), rfl,
      by dsimp [slotSEnc, slotSIdeal, compSimpleOvh]; omega,
      by dsimp [slotSEnc, slotSIdeal, Comp.queries]; omega,
      by dsimp [slotSEnc, slotSIdeal, Comp.queries, multiSampOvh]; omega⟩)
  have ⟨hDlB, hIjB⟩ := deliverOrInject_tight C ℓ encT idOf (I₀ := slotI₀S Pt C ℓ encT)
    (sC := multiSC) (sO := multiSampOvh (Pt := Pt) (C := C) (ℓ := ℓ) (encT := encT))
    (qC := multiQC) (w := fun _ => 1)
    (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega)
    (fun _ => by dsimp [multiSampOvh]; omega) (le_refl (2 * qR + 4)) hN hN la
    (some (@slotSDec Pt _ C ℓ encT idOf))
    (fun _ => ⟨Nat.add_le_add_left (by decide) _, rfl, by dsimp [slotSDec, compSimpleOvh]; omega,
      by dsimp [slotSDec, Comp.queries]; omega, by dsimp [slotSDec, Comp.queries]; omega⟩)
  have hSCs : (slotCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la).cost ≤ 6000 + 400 * qR ∧
      (slotCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la).queries (fun _ => 1) (fun _ => 0) = 0 := by
    have hRCs := realCsStep_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ (2 * qR + 4) la (fun _ => 1)
    dsimp only [slotCsStep]; simp only [Comp.cost, Expr.cost, Comp.queries]
    rw [comp_renameM_cost, comp_renameM_queries, hRCs.2]; exact ⟨by omega, by omega⟩
  exact runLazyPubSess_cost_queries ℓ Pt C Dh encPt encT lam hℓ _ _ _ _ _ _ _
    (routerStepB qR) (fun _ => 1) hInitS
    (by dsimp only [slotTrStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (slotBind_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage (2 * qR + 4) (fun _ => 1) _
            hTrB))
    (by dsimp only [slotChStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (slotBind_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage (2 * qR + 4) (fun _ => 1) _
            hChB))
    hSCs ⟨by dsimp [slotCrStep, Comp.cost, Expr.cost, routerStepB]; omega, rfl⟩
    (by dsimp only [slotDlStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (slotBind_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage (2 * qR + 4) (fun _ => 1) _
            hDlB))
    (by dsimp only [slotIjStep]
        exact And.imp_left (fun h => h.trans (by dsimp [routerStepB]; omega))
          (slotBind_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage (2 * qR + 4) (fun _ => 1) _
            hIjB))
    (toFsTag g)

private lemma add_max_eq (a b c : ℕ) : a + max b c = max (a + b) (a + c) := by omega
private lemma max_add_eq (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega

theorem routerQueryMacro_cost_queries (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) {j qep qR B0 : ℕ}
    (hj : j ≤ (qep + 2) * B0 + B0 * B0) (g : FSHdrTag) :
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g).cost + 10 ≤
      3 * (fsMultiQueryC qep qR B0 g / 3) + 76000000 ∧
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  have hbj := bits_j_le_qep_B0 hj
  have hInitE := initHybSessStExpr_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ
  have ⟨hRL1, hRL2⟩ := routerRealLazy_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage la qR g
  have ⟨hSL1, hSL2⟩ := routerSlotLazy_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage la qR g
  have hqC : (fsaeadHeaderIface ℓ Pt).qCost (toFsTag g) ≤ 150000 := by
    cases g <;> (dsimp [toFsTag, fsaeadHeaderIface]; omega)
  have hRHS : fsMultiQueryC qep qR B0 g + 75999995 ≤
      3 * (fsMultiQueryC qep qR B0 g / 3) + 76000000 := by omega
  refine ⟨Nat.le_trans ?_ hRHS, ?_⟩
  · cases stage <;> cases g <;>
      (dsimp only [routerQueryMacro, toFsTag, routerStepB] at hRL1 hSL1 hqC ⊢
       simp only [fsMultiQueryC_tr, fsMultiQueryC_ch, fsMultiQueryC_cs, fsMultiQueryC_cr,
         fsMultiQueryC_dl, fsMultiQueryC_ij, Bool.false_eq_true, ite_true, ite_false,
         Comp.cost, Expr.cost] at hRL1 hSL1 hqC ⊢
       repeat rw [comp_renameM_cost]
       simp only [add_max_eq, max_add_eq, max_le_iff]
       repeat' constructor <;> omega)
  · cases stage <;> cases g <;>
      (dsimp only [routerQueryMacro]
       simp only [toFsTag, Bool.false_eq_true, ite_true, ite_false, Comp.queries] at hRL2 hSL2 ⊢
       repeat rw [comp_renameM_queries]
       rw [hRL2]; try rw [hSL2]
       simp only [max_le_iff]; repeat' constructor <;> omega)

end StepCostBounds

end RouterCostBounds

section GRedBoundedProofs

private theorem ckaOpMacro_cost_le_local (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (B0 : ℕ) (o : CryptoGames.CKA.CKAOp) :
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o).cost + 1 ≤ ckaOpC B0 o := by
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.ckaInitAExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.ckaInitBExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.ckaSendExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.ckaRecvExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.prngInitExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.prngUpExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.fsInitSendExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.fsInitRecvExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.fsSendExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.eqPtExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.eqEExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.lamIExpr_cost ℓ Pt C Dh encPt encT lam
  have := Computational.Proofs.ReductionDsl.Fig8Atomic.defaultEExpr_cost ℓ Pt C Dh encPt encT lam
  cases o with
  | fsReceive B' =>
    have := Computational.Proofs.ReductionDsl.Fig8Atomic.fsRecvExpr_cost ℓ Pt C Dh encPt encT lam B0 B'
    simp only [ckaOpMacro, ckaOpC]; omega
  | _ => simp only [ckaOpMacro, ckaOpC]; omega

private theorem bits_ratchetCostBudget_le (q qep : ℕ) :
    bits (ratchetCostBudget q qep) ≤ 32 + 2 * q + bits qep := by
  open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_mul_le) in
  open Computational.Proofs.ReductionDsl.Fig8WeightedParts (bits_le_add_one) in
  have hmfj : maxForwardJumps = 25000 := rfl
  have hbq1 : 1 ≤ bits qep := ReductionDsl.one_le_bits qep
  have hle : ratchetCostBudget q qep ≤ (4096 * 25001) * ((q + 1) * ((q + 1) * bits qep)) := by
    unfold ratchetCostBudget; rw [hmfj]; nlinarith
  have := (bits_mono hle).trans (bits_mul_le (4096 * 25001) ((q + 1) * ((q + 1) * bits qep)))
  have := bits_mul_le (q + 1) ((q + 1) * bits qep); have := bits_mul_le (q + 1) (bits qep)
  have := bits_le_add_one (q + 1); have := bits_le_add_one (bits qep)
  have : bits (4096 * 25001) = 27 := by decide
  omega

private theorem red_totalQueries_const_mul {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C_game : GameCodec S G}
    {rIn aIn aOut out : Ty S} (K : ℕ) (R : CostedReduction O I G C_game rIn aIn aOut out) (q : ℕ) :
    R.totalQueries (fun _ => K) (fun _ => 0) q = K * R.totalQueries (fun _ => 1) (fun _ => 0) q := by
  unfold CostedReduction.totalQueries
  rw [comp_queries_const_mul K R.init, comp_queries_const_mul K R.handle,
    comp_queries_const_mul K R.finish]
  ring

private theorem multi_totalCost_arith {q qep qOut tc₁ Q₁ N : ℕ}
    (hqOut : qOut ≤ 2 * q) (hQ₁ : Q₁ ≤ qOut) (htc₁ : tc₁ ≤ (q + 1) * fig8AtomicStepBound q qep)
    (h3N : 3 * N ≤ 524288 + 128 * bits (ratchetCostBudget q qep)) (tc₂ : ℕ)
    (htc₂ : 2 * tc₂ ≤ 7 * tc₁ + 2 * 10 + 60 + 28 * q + 2 * (76000000 * Q₁) + 96 * N * Q₁) :
    tc₂ ≤ ratchetCostBudget q qep := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hbB := bits_ratchetCostBudget_le q qep
  have h96N : 96 * N ≤ 16908288 + 8192 * q + 4096 * bits qep := by omega
  have h96NQ : 96 * N * Q₁ ≤ (16908288 + 8192 * q + 4096 * bits qep) * (2 * q) :=
    Nat.mul_le_mul h96N (hQ₁.trans hqOut)
  have hExQ : 2 * (76000000 * Q₁) ≤ 304000000 * q := by omega
  have hStep : fig8AtomicStepBound q qep =
      3100180 * (q + 1) + 3 * (q + 1) * bits qep + 200 * bits qep + 25000000 := by
    unfold fig8AtomicStepBound; dsimp only; rw [hmfj]; ring
  have hBud : 2 * ratchetCostBudget q qep =
      204800000 * (q + 1) ^ 2 + 8192 * (q + 1) ^ 2 * bits qep := by
    unfold ratchetCostBudget; rw [hmfj]; ring
  rw [hStep] at htc₁
  suffices h2 : 2 * tc₂ ≤ 2 * ratchetCostBudget q qep by omega
  rw [hBud]; generalize bits qep = bq at htc₁ h96NQ ⊢
  cases q with
  | zero => nlinarith
  | succ q => have := Nat.zero_le (q * bq); have := Nat.zero_le (q ^ 2 * bq); nlinarith

private theorem compileFsMulti_dflt_cost_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {κ : Type} {G : OracleSpec κ} {C_game : GameCodec (atomicSig ℓ Pt) G}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {lam : Pt} (hcc : C_game.codecCost ≤ 1000) (q qep : ℕ) :
    ((Expr.unit (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Γ := [])).cost + 3) +
      q * max (fsaeadHeaderIface ℓ Pt).uCost
        ((@Expr.inl _ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt .unit) C_game.R .none).cost +
          3 + C_game.codecCost) +
      ((Expr.bool (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Γ := []) false).cost + 1) ≤
      ratchetCostBudget q qep := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hm : max (fsaeadHeaderIface ℓ Pt).uCost
      ((@Expr.inl _ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt .unit) C_game.R .none).cost +
        3 + C_game.codecCost) ≤ 1010 := by
    dsimp [fsaeadHeaderIface, Expr.cost]; omega
  have hmul := Nat.mul_le_mul_left q hm
  have hBud : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudget q qep := by
    unfold ratchetCostBudget; rw [hmfj]
    calc 102400000 * (q + 1) ^ 2 = 2 ^ 12 * (q + 1) ^ 2 * 25000 := by ring
      _ ≤ 2 ^ 12 * (q + 1) ^ 2 * (25000 + bits qep) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right 25000 _)
  have hsq : q + 1 ≤ (q + 1) ^ 2 := by nlinarith
  dsimp only [fsaeadHeaderIface, Expr.cost] at hmul ⊢; omega

end GRedBoundedProofs

section RouterPublicTheorems

set_option linter.unusedSectionVars false

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "MultiAdIfaceR" =>
  (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
local notation "SmSpecR" =>
  (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
local notation "SmSpecDFR" =>
  (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
local notation "PrngCodecR" =>
  (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "PrngCodecDFR" =>
  (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))

private theorem compileFsMulti_gRedBounded_aux (stage la : Bool) (j qep qR B0 : ℕ)
    {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    {dfltR_ctx : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.unit, C₂.Q] C₂.R}
    {rTy : Ty (atomicSig ℓ Pt)}
    (A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      MultiAdIfaceR G C₁ .unit .unit .bool .bool)
    (q qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish + 100000 ≤
          fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle + 200000 ≤
        fig8AtomicStepBound q qep)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) (hqOut : qOut ≤ 2 * q)
    (hListM : compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50)
    (hSplitC : A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost + 46 ≤ 100000)
    (hAdaptC : A.adaptQ.cost + A.adaptR.cost + C₂.codecCost + 28 ≤ 200000)
    (hcc : C₂.codecCost ≤ 1000)
    (hSizePos : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 →
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        (compilePureAuxRed
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) A R)).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hIo : ReductionDsl.IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) C₂)
    (hdfltRCost : dfltR_ctx.cost =
      (@Expr.inl _ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt .unit) C₂.R .none).cost := by rfl)
    (hdfltRSize : dfltR_ctx.size =
      (@Expr.inl _ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt .unit) rTy .none).size := by rfl) :
    GRedBounded
      (if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          (compilePureAuxRed
            (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) A R)
       else
        { σ := .unit
          init := .ret (.pair .unit .unit)
          handle := .ret (.pair dfltR_ctx .unit)
          finish := .ret (.bool false) })
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
  let R' := compilePureAuxRed M A R
  have hQ' : R'.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut :=
    (compilePureAuxRed_totalQueries_le M A R (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => by cases s <;> rfl)
      (fun g => by cases g <;> (dsimp [M, fsMultiPureAuxBundle, Comp.queries]; omega)) q).trans hQ
  let R_inner := substQueryRed
    (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR) R'
  refine ite_fallback_gRedBounded R_inner _ _ _ _ _ _ q qOut _
    (fun ⟨hℓ, hj, _⟩ => ?_)
    (compileFsMulti_dflt_cost_le (C_game := C₂) hcc q qep) hSizePos
    (compileFsMulti_dflt_size_le (rTy := rTy) (uTy := .unit))
    (fun ⟨hℓ, hj, _⟩ =>
      (substQueryRed_totalQueries_le
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        (fun _ => 1) (fun _ => 1) (fun _ {_} _ => rfl)
        (fun g => (routerQueryMacro_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage la hj g).2)
        R' q).trans hQ')
    (atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam) (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt) (ReductionDsl.atomicFig8Ops_noTbl ℓ Pt C Dh encPt encT lam)
    hIo rfl rfl hdfltRCost hdfltRSize
  have htc₁ : R'.totalCost q ≤ (q + 1) * fig8AtomicStepBound q qep := by
    refine (compilePureAuxRed_totalCost_le M A R (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckaOpMacro_cost_le_local ℓ Pt C Dh encPt encT idOf lam hℓ B0)
      (fun s => by
        cases s <;>
          (dsimp [M, fsMultiPureAuxBundle, fsMultiSampMacro, fsaeadMultiAtomicIface,
            atomicSamplers, ReductionDsl.unifSamplers, ckaSampC, Comp.cost, Expr.cost,
            AtomicUnifBase.cost]; omega))
      (fun g => by
        cases g <;>
          (dsimp [M, fsMultiPureAuxBundle, fsaeadMultiAtomicIface]
           simp only [Comp.cost, Expr.cost, fsMultiQueryC_tr, fsMultiQueryC_ch,
             fsMultiQueryC_cs, fsMultiQueryC_cr, fsMultiQueryC_dl, fsMultiQueryC_ij]; omega)) q).trans ?_
    have huC : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).uCost = 1 := rfl
    have : 200000 ≤ fig8AtomicStepBound q qep := by unfold fig8AtomicStepBound; dsimp only; omega
    have hmax : max (fsaeadMultiAtomicIface ℓ Pt qep qR B0).uCost
        (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle +
          A.adaptQ.cost + A.adaptR.cost + C₂.codecCost + 28) ≤
        fig8AtomicStepBound q qep := max_le (by omega) (by omega)
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left q hmax) _) _).trans ?_
    have hrng : (q + 1) * fig8AtomicStepBound q qep =
        fig8AtomicStepBound q qep + q * fig8AtomicStepBound q qep := by ring
    rw [hrng]; omega
  have h3N : 3 * (compListMNodes R'.init + compListMNodes R'.handle + compListMNodes R'.finish) ≤
      524288 + 128 * bits (ratchetCostBudget q qep) := by
    have hSL : ∀ s, compListMNodes (M.sampMacro s) = 0 := fun s => by cases s <;> rfl
    have hQL : ∀ g, compListMNodes (M.queryMacro g) = 0 := fun g => by cases g <;> rfl
    have hLi : compListMNodes R'.init ≤ compListMNodes R.init := by
      dsimp [R', compilePureAuxRed, Comp.wkTop2]; simp only [compListMNodes_renameM, zero_add]
      exact compListMNodes_compilePureAuxComp_le M hSL hQL R.init
    have hLh : compListMNodes R'.handle ≤ compListMNodes R.handle := by
      dsimp [R', compilePureAuxRed, Comp.wkTop3]; simp only [compListMNodes_renameM, zero_add]
      exact compListMNodes_compilePureAuxComp_le M hSL hQL R.handle
    have hLf : compListMNodes R'.finish ≤ compListMNodes R.finish := by
      dsimp [R', compilePureAuxRed, Comp.wkTop3]; simp only [compListMNodes_renameM, zero_add]
      exact compListMNodes_compilePureAuxComp_le M hSL hQL R.finish
    omega
  have hSub : 2 * R_inner.totalCost q ≤ _ := substQueryRed_totalCost_le
    (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR)
    (fun _ => 76000000) (by dsimp [fsaeadHeaderIface, fsaeadMultiAtomicIface]; omega)
    (fun s => by
      rcases s with _ | N | (_ | _) <;>
        (dsimp [fsaeadMultiAtomicIface, atomicSamplers, ReductionDsl.unifSamplers,
          AtomicUnifBase.cost]
         try have := ReductionDsl.one_le_bits N
         omega))
    (fun s {_} e => by dsimp [Comp.cost, fsaeadHeaderIface, fsaeadMultiAtomicIface]; omega)
    (fun g => (routerQueryMacro_cost_queries ℓ Pt C Dh encPt encT idOf lam hℓ stage la hj g).1) R' q
  have hQM := red_totalQueries_const_mul 76000000 R' q
  have hrInit : (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).cost ≤ 10 := by
    dsimp [initRouterStExpr, Expr.cost]; omega
  exact multi_totalCost_arith hqOut hQ' htc₁ h3N (R_inner.totalCost q) (by omega)

/-- `GRedBounded` within `ratchetCostBudget q qep` for `compileFsMultiAtomic`. -/
theorem compileFsMultiAtomic_gRedBounded (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      MultiAdIfaceR SmSpecR PrngCodecR .unit .unit .bool .bool)
    (q qOut : ℕ)
    (hB0 : B0 ≤ (2 * q + 2) * (maxForwardJumps + 1))
    (hparts : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish + 100000 ≤
          fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle + 200000 ≤
        fig8AtomicStepBound q qep)
    (hSize : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.finish + 400 ≤
        1400000 + 585 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hqOut : qOut ≤ 2 * q := by omega)
    (hListM : compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 :=
      by simp [compListMNodes])
    (hqCount : compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 :=
      by simp [compQueryCount])
    (hqR : qR ≤ 2 * q + 2 := by omega) :
    GRedBounded (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  let _ := hB0; let _ := hqR; unfold compileFsMultiAtomic
  let A := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  exact compileFsMulti_gRedBounded_aux ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0
    (rTy := .unit) A R q qOut hparts hQ hqOut hListM
    (by have hsp := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn_cost
          ℓ Pt C Dh encPt encT idOf lam
        change A.splitIn.cost ≤ _ at hsp
        have : A.adaptAIn.cost ≤ 10 := by dsimp [A, ckaToFig8Adapters, Expr.cost]; omega
        have : A.adaptAOut.cost ≤ 10 := by dsimp [A, ckaToFig8Adapters, Expr.cost]; omega
        have : A.adaptOut.cost ≤ 10 := by dsimp [A, ckaToFig8Adapters, Expr.cost]; omega
        omega)
    (by have hq := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ_cost
          ℓ Pt C Dh encPt encT lam
        have hr := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptR_cost
          ℓ Pt C Dh encPt encT lam
        change A.adaptQ.cost ≤ _ at hq; change A.adaptR.cost ≤ _ at hr
        have hcc : (fig8SmCodec ℓ Pt).codecCost ≤ 1000 := by
          dsimp [fig8SmCodec, GameCodec.codecCost, Expr.cost]; omega
        change A.adaptQ.cost + A.adaptR.cost + (fig8SmCodec ℓ Pt).codecCost + 28 ≤ 200000
        omega)
    (by dsimp [fig8SmCodec, GameCodec.codecCost, Expr.cost]; omega)
    (fun hP => compileFsMulti_size_le_aux ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 q A
      (by have hs : A.splitIn.size ≤ 75 := fig8SplitIn_size ℓ Pt C Dh encPt encT idOf lam
          have hq : A.adaptQ.size ≤ 45 := fig8AdaptQ_size ℓ Pt C Dh encPt encT lam
          have hr : A.adaptR.size ≤ 150 := fig8AdaptR_size ℓ Pt C Dh encPt encT lam
          have h1 : A.adaptAIn.size = 1 := rfl; have h2 : A.adaptAOut.size = 1 := rfl
          have h3 : A.adaptOut.size = 1 := rfl
          change A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
            A.adaptAOut.size + A.adaptOut.size ≤ 340
          omega)
      R (hSize.trans (by omega)) hP hListM hqCount)
    (by session_io)

/-- `GRedBounded` within `ratchetCostBudget q qep` for `compileFsMultiDFAtomic`. -/
theorem compileFsMultiDFAtomic_gRedBounded (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      MultiAdIfaceR SmSpecDFR PrngCodecDFR .unit .unit .bool .bool)
    (q qOut : ℕ)
    (hB0 : B0 ≤ (2 * q + 2) * (maxForwardJumps + 1))
    (hparts : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish + 100000 ≤
          fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle + 200000 ≤
        fig8AtomicStepBound q qep)
    (hSize : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.finish + 400 ≤
        1400000 + 810 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hqOut : qOut ≤ 2 * q := by omega)
    (hListM : compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 :=
      by simp [compListMNodes])
    (hqCount : compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 :=
      by simp [compQueryCount])
    (hqR : qR ≤ 2 * q + 2 := by omega) :
    GRedBounded (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  let _ := hB0; let _ := hqR; unfold compileFsMultiDFAtomic
  let A := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  exact compileFsMulti_gRedBounded_aux ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0
    (rTy := .unit) A R q qOut hparts hQ hqOut hListM
    (by have hsp := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn_cost
          ℓ Pt C Dh encPt encT idOf lam
        change A.splitIn.cost ≤ _ at hsp
        have : A.adaptAIn.cost ≤ 10 := by dsimp [A, ckaDFToFig8Adapters, Expr.cost]; omega
        have : A.adaptAOut.cost ≤ 10 := by dsimp [A, ckaDFToFig8Adapters, Expr.cost]; omega
        have : A.adaptOut.cost ≤ 10 := by dsimp [A, ckaDFToFig8Adapters, Expr.cost]; omega
        omega)
    (by have hq := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQDF_cost
          ℓ Pt C Dh encPt encT lam
        have hr := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptRDF_cost
          ℓ Pt C Dh encPt encT lam
        change A.adaptQ.cost ≤ _ at hq; change A.adaptR.cost ≤ _ at hr
        have hcc : (fig8SmCodecDF ℓ Pt).codecCost ≤ 1000 := by
          dsimp [fig8SmCodecDF, GameCodec.codecCost, Expr.cost]; omega
        change A.adaptQ.cost + A.adaptR.cost + (fig8SmCodecDF ℓ Pt).codecCost + 28 ≤ 200000
        omega)
    (by dsimp [fig8SmCodecDF, GameCodec.codecCost, Expr.cost]; omega)
    (fun hP => compileFsMulti_size_le_aux ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 q A
      (by have hs : A.splitIn.size ≤ 75 := fig8SplitIn_size ℓ Pt C Dh encPt encT idOf lam
          have hq : A.adaptQ.size ≤ 60 := fig8AdaptQDF_size ℓ Pt C Dh encPt encT lam
          have hr : A.adaptR.size ≤ 200 := fig8AdaptRDF_size ℓ Pt C Dh encPt encT lam
          have h1 : A.adaptAIn.size = 1 := rfl; have h2 : A.adaptAOut.size = 1 := rfl
          have h3 : A.adaptOut.size = 1 := rfl
          change A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
            A.adaptAOut.size + A.adaptOut.size ≤ 340
          omega)
      R hSize hP hListM hqCount)
    (by session_io)

end RouterPublicTheorems

end Computational.Proofs.SessionCostedFig8.BundlesMultiFsRouterCostB
