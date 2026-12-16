/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import OuterDFHCost / OuterDFSimHCosts appear in public signatures
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBoundsShifted
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds
import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost

/-!
# `OuterDFSimHCosts`: per-phase `hCost` for all `OuterDF` reductions (`#53–#59`)

**Not trusted.** Discharges `OuterDFHCost` (`R_re.{init,handle,finish}.cost ≤ outerPhaseCostCap q =
2 ^ 40 * (q + 2)`) for all 7 lifted `DeliverForge` reduction families of
`v1SessionRedsHaltedClamped` (`challSimDF`, `B_cka2/3`, `B_prng2/3`, `B_fs2/3`, `B_cka_u`,
`B_prng_u`, `B_fs_u`).

* `§1` bridges `PureAuxMacroLift.compCostW` to `AstMetric.astCompW` (all-`q` `init`/`finish`) and
  `AstMetric.astCompM` (`q = 0` `handle`), discharged by `AstTactic.auto_ast`, plus the `q ≥ 1`
  `handle.cost` extractor `handle_cost_le_of_totalCost` from public `GRedBounded`.
* `§2` compiler phase-cost lifts for `compile{Sm,Cka,Prng,FsMulti}DFAtomic`.
* `§3` per-family `auto_ast` bounds and `§4` exported `outerDFHCost_*` theorems.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicUnifBase Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  atomicFig8Ops atomicSamplers atomicSig bits ckaTargetIface fig8SmIfaceDF fsaeadHeaderIface
  prngTargetIface)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHCost

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompW
  astExprM astExprW)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaQueryC ckaSampC prngQueryC
  smOpC smQueryC smSampC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  callAdaptR_cost compCostW compilePureAuxComp_cost_le compilePureAuxComp_queries_le
  compilePureAuxRed exprCostW)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  compileCkaDFAtomic compilePrngDFAtomic compileSmDFAtomic fig8AdaptQDF_cost fig8AdaptRDF_cost
  fig8CkaOpsShallow fig8SmOpsShallow fig8SplitIn_cost prngPureAuxBundle smDFPureAuxBundle
  smOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  fsMultiPureAuxBundle fsMultiQueryC fsMultiQueryC_ch fsMultiQueryC_cr fsMultiQueryC_cs
  fsMultiQueryC_dl fsMultiQueryC_ij fsMultiQueryC_tr fsaeadMultiAtomicIface initRouterStExpr
  routerQueryMacro substQueryComp_cost_le substQueryRed)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  challSimDF'PaperAtomicProg_gRedBounded redCKAAuthDFCasePaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg_gRedBounded redPRNGAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg_gRedBounded)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsShifted
  (redCKAAuthDFShiftedDir2PaperAtomicProg redCKAAuthDFShiftedPaperAtomicProg
   redPRNGAuthDFShiftedDir2PaperAtomicProg redPRNGAuthDFShiftedPaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyPrngDFShallowProg dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redCKAAuthDFPaperBucketProg_parts_le redPRNGAuthDFPaperBucketHybridAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg_gRedBounded)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds
  (redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded
   redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded
   redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  coinBranchRed_compCostW redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (ckaOpMacro_cost_le
  const_le_fig8AtomicStepBound)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampDFFsRed
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (PhaseLe PhaseLe.mono
  fig8AtomicStepBound_mono fig8SrcCap fig8_hCost_of_phaseLe fig8_q_lt_of_slice
  twenty_fig8SrcCap_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPhaseCostCap)

/-! ## §1. `AstMetric` bridges for `compCostW` and `GRedBounded` `handle.cost` shortcut -/

section AstBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}

private def natSumSpec (I : Iface S T) (opNat : O.Op → ℕ := fun _ => 0) : AstCostSpec S O I where
  cNat n := n; cMulK k := k; cDivK k := k; cModK k := k; cOp := opNat

private def q0CheckSpec (I : Iface S T) (opNat : O.Op → ℕ := fun _ => 0) :
    AstCostSpec S O I where
  cNat n := n; cMulK k := k; cDivK k := k; cModK k := k; cOp := opNat
  cAppendL k := 10 ^ 9 * (k - 1); cFindB k := 10 ^ 9 * (k - 1); cAnyB k := 10 ^ 9 * (k - 1)
  cMapB k := 10 ^ 9 * (k - 1); cFoldrB k := 10 ^ 9 * (k - 1); cIter k := 10 ^ 9 * (k - 1)
  cFindM k := 10 ^ 9 * (k - 1); cAnyM k := 10 ^ 9 * (k - 1); cMapM k := 10 ^ 9 * (k - 1)
  cConsumeFirstM k := 10 ^ 9 * (k - 1); cFoldM k := 10 ^ 9 * (k - 1)

private def unitSpec (I : Iface S T) : AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat _ := 1; cNone := 1; cNil := 1; cOp _ := 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK _ := 1; cDivK _ := 1; cModK _ := 1; cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1
  cPair := 1; cCons := 1; cTake := 1; cTget := 1; cLetE := 1; cAppendL _ := 1; cFindB _ := 1
  cAnyB _ := 1; cMapB _ := 1; cFoldrB _ := 1; cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1; cSample _ := 1; cQuery _ := 1
  cIter _ := 1; cFindM _ := 1; cAnyM _ := 1; cMapM _ := 1; cConsumeFirstM _ := 1; cFoldM _ := 1

private def compCostWCapSpec (I : Iface S T) (opCap : O.Op → ℕ) (sCap qCap B : ℕ) :
    AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat _ := B; cNone := 1; cNil := 1; cOp := opCap
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK _ := B; cDivK _ := B; cModK _ := B; cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1
  cPair := 1; cCons := 1; cTake := 1; cTget := 64; cLetE := 1
  cAppendL k := k + 1; cFindB k := k + 1; cAnyB k := k + 1; cMapB k := k + 1; cFoldrB k := k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 128
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample _ := sCap; cQuery _ := qCap
  cIter k := k + 1; cFindM k := k + 1; cAnyM k := k + 1; cMapM k := k + 1
  cConsumeFirstM k := k + 1; cFoldM k := k + 1

private theorem bits_le_220_of_le (x : ℕ) (hx : x ≤ 2 ^ 218) : bits x ≤ 220 := by
  have hpow : x < 2 ^ 219 := by
    have : (2 : ℕ) ^ 218 + 2 ^ 218 = 2 ^ 219 := by ring
    omega
  rw [ReductionDsl.bits]
  by_cases h0 : x = 0
  · simp [h0]
  · by_contra hge
    have hpow2 : 2 ^ 219 ≤ 2 ^ Nat.log 2 x := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.pow_log_le_self 2 h0
    omega

private theorem compCostW_eq_of_queries_zero {I : Iface S T} (opC : O.Op → ℕ)
    (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t)
    (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    compCostW opC sC qC c = compCostW opC sC (fun _ => 0) c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [Comp.queries] at hc
  | bind _ _ ih1 ih2 =>
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hc
    simp only [compCostW, ih1 hc.1, ih2 hc.2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.queries] at hc
    simp only [compCostW, ih1 (by omega), ih2 (by omega)]
  | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
  | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih =>
    simp only [Comp.queries, Nat.mul_eq_zero] at hc
    rcases hc with rfl | h <;> simp [compCostW, *]

private theorem exprCostW_le_astExprW_cap (I : Iface S T) (opC opCap opNat : O.Op → ℕ)
    (sCap qCap : ℕ) {M B : ℕ} (hM : ∀ x ≤ M, bits x ≤ B)
    (hop : ∀ o, opNat o ≤ M → opC o ≤ opCap o) {Γ t} (e : Expr O Γ t)
    (hov : astExprM (natSumSpec I opNat) e ≤ M) :
    exprCostW opC e ≤ astExprW (compCostWCapSpec I opCap sCap qCap B) e := by
  dsimp only [natSumSpec, compCostWCapSpec] at hov ⊢
  induction e with
  | var _ | unit | bool _ | none | nil => exact le_rfl
  | nat n => exact hM n hov
  | mulK k _ ih | divK k _ ih | modK k _ ih =>
    dsimp only [astExprM] at hov; have := ih (by omega); have := hM k (by omega)
    dsimp only [exprCostW, astExprW]; omega
  | op o _ ih =>
    dsimp only [astExprM] at hov; have := ih (by omega); have := hop o (by omega)
    dsimp only [exprCostW, astExprW]; omega
  | findB K _ _ i1 i2 | anyB K _ _ i1 i2 | mapB K _ _ i1 i2 =>
    dsimp only [astExprM] at hov; have := i1 (by omega)
    have := Nat.mul_le_mul_left K (i2 (by omega))
    dsimp only [exprCostW, astExprW]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | foldrB K _ _ _ i1 i2 i3 =>
    dsimp only [astExprM] at hov; have := i1 (by omega); have := i2 (by omega)
    have := Nat.mul_le_mul_left K (i3 (by omega))
    dsimp only [exprCostW, astExprW]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    dsimp only [astExprM] at hov; have := ih (by omega); dsimp only [exprCostW, astExprW]; omega
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2
  | appendL _ _ _ i1 i2 =>
    dsimp only [astExprM] at hov; have := i1 (by omega); have := i2 (by omega)
    dsimp only [exprCostW, astExprW]; omega
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
    dsimp only [astExprM] at hov; have := i1 (by omega); have := i2 (by omega)
    have := i3 (by omega); dsimp only [exprCostW, astExprW]; omega

private theorem compCostW_le_astCompW_cap {I : Iface S T} {opC opCap opNat : O.Op → ℕ}
    {sC : I.smp.Samp → ℕ} {qC : I.Tag → ℕ} {sCap qCap M B : ℕ}
    (hM : ∀ x ≤ M, bits x ≤ B) (hop : ∀ o, opNat o ≤ M → opC o ≤ opCap o)
    (hs : ∀ s, sC s ≤ sCap) (hq : ∀ g, qC g ≤ qCap) {Γ t} (c : Comp O I Γ t)
    (hov : astCompM (natSumSpec I opNat) c ≤ M) :
    compCostW opC sC qC c ≤ astCompW (compCostWCapSpec I opCap sCap qCap B) c := by
  have hex := fun {Γ t} (e : Expr O Γ t) =>
    exprCostW_le_astExprW_cap I opC opCap opNat sCap qCap hM hop e
  dsimp only [natSumSpec, compCostWCapSpec] at hex hov ⊢
  induction c with
  | ret e => dsimp only [astCompM] at hov; have := hex e (by omega); dsimp only [compCostW, astCompW]; omega
  | sample s e =>
    dsimp only [astCompM] at hov; have := hex e (by omega); have := hs s
    dsimp only [compCostW, astCompW]; omega
  | query g e =>
    dsimp only [astCompM] at hov; have := hex e (by omega); have := hq g
    dsimp only [compCostW, astCompW]; omega
  | bind _ _ i1 i2 =>
    dsimp only [astCompM] at hov; have := i1 (by omega); have := i2 (by omega)
    dsimp only [compCostW, astCompW]; omega
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    dsimp only [astCompM] at hov; have := hex e (by omega); have := i1 (by omega)
    have := i2 (by omega); dsimp only [compCostW, astCompW]; omega
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    dsimp only [astCompM] at hov; have := hex e (by omega)
    have := Nat.mul_le_mul_left K (ih (by omega))
    dsimp only [compCostW, astCompW]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM K l _ mk ih =>
    dsimp only [astCompM] at hov; have := hex l (by omega)
    have := Nat.mul_le_mul_left K (ih (by omega)); have := Nat.mul_le_mul_left K (hex mk (by omega))
    dsimp only [compCostW, astCompW]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | foldM K l z _ ih =>
    dsimp only [astCompM] at hov; have := hex l (by omega); have := hex z (by omega)
    have := Nat.mul_le_mul_left K (ih (by omega))
    dsimp only [compCostW, astCompW]; simp only [Nat.mul_add, Nat.mul_one]; omega

private theorem mul_le_of_le_one {K x : ℕ} (hK : K ≤ 1) : K * x ≤ x := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with rfl | rfl <;> simp

private theorem natSum_le_q0Check_expr (I : Iface S T) (opNat : O.Op → ℕ)
    {Γ t} (e : Expr O Γ t) :
    astExprM (natSumSpec I opNat) e ≤ astExprM (q0CheckSpec I opNat) e := by
  dsimp only [natSumSpec, q0CheckSpec]; induction e <;> dsimp only [astExprM] <;> omega

private theorem natSum_le_q0Check_comp (I : Iface S T) (opNat : O.Op → ℕ)
    {Γ t} (c : Comp O I Γ t) :
    astCompM (natSumSpec I opNat) c ≤ astCompM (q0CheckSpec I opNat) c := by
  have hex := fun {Γ t} (e : Expr O Γ t) => natSum_le_q0Check_expr I opNat e
  dsimp only [natSumSpec, q0CheckSpec] at hex ⊢
  induction c with
  | ret e | sample _ e | query _ e | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _
  | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _ =>
    dsimp only [astCompM]; have := hex e; omega
  | bind _ _ _ _ => dsimp only [astCompM]; omega
  | consumeFirstM _ l _ mk _ => dsimp only [astCompM]; have := hex l; have := hex mk; omega
  | foldM _ l z _ _ => dsimp only [astCompM]; have := hex l; have := hex z; omega

private theorem astExprW_cap_le_unit (I : Iface S T) (opCap opNat : O.Op → ℕ) (sCap qCap B U : ℕ)
    (hU : 256 ≤ U) (hB : B ≤ U) (hop : ∀ o, opCap o ≤ U) {Γ t} (e : Expr O Γ t)
    (hchk : astExprM (q0CheckSpec I opNat) e ≤ 10 ^ 8) :
    astExprW (compCostWCapSpec I opCap sCap qCap B) e ≤ U * astExprM (unitSpec I) e := by
  dsimp only [q0CheckSpec, compCostWCapSpec, unitSpec] at hchk ⊢
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => dsimp only [astExprW, astExprM]; omega
  | op o _ ih =>
    dsimp only [astExprM] at hchk; have := ih (by omega); have := hop o
    dsimp only [astExprW, astExprM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | findB K _ b i1 i2 | anyB K _ b i1 i2 | mapB K _ b i1 i2 =>
    dsimp only [astExprM] at hchk; have := i1 (by omega); have := i2 (by omega)
    have hm := mul_le_of_le_one (K := K)
      (x := astExprW (compCostWCapSpec I opCap sCap qCap B) b) (by omega)
    dsimp only [compCostWCapSpec] at hm
    dsimp only [astExprW, astExprM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | foldrB K _ _ c i1 i2 i3 =>
    dsimp only [astExprM] at hchk; have := i1 (by omega); have := i2 (by omega); have := i3 (by omega)
    have hm := mul_le_of_le_one (K := K)
      (x := astExprW (compCostWCapSpec I opCap sCap qCap B) c) (by omega)
    dsimp only [compCostWCapSpec] at hm
    dsimp only [astExprW, astExprM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
    dsimp only [astExprM] at hchk; have := ih (by omega)
    dsimp only [astExprW, astExprM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2
  | appendL _ _ _ i1 i2 =>
    dsimp only [astExprM] at hchk; have := i1 (by omega); have := i2 (by omega)
    dsimp only [astExprW, astExprM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
    dsimp only [astExprM] at hchk; have := i1 (by omega); have := i2 (by omega); have := i3 (by omega)
    dsimp only [astExprW, astExprM]; simp only [Nat.mul_add, Nat.mul_one]; omega

private theorem astCompW_cap_le_unit (I : Iface S T) (opCap opNat : O.Op → ℕ) (sCap qCap B U : ℕ)
    (hU : 256 ≤ U) (hB : B ≤ U) (hop : ∀ o, opCap o ≤ U) (hs : sCap ≤ U) (hq : qCap ≤ U)
    {Γ t} (c : Comp O I Γ t) (hchk : astCompM (q0CheckSpec I opNat) c ≤ 10 ^ 8) :
    astCompW (compCostWCapSpec I opCap sCap qCap B) c ≤ U * astCompM (unitSpec I) c := by
  have hex := fun {Γ t} (e : Expr O Γ t) =>
    astExprW_cap_le_unit I opCap opNat sCap qCap B U hU hB hop e
  dsimp only [q0CheckSpec, compCostWCapSpec, unitSpec] at hex hchk ⊢
  induction c with
  | ret e | sample _ e | query _ e =>
    dsimp only [astCompM] at hchk; have := hex e (by omega)
    dsimp only [astCompW, astCompM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | bind _ _ i1 i2 =>
    dsimp only [astCompM] at hchk; have := i1 (by omega); have := i2 (by omega)
    dsimp only [astCompW, astCompM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    dsimp only [astCompM] at hchk; have := hex e (by omega); have := i1 (by omega); have := i2 (by omega)
    dsimp only [astCompW, astCompM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | iter K e b ih | findM K e b ih | anyM K e b ih | mapM K e b ih =>
    dsimp only [astCompM] at hchk; have := hex e (by omega); have := ih (by omega)
    have hm := mul_le_of_le_one (K := K)
      (x := astCompW (compCostWCapSpec I opCap sCap qCap B) b) (by omega)
    dsimp only [compCostWCapSpec] at hm
    dsimp only [astCompW, astCompM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM K l p mk ih =>
    dsimp only [astCompM] at hchk; have := hex l (by omega); have := ih (by omega)
    have := hex mk (by omega)
    have hm1 := mul_le_of_le_one (K := K)
      (x := astCompW (compCostWCapSpec I opCap sCap qCap B) p) (by omega)
    have hm2 := mul_le_of_le_one (K := K)
      (x := astExprW (compCostWCapSpec I opCap sCap qCap B) mk) (by omega)
    dsimp only [compCostWCapSpec] at hm1 hm2
    dsimp only [astCompW, astCompM]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | foldM K l z f ih =>
    dsimp only [astCompM] at hchk; have := hex l (by omega); have := hex z (by omega)
    have := ih (by omega)
    have hm := mul_le_of_le_one (K := K)
      (x := astCompW (compCostWCapSpec I opCap sCap qCap B) f) (by omega)
    dsimp only [compCostWCapSpec] at hm
    dsimp only [astCompW, astCompM]; simp only [Nat.mul_add, Nat.mul_one]; omega

private theorem compCostW_le_unit {I : Iface S T} {opC opCap opNat : O.Op → ℕ}
    {sC : I.smp.Samp → ℕ} {qC : I.Tag → ℕ} {sCap qCap U : ℕ} (hU : 256 ≤ U)
    (hop1 : ∀ o, opNat o ≤ 2 ^ 218 → opC o ≤ opCap o) (hop2 : ∀ o, opCap o ≤ U)
    (hs1 : ∀ s, sC s ≤ sCap) (hs2 : sCap ≤ U) (hq1 : ∀ g, qC g ≤ qCap) (hq2 : qCap ≤ U)
    {Γ t} (c : Comp O I Γ t) (hchk : astCompM (q0CheckSpec I opNat) c ≤ 10 ^ 8) :
    compCostW opC sC qC c ≤ U * astCompM (unitSpec I) c := by
  have hov : astCompM (natSumSpec I opNat) c ≤ 2 ^ 218 :=
    (natSum_le_q0Check_comp I opNat c).trans (hchk.trans (by norm_num))
  exact (compCostW_le_astCompW_cap bits_le_220_of_le hop1 hs1 hq1 c hov).trans
    (astCompW_cap_le_unit I opCap opNat sCap qCap 220 U hU (by omega) hop2 hs2 hq2 c hchk)

end AstBridge

/-- Any source reduction with `R.totalCost q ≤ ratchetCostBudget q qep'` and `qep' ≤ q + 5`,
`1 ≤ q`, `q < 2 ^ 192` satisfies `20 * R.handle.cost ≤ outerPhaseCostCap q = 2 ^ 40 * (q + 2)`. -/
private theorem handle_cost_le_of_totalCost {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out)
    {q qep' : ℕ} (hq1 : 1 ≤ q) (hq192 : q < 2 ^ 192) (hqep' : qep' ≤ q + 5)
    (htot : R.totalCost q ≤ ratchetCostBudget q qep') :
    20 * R.handle.cost ≤ outerPhaseCostCap q := by
  have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hqR : q * R.handle.cost ≤ R.totalCost q := by
    have := Nat.mul_le_mul_left q h1; unfold ReductionDsl.CostedReduction.totalCost; omega
  have hbits : bits qep' ≤ 220 := bits_le_220_of_le qep' (by
    have : (2 : ℕ) ^ 192 + 5 ≤ 2 ^ 218 := by norm_num
    omega)
  have hbud : ratchetCostBudget q qep' ≤ q * (2 * 2 ^ 12 * 25220 * (q + 2)) := by
    have hsq : (q + 1) ^ 2 ≤ 2 * q * (q + 2) := by nlinarith
    have h0 : ratchetCostBudget q qep' ≤ 2 ^ 12 * (2 * q * (q + 2)) * (25000 + 220) := by
      unfold ratchetCostBudget; change 2 ^ 12 * (q + 1) ^ 2 * (25000 + bits qep') ≤ _
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) (Nat.add_le_add_left hbits _)
    have hr : 2 ^ 12 * (2 * q * (q + 2)) * (25000 + 220) = q * (2 * 2 ^ 12 * 25220 * (q + 2)) := by ring
    exact hr ▸ h0
  have hdiv : R.handle.cost ≤ 2 * 2 ^ 12 * 25220 * (q + 2) :=
    Nat.le_of_mul_le_mul_left (hqR.trans (htot.trans hbud)) hq1
  change 20 * R.handle.cost ≤ 2 ^ 40 * (q + 2)
  have h20 : 20 * (2 * 2 ^ 12 * 25220) ≤ 2 ^ 40 := by norm_num
  exact (Nat.mul_le_mul_left 20 hdiv).trans (by
    calc 20 * (2 * 2 ^ 12 * 25220 * (q + 2)) = (20 * (2 * 2 ^ 12 * 25220)) * (q + 2) := by ring
      _ ≤ 2 ^ 40 * (q + 2) := Nat.mul_le_mul_right _ h20)

private def ckaOpNat : CKAOp → ℕ | .fsReceive B' => B' | _ => 0
private def ckaOpCap (B0 : ℕ) : CKAOp → ℕ | .fsReceive _ => 20 * B0 + 2711000 | _ => 380000

private theorem ckaOpC_le_cap (B0 : ℕ) (o : CKAOp) (h : ckaOpNat o ≤ 2 ^ 218) :
    ckaOpC B0 o ≤ ckaOpCap B0 o := by
  cases o with
  | fsReceive B' => have := bits_le_220_of_le B' h; simp only [ckaOpC, ckaOpCap]; omega
  | _ => simp [ckaOpC, ckaOpCap]

private theorem ckaOpCap_25001_le (o : CKAOp) : ckaOpCap 25001 o ≤ 3300000 := by
  cases o <;> simp [ckaOpCap]

private theorem smOpC_le (o : CryptoGames.SM.SMOp) (_ : (0 : ℕ) ≤ 2 ^ 218) :
    smOpC o ≤ 40000 := by
  cases o <;> simp [smOpC]

/-! ## §2. Compiler cost lifts (`compile{Sm,Cka,Prng,FsMulti}DFAtomic`) -/

section AutoVars

variable {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem outerDF_hCost_of_raw [Inhabited Pt] (hWin : RAMWordWindow w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (R₀ : CostedReduction aFig8Ops (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hi : 20 * R₀.init.cost ≤ outerPhaseCostCap q)
    (hh : 20 * R₀.handle.cost ≤ outerPhaseCostCap q)
    (hf : 20 * R₀.finish.cost ≤ outerPhaseCostCap q) :
    OuterDFHCost hWin q W C K Dh encPt encT decT lam I R₀ :=
  fig8_hCost_of_phaseLe (X := outerPhaseCostCap q / 20) hWin R₀
    ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by omega),
     (Nat.le_div_iff_mul_le (by decide)).mpr (by omega),
     (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩
    (Nat.mul_div_le _ 20)

private theorem outerDF_hCost_of_srcCap {n qep : ℕ} [Inhabited Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (R₀ : CostedReduction aFig8Ops (withAtomicSmp I) G Cd rIn aIn aOut out)
    (h : PhaseLe R₀ (fig8SrcCap q)) :
    OuterDFHCost hWin q W C K Dh encPt encT decT lam I R₀ :=
  fig8_hCost_of_phaseLe hWin R₀ h (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

private theorem twenty_mul_le_cap {c : ℕ} (h : c ≤ 10 ^ 10 * (q + 2) + 200000) :
    20 * c ≤ outerPhaseCostCap q := by
  change 20 * c ≤ 2 ^ 40 * (q + 2)
  have he40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  rw [he40]; omega

private theorem twenty_mul_le_cap_q0 {c : ℕ} (h : c ≤ 9 * 10 ^ 10 + 200000) :
    20 * c ≤ outerPhaseCostCap 0 := by
  change 20 * c ≤ 2 ^ 40 * (0 + 2)
  have he40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  rw [he40]; omega

/-- Unified `OuterDFHCost` closer from per-phase upper bounds (`init`/`finish`, `q = 0` `handle`)
plus `totalCost ≤ ratchetCostBudget` (`q ≥ 1` `handle`). -/
private theorem outerDF_hCost_of_compileCosts {n qep qep_c : ℕ} [Inhabited Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (R₀ : CostedReduction aFig8Ops (withAtomicSmp I) G Cd rIn aIn aOut out)
    {wi wh wf : ℕ} (hc : R₀.init.cost ≤ wi + 100000 ∧ R₀.handle.cost ≤ wh + 200000 ∧
      R₀.finish.cost ≤ wf + 100000)
    (hqep : qep_c ≤ q + 4) (hwi : wi ≤ 10 ^ 10 * (q + 2)) (hwf : wf ≤ 10 ^ 10 * (q + 2))
    (hq0 : q = 0 → wh ≤ 9 * 10 ^ 10) (htot : R₀.totalCost q ≤ ratchetCostBudget q (qep_c + 1)) :
    OuterDFHCost hWin q W C K Dh encPt encT decT lam I R₀ := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  refine outerDF_hCost_of_raw hWin R₀ (twenty_mul_le_cap (by omega)) ?_
    (twenty_mul_le_cap (by omega))
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · exact twenty_mul_le_cap_q0 (by have := hq0 rfl; omega)
  · exact handle_cost_le_of_totalCost R₀ hq1 hq192 (by omega) htot

end AutoVars

private theorem guardCompilePureAux_costs {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    (p : Prop) [Decidable p] (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    (eA : Expr O₂ [] aIn₂) (eR : Expr O₂ [] C₂.R) (eO : Expr O₂ [] out₂)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOp : p → ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hSamp : p → ∀ s, (M.sampMacro s).cost + 2 ≤ sC s)
    (hQuery : p → ∀ g, (M.queryMacro g).cost + 2 ≤ qC g)
    (hs : A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000)
    (hq : A.adaptQ.cost + A.adaptR.cost ≤ 100000)
    (hd : eA.cost + 3 ≤ 100000 ∧ eR.cost + 3 ≤ 100000 ∧ eO.cost + 1 ≤ 100000) :
    let R' := Computational.Proofs.ReductionDsl.MacroLift.guardRed p
      (compilePureAuxRed M A R) eA eR eO
    R'.init.cost ≤ compCostW opC sC qC R.init + 100000 ∧
    R'.handle.cost ≤ compCostW opC sC qC R.handle + 200000 ∧
    R'.finish.cost ≤ compCostW opC sC qC R.finish + 100000 := by
  intro R'
  by_cases hp : p
  · have hi := compilePureAuxComp_cost_le M opC sC qC (hOp hp) (hSamp hp) (hQuery hp) R.init
    have hh := compilePureAuxComp_cost_le M opC sC qC (hOp hp) (hSamp hp) (hQuery hp) R.handle
    have hf := compilePureAuxComp_cost_le M opC sC qC (hOp hp) (hSamp hp) (hQuery hp) R.finish
    have hEq : R' = compilePureAuxRed M A R := by
      dsimp only [R', Computational.Proofs.ReductionDsl.MacroLift.guardRed]; simp [hp]
    rw [hEq]; dsimp only [compilePureAuxRed]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Comp.cost, Comp.renameM_cost, Expr.renameM_cost, callAdaptR_cost, Expr.cost] <;>
      omega
  · have hEq : R' = Computational.Proofs.ReductionDsl.MacroLift.dummyRed eA eR eO := by
      dsimp only [R', Computational.Proofs.ReductionDsl.MacroLift.guardRed]; simp [hp]
    rw [hEq]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Computational.Proofs.ReductionDsl.MacroLift.dummyRed, Comp.cost, Expr.cost,
        Expr.wkClosed, Expr.renameM_cost] <;> omega

private theorem dummyFig8SmDFRed_phaseLe {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T) (q' qep' : ℕ) :
    PhaseLe (dummyFig8SmDFRed ℓ C Dh encPt encT lam I) (fig8AtomicStepBound q' qep') := by
  have h := const_le_fig8AtomicStepBound (q := q') (qep := qep') (c := 100) (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dummyFig8SmDFRed, Comp.cost, Expr.cost] <;> omega

section CompilersDF

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "smSpecDF_" =>
  CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
local notation "ckaIface_" =>
  CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "prngIface_" =>
  CryptoGames.PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "fsMultiIface_" =>
  CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "ckaSMCodecDF_" =>
  CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "prngSMCodecDF_" =>
  CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "aFig8Ops_" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

private theorem compileSmDFAtomic_costs
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      smSpecDF_
      (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool) :
    let R' := compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R
    R'.init.cost ≤ compCostW smOpC smSampC smQueryC R.init + 100000 ∧
    R'.handle.cost ≤ compCostW smOpC smSampC smQueryC R.handle + 200000 ∧
    R'.finish.cost ≤ compCostW smOpC smSampC smQueryC R.finish + 100000 := by
  unfold compileSmDFAtomic
  refine guardCompilePureAux_costs _ _ _ R _ _ _ smOpC smSampC smQueryC ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ o
    have := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
    have := Computational.Proofs.ReductionDsl.Fig8Atomic.smEqCtExpr_cost ℓ Pt C Dh encPt encT lam
    have := Computational.Proofs.ReductionDsl.Fig8Atomic.smBlankExpr_cost ℓ Pt C Dh encPt encT lam
    cases o <;> simp only [smDFPureAuxBundle, smOpMacro, smOpC, Expr.cost] <;> omega
  · intro _ s; cases s <;> (dsimp only [smDFPureAuxBundle,
      Computational.Proofs.SessionCostedFig8.Bundles.smDFSampMacro, smSampC, Comp.cost, Expr.cost]; omega)
  · intro _ g; cases g <;> (dsimp only [smDFPureAuxBundle, smQueryC, Comp.cost, Expr.cost]; omega)
  · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam; dsimp only [Expr.cost]; omega
  · have := fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
    have := fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam; dsimp only [Expr.cost]; omega
  · dsimp only [Expr.cost]; omega

private theorem compileCkaDFAtomic_costs (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      ckaIface_ smSpecDF_ ckaSMCodecDF_ .unit .unit .bool .bool) :
    let R' := compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R
    R'.init.cost ≤ compCostW (ckaOpC B0) ckaSampC ckaQueryC R.init + 100000 ∧
    R'.handle.cost ≤ compCostW (ckaOpC B0) ckaSampC ckaQueryC R.handle + 200000 ∧
    R'.finish.cost ≤ compCostW (ckaOpC B0) ckaSampC ckaQueryC R.finish + 100000 := by
  unfold compileCkaDFAtomic
  refine guardCompilePureAux_costs _ _ _ R _ _ _ (ckaOpC B0) ckaSampC ckaQueryC ?_ ?_ ?_ ?_ ?_ ?_
  · intro hℓ; exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
  · intro _ s; cases s <;> simp [ckaPureAuxBundle,
      Computational.Proofs.SessionCostedFig8.Bundles.ckaSampMacro,
      ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost]
  · intro _ g; cases g <;> simp [ckaQueryC, Comp.cost, Expr.cost]
  · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam; simp only [Expr.cost]; omega
  · have := fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
    have := fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam; simp; omega
  · simp only [Expr.cost]; omega

private theorem compilePrngDFAtomic_costs (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      prngIface_ smSpecDF_ prngSMCodecDF_ .unit .unit .bool .bool) :
    let R' := compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R
    R'.init.cost ≤ compCostW (ckaOpC B0) ckaSampC prngQueryC R.init + 100000 ∧
    R'.handle.cost ≤ compCostW (ckaOpC B0) ckaSampC prngQueryC R.handle + 200000 ∧
    R'.finish.cost ≤ compCostW (ckaOpC B0) ckaSampC prngQueryC R.finish + 100000 := by
  unfold compilePrngDFAtomic
  refine guardCompilePureAux_costs _ _ _ R _ _ _ (ckaOpC B0) ckaSampC prngQueryC ?_ ?_ ?_ ?_ ?_ ?_
  · intro hℓ; exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
  · intro _ s; cases s <;> simp [prngPureAuxBundle,
      Computational.Proofs.SessionCostedFig8.Bundles.prngSampMacro,
      ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost]
  · intro _ g; cases g <;> simp [prngQueryC, Comp.cost, Expr.cost]
  · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam; simp only [Expr.cost]; omega
  · have := fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
    have := fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam; simp; omega
  · simp only [Expr.cost]; omega

private theorem dummyPrngStage2AtomicProg_phaseLe (q qep : ℕ) :
    PhaseLe (dummyPrngStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fig8AtomicStepBound q qep) := by
  dsimp only [dummyPrngStage2AtomicProg]
  have hc := compilePrngDFAtomic_costs ℓ Pt C Dh encPt encT idOf lam 0
    (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam)
  have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 300000) (by decide)
  have hi : compCostW (ckaOpC 0) ckaSampC prngQueryC
      (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).init ≤ 50 := by
    simp [dummyPrngDFShallowProg, compCostW, exprCostW]
  have hh : compCostW (ckaOpC 0) ckaSampC prngQueryC
      (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).handle ≤ 50 := by
    simp [dummyPrngDFShallowProg, compCostW, exprCostW, Expr.v0, Expr.v1]
  have hf : compCostW (ckaOpC 0) ckaSampC prngQueryC
      (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).finish ≤ 50 := by
    simp [dummyPrngDFShallowProg, compCostW, exprCostW]
  exact ⟨by omega, by omega, by omega⟩

private theorem comp_queries_zero_of_eq_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (f : I.Tag → ℕ) (c : Comp O I Γ t)
    (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) : c.queries f (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [Comp.queries] at hc
  | bind _ _ ih1 ih2 =>
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hc ⊢; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.queries] at hc ⊢; rw [ih1 (by omega), ih2 (by omega), max_self]
  | iter n _ _ ih | foldM n _ _ _ ih | findM n _ _ ih | anyM n _ _ ih
  | mapM n _ _ ih | consumeFirstM n _ _ _ ih =>
    simp only [Comp.queries, Nat.mul_eq_zero] at hc ⊢
    rcases hc with rfl | h
    · left; rfl
    · right; exact ih h

/-- `init` and `finish` cost bound for `compileFsMultiDFAtomic` when neither `R.init` nor
`R.finish` emits any `fsaeadMultiHeaderAdIface` query (`queries = 0`). -/
private theorem compileFsMultiDFAtomic_init_finish_le (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      fsMultiIface_ smSpecDF_ prngSMCodecDF_ .unit .unit .bool .bool) {M_i M_f : ℕ}
    (hWi : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) R.init ≤ M_i)
    (hWf : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) R.finish ≤ M_f)
    (hQi : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hQf : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).init.cost ≤
      4 * (M_i + 10000) + 100 ∧
    (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).finish.cost ≤
      4 * (M_f + 10000) + 100 := by
  by_cases hP : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  swap
  · rw [compileFsMultiDFAtomic, ite_eq_right_iff.mpr (fun h => absurd h hP)]
    dsimp only [Comp.cost, Expr.cost]; omega
  rw [← compCostW_eq_of_queries_zero (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init hQi] at hWi
  rw [← compCostW_eq_of_queries_zero (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish hQf] at hWf
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
  let A := Computational.Proofs.SessionCostedFig8.BundlesAdapters.ckaDFToFig8Adapters
    ℓ Pt C Dh encPt encT idOf lam
  have hOp := ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hP.1 B0
  have hSampM : ∀ s, (M.sampMacro s).cost + 2 ≤ ckaSampC s := fun s => by
    cases s <;> (dsimp [M, fsMultiPureAuxBundle,
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro,
      fsaeadMultiAtomicIface, atomicSamplers, ReductionDsl.unifSamplers, ckaSampC, Comp.cost,
      Expr.cost, AtomicUnifBase.cost]; omega)
  have hQueryM : ∀ g, (M.queryMacro g).cost + 2 ≤ fsMultiQueryC qep qR B0 g := fun g => by
    cases g <;>
      (dsimp [M, fsMultiPureAuxBundle, fsaeadMultiAtomicIface]
       simp only [Comp.cost, Expr.cost, fsMultiQueryC_tr, fsMultiQueryC_ch,
         fsMultiQueryC_cs, fsMultiQueryC_cr, fsMultiQueryC_dl, fsMultiQueryC_ij]
       omega)
  have hSplit : A.splitIn.cost ≤ 2000 :=
    (fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam).trans (by decide)
  have hCi : (compilePureAuxRed M A R).init.cost ≤ M_i + 10000 := by
    have := compilePureAuxComp_cost_le M (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      hOp hSampM hQueryM R.init
    dsimp only [compilePureAuxRed, Comp.wkTop2]
    simp only [Comp.cost, Comp.renameM_cost, Expr.cost, Expr.wkTop1, Expr.renameM_cost]
    have : A.adaptAIn.cost ≤ 20 := by
      dsimp [A, Computational.Proofs.SessionCostedFig8.BundlesAdapters.ckaDFToFig8Adapters, Expr.cost]
      omega
    omega
  have hCf : (compilePureAuxRed M A R).finish.cost ≤ M_f + 10000 := by
    have := compilePureAuxComp_cost_le M (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      hOp hSampM hQueryM R.finish
    dsimp only [compilePureAuxRed, Comp.wkTop3]
    simp only [Comp.cost, Comp.renameM_cost, Expr.cost, Expr.wkTop1, Expr.renameM_cost]
    have : A.adaptOut.cost ≤ 20 := by
      dsimp [A, Computational.Proofs.SessionCostedFig8.BundlesAdapters.ckaDFToFig8Adapters, Expr.cost]
      omega
    have : A.adaptAOut.cost ≤ 20 := by
      dsimp [A, Computational.Proofs.SessionCostedFig8.BundlesAdapters.ckaDFToFig8Adapters, Expr.cost]
      omega
    omega
  have hSQ : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ (fun _ => 0) s :=
    fun s => by cases s <;> rfl
  have hQQ : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ (fun _ => 1) g :=
    fun g => by cases g <;> (dsimp [M, fsMultiPureAuxBundle, Comp.queries]; omega)
  have hQi' : (compilePureAuxRed M A R).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.init
    dsimp only [compilePureAuxRed, Comp.wkTop2]
    simp only [Comp.queries, Comp.renameM_queries, zero_add, add_zero]; omega
  have hQf' : (compilePureAuxRed M A R).finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.finish
    dsimp only [compilePureAuxRed, Comp.wkTop3]
    simp only [Comp.queries, Comp.renameM_queries, zero_add, add_zero]; omega
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
  let qEx := fun g => (qImpl g).cost + 10
  have hsPos : ∀ s, 1 ≤ (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sCost s := fun s => by
    rcases s with _ | N | (_ | _) <;>
      (dsimp [fsaeadMultiAtomicIface, atomicSamplers, ReductionDsl.unifSamplers, AtomicUnifBase.cost]
       try have := ReductionDsl.one_le_bits N
       omega)
  have hSampS : ∀ s {Δ} (e : Expr aFig8Ops_ Δ _),
      (Comp.sample (O := aFig8Ops_) (I := fsaeadHeaderIface ℓ Pt) s e).cost ≤
        e.cost + (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sCost s :=
    fun _ {_} _ => by dsimp [Comp.cost, fsaeadHeaderIface, fsaeadMultiAtomicIface]; omega
  have hQueryS : ∀ g, (qImpl g).cost + 10 ≤
      3 * (fsaeadMultiAtomicIface ℓ Pt qep qR B0).qCost g + qEx g := fun _ => by dsimp [qEx]; omega
  have hrInit : (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).cost ≤ 10 := by
    dsimp [initRouterStExpr, Expr.cost]; omega
  let R' := compilePureAuxRed M A R
  have hi := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := aFig8Ops_) (I := fsaeadHeaderIface ℓ Pt) s e)
    qImpl qEx hsPos hSampS hQueryS
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
    (fun _ v => Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1_cost v)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam) R'.init
  have hf := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := aFig8Ops_) (I := fsaeadHeaderIface ℓ Pt) s e)
    qImpl qEx hsPos hSampS hQueryS
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
    (fun _ v => Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2_cost v)
    (.snd (.var .zero)) R'.finish
  rw [hQi', comp_queries_zero_of_eq_zero qEx R'.init hQi'] at hi
  rw [hQf', comp_queries_zero_of_eq_zero qEx R'.finish hQf'] at hf
  rw [compileFsMultiDFAtomic, ite_eq_left_iff.mpr (fun h => absurd hP h)]
  dsimp only [substQueryRed, R', qImpl, M, A, Comp.cost, Expr.cost] at hi hf hCi hCf ⊢
  exact ⟨by omega, by omega⟩

end CompilersDF

/-! ## §3. Per-family `auto_ast` bounds (`init`/`finish` for all `q`, `handle` at `q = 0`) -/

private theorem mem_admissible_getD_le {Δ t : ℕ} {tL : Option ℕ}
    (h : tL ∈ admissibleLastLeakGuesses Δ t) : tL.getD 0 ≤ t := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h
  rcases h with rfl | ⟨l, hl, rfl⟩
  · simp
  · simp; omega

private theorem mem_admissible_some_le {Δ t : ℕ} {tL : Option ℕ}
    (h : tL ∈ admissibleLastLeakGuesses Δ t) : ∀ x, tL = some x → x ≤ t := by
  intro x hx; have := mem_admissible_getD_le h; subst hx; simpa using this

section RawAutoAstBounds

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

set_option quotPrecheck false in
local notation "withCkaArgs" f:arg =>
  f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

private theorem cka_ast_costW {ιT : Type} {TT : OracleSpec ιT}
    {I' : Iface (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E) TT}
    {qC : I'.Tag → ℕ} {qCap B0 M0 : ℕ} (hq : ∀ g, qC g ≤ qCap) {Γ' t}
    (c : Comp (CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
      fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) I' Γ' t)
    (hov : astCompM (natSumSpec I' ckaOpNat) c ≤ 2 ^ 218)
    (hw : astCompW (compCostWCapSpec I' (ckaOpCap B0) 200 qCap 220) c ≤ M0) :
    compCostW (ckaOpC B0) ckaSampC qC c ≤ M0 :=
  (compCostW_le_astCompW_cap bits_le_220_of_le (ckaOpC_le_cap B0)
    (fun _ => le_rfl) hq c hov).trans hw

private theorem cka_q0_handle_of_ast {ιT : Type} {TT : OracleSpec ιT}
    {I' : Iface (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E) TT}
    {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ} (hs : ∀ s, sC s ≤ 200) (hq : ∀ g, qC g ≤ 200)
    {Γ' t} (c : Comp (CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
      fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) I' Γ' t)
    (hchk : astCompM (q0CheckSpec I' ckaOpNat) c ≤ 10 ^ 8)
    (hunit : astCompM (unitSpec I') c ≤ 25000) :
    compCostW (ckaOpC 25001) sC qC c ≤ 9 * 10 ^ 10 :=
  ((compCostW_le_unit (opCap := ckaOpCap 25001) (opNat := ckaOpNat)
    (sCap := 200) (qCap := 200) (U := 3300000) (by decide) (ckaOpC_le_cap 25001)
    ckaOpCap_25001_le hs (by decide) hq (by decide) c hchk).trans
    (Nat.mul_le_mul_left 3300000 hunit)).trans (by decide)

private theorem challSimDF_init_fin_q0_costW
    {Key St St₂ Msg Coins RCoins C : Type}
    {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
    {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)} {eqMsg : Msg → Msg → Bool}
    {eqCt : C → C → Bool} {blank : Msg → Msg} {injOK : C → Bool}
    {stOK : Party → St → Bool} {φ : St → Option St₂} {stSort : CryptoGames.SM.SMSort}
    {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
    {sampRCoins : ProbComp (Option RCoins)} (q qep_c : ℕ)
    (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4) :
    let P := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 (qep_c + 1)
    compCostW smOpC smSampC smQueryC P.init ≤ 10 ^ 10 * (q + 2) ∧
    compCostW smOpC smSampC smQueryC P.finish ≤ 10 ^ 10 * (q + 2) ∧
    (q = 0 → compCostW smOpC smSampC smQueryC P.handle ≤ 9 * 10 ^ 10) := by
  intro P
  refine ⟨
    (compCostW_le_astCompW_cap bits_le_220_of_le smOpC_le
      (fun _ => le_rfl) (fun _ => le_rfl) P.init (by auto_ast)).trans (by auto_ast),
    (compCostW_le_astCompW_cap bits_le_220_of_le smOpC_le
      (fun _ => le_rfl) (fun _ => le_rfl) P.finish (by auto_ast)).trans (by auto_ast),
    fun hq0 => by
      subst hq0
      have h1 := compCostW_le_unit (opCap := fun _ => 40000) (opNat := fun _ => 0)
        (sC := smSampC) (qC := smQueryC) (sCap := 200) (qCap := 100000) (U := 100000) (by decide)
        smOpC_le (fun _ => by decide) (fun _ => le_rfl) (by decide) (fun _ => le_rfl) le_rfl
        P.handle (by auto_ast)
      exact (h1.trans (Nat.mul_le_mul_left 100000 (by auto_ast : astCompM (unitSpec _) P.handle ≤ 10000))).trans
        (by decide)⟩

private theorem ckaShifted_init_fin_costW (B0 q qep_c Δcka l tStarH t : ℕ)
    (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 1)
    (ht : t < qep_c + 3) (hl : 1 ≤ l) (hl_t : l ≤ t) (_htS : tStarH ≤ t) :
    let P := (withCkaArgs _root_.CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg)
      (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStarH t
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.init ≤ 10 ^ 10 * (q + 2) ∧
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.finish ≤ 10 ^ 10 * (q + 2) := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact ⟨cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast),
    cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast)⟩

private theorem ckaShifted_q0_handle_costW (Δcka qep_c l tStarH t : ℕ) (hΔ : Δcka ≤ 1)
    (hqep : qep_c ≤ 4) (ht : t < qep_c + 3) (hl : 1 ≤ l) (hl_t : l ≤ t) (htS : tStarH ≤ t) :
    let P := (withCkaArgs _root_.CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg)
      1 25001 Δcka (qep_c + 1) maxForwardJumps l tStarH t
    compCostW (ckaOpC 25001) ckaSampC ckaQueryC P.handle ≤ 9 * 10 ^ 10 := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact cka_q0_handle_of_ast (fun _ => le_rfl) (fun _ => le_rfl) _ (by auto_ast) (by auto_ast)

private theorem prngShifted_init_fin_costW (B0 q qep_c Δcka l t : ℕ) (authH : Bool)
    (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 1)
    (ht : t < qep_c + 3) (hl : 1 ≤ l) (hl_t : l ≤ t) :
    let P := (withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg)
      (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l t authH
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.init ≤ 10 ^ 10 * (q + 2) ∧
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.finish ≤ 10 ^ 10 * (q + 2) := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  cases authH <;>
    exact ⟨cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast),
      cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast)⟩

private theorem prngShifted_q0_chk (authH : Bool) (Δcka qep_c l' t : ℕ)
    (hΔ : Δcka ≤ 1) (hqep : qep_c ≤ 4) (ht : t < qep_c + 3) (hl_t : l' + 1 ≤ t) :
    astCompM (q0CheckSpec _ ckaOpNat)
      ((withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg)
        1 25001 Δcka (qep_c + 1) maxForwardJumps (l' + 1) t authH).handle ≤ 10 ^ 8 := by
  cases authH <;> auto_ast

private theorem prngShifted_q0_unit (authH : Bool) (Δcka qep_c l' t : ℕ) :
    astCompM (unitSpec _)
      ((withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg)
        1 25001 Δcka (qep_c + 1) maxForwardJumps (l' + 1) t authH).handle ≤ 25000 := by
  cases authH <;> auto_ast

private theorem prngShifted_q0_handle_costW (authH : Bool) (Δcka qep_c l t : ℕ) (hΔ : Δcka ≤ 1)
    (hqep : qep_c ≤ 4) (ht : t < qep_c + 3) (hl : 1 ≤ l) (hl_t : l ≤ t) :
    let P := (withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg)
      1 25001 Δcka (qep_c + 1) maxForwardJumps l t authH
    compCostW (ckaOpC 25001) ckaSampC prngQueryC P.handle ≤ 9 * 10 ^ 10 := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact cka_q0_handle_of_ast (fun _ => le_rfl) (fun _ => le_rfl) _
    (prngShifted_q0_chk authH Δcka qep_c l' t hΔ hqep ht hl_t)
    (prngShifted_q0_unit authH Δcka qep_c l' t)

private theorem prngBucketSplit_init_fin_costW (B0 q qep_c : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t : ℕ) (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4)
    (ht : t < qep_c + 3) (htL : tL.getD 0 ≤ qep_c + 3) :
    let P := (withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg)
      (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.init ≤ 10 ^ 10 * (q + 2) ∧
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.finish ≤ 10 ^ 10 * (q + 2) := by
  cases tL <;> simp only [Option.getD] at htL <;>
    exact ⟨cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast),
      cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast)⟩

private theorem prngBucketSplit_q0_chk_none (qep_c : ℕ) (par gMain : Bool) (t : ℕ)
    (hqep : qep_c ≤ 4) (ht : t < qep_c + 3) :
    astCompM (q0CheckSpec _ ckaOpNat)
      ((withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg)
        1 25001 1 (qep_c + 1) maxForwardJumps none par gMain t).handle ≤ 10 ^ 8 := by auto_ast

private theorem prngBucketSplit_q0_chk_some (qep_c l : ℕ) (par gMain : Bool) (t : ℕ)
    (hqep : qep_c ≤ 4) (ht : t < qep_c + 3) (hl : l ≤ qep_c + 3) :
    astCompM (q0CheckSpec _ ckaOpNat)
      ((withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg)
        1 25001 1 (qep_c + 1) maxForwardJumps (some l) par gMain t).handle ≤ 10 ^ 8 := by auto_ast

private theorem prngBucketSplit_q0_unit (qep_c : ℕ) (tL : Option ℕ) (par gMain : Bool) (t : ℕ) :
    astCompM (unitSpec _)
      ((withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg)
        1 25001 1 (qep_c + 1) maxForwardJumps tL par gMain t).handle ≤ 25000 := by
  cases tL <;> auto_ast

private theorem prngBucketSplit_q0_handle_costW (qep_c : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t : ℕ) (hqep : qep_c ≤ 4) (ht : t < qep_c + 3)
    (htL : tL.getD 0 ≤ qep_c + 3) :
    compCostW (ckaOpC 25001) ckaSampC prngQueryC
      ((withCkaArgs _root_.CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg)
        1 25001 1 (qep_c + 1) maxForwardJumps tL par gMain t).handle ≤ 9 * 10 ^ 10 := by
  refine cka_q0_handle_of_ast (fun _ => le_rfl) (fun _ => le_rfl) _ ?_
    (prngBucketSplit_q0_unit qep_c tL par gMain t)
  cases tL with
  | none => exact prngBucketSplit_q0_chk_none qep_c par gMain t hqep ht
  | some l => exact prngBucketSplit_q0_chk_some qep_c l par gMain t hqep ht htL

private theorem initFSMultiEStateC_qzero (L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {Γ'} (bE : Expr _ Γ' .bool) :
    ((withCkaArgs _root_.CryptoGames.SM.Construction.initFSMultiEStateC) L mo bE).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  simp [_root_.CryptoGames.SM.Construction.initFSMultiEStateC,
    _root_.CryptoGames.SM.Construction.rootFSMultiC,
    _root_.CryptoGames.SM.Construction.lookupMultiFC, Comp.queries]

private theorem fsShifted_init_fin_costW (B0 q qep_c Δcka l t : ℕ) (authH la : Bool)
    (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 1)
    (ht : t < qep_c + 3) (hl : 1 ≤ l) (hl_t : l ≤ t) :
    let P := (withCkaArgs
      Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg)
      (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l t authH la
    compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.init ≤ 10 ^ 9 * (q + 2) ∧
    compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.finish ≤ 10 ^ 9 * (q + 2) ∧
    P.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    P.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  cases authH <;>
    refine ⟨cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast),
      cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast), ?_, rfl⟩ <;>
    · dsimp only [Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg]
      simp only [Comp.queries, initFSMultiEStateC_qzero, add_zero]

private theorem fsBucketMode_init_fin_costW (B0 q qep_c : ℕ) (b la : Bool) (tL : Option ℕ)
    (par : Bool) (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4) (htL : tL.getD 0 ≤ qep_c + 3) :
    let P := (withCkaArgs _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg)
      (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps b la tL par
    compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.init ≤ 10 ^ 9 * (q + 2) ∧
    compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.finish ≤ 10 ^ 9 * (q + 2) := by
  cases tL <;> simp only [Option.getD] at htL <;>
    exact ⟨cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast),
      cka_ast_costW (fun _ => le_rfl) _ (by auto_ast) (by auto_ast)⟩

end RawAutoAstBounds

/-! ## §4. Paper-family & clamped `OuterDFHCost` exports -/

section Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "fsMultiIface_" =>
  _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
    (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "smSpecDF_" =>
  _root_.CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
local notation "prngSMCodecDF_" =>
  _root_.CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256)
    (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

omit [BitCodec Pt] [Inhabited Pt] in
private theorem clamped_eq_raw_of_le (hq : qep ≤ q + 4) :
    v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q =
      CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q := by
  rw [v1SessionRedsHaltedClamped_eq,
    clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq]

omit [BitCodec Pt] [Inhabited Pt] in
private theorem clamped_eq_clamp_of_gt (hq : ¬ qep ≤ q + 4) :
    v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q =
      clampSessionCostedReductions (q + 4)
        (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
          lam (q + 4) q) := by
  rw [v1SessionRedsHaltedClamped_eq,
    clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hq)]

include hW in
private theorem paper_challSimDF_hCost (qep_c : ℕ) (hqep : qep_c ≤ q + 4) :
    OuterDFHCost hWin q (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (challSimDF'PaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  have hg := challSimDF'PaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam
    (qep_c + 1) q (by omega)
  dsimp only [challSimDF'PaperAtomicProg] at hg ⊢
  exact outerDF_hCost_of_compileCosts hWin hW _
    (compileSmDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _) hqep
    (challSimDF_init_fin_q0_costW q qep_c hq192 hqep).1
    (challSimDF_init_fin_q0_costW q qep_c hq192 hqep).2.1
    (challSimDF_init_fin_q0_costW q qep_c hq192 hqep).2.2 hg.1

include hW in
private theorem paper_B_cka_shifted_hCost (b0 : Bool) (qep_c t : ℕ) (hqep : qep_c ≤ q + 4)
    (htLo : (if b0 then 2 else 3) ≤ t) (ht : t < (qep_c + 1) + 2) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
        (some (t - if b0 then 2 else 3)) t) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  have hg := redCKAAuthDFCasePaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam
    (qep_c + 1) q t (some (t - if b0 then 2 else 3)) ht (by cases b0 <;> simp) (by omega)
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte] at htLo hg ⊢
    have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
    have hca : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨htLo, rfl⟩
    dsimp only [redCKAAuthDFCasePaperAtomicProg, redCKAAuthDFShiftedPaperAtomicProg] at hg ⊢
    simp only [hne, hca, ↓reduceIte] at hg ⊢
    exact outerDF_hCost_of_compileCosts hWin hW _
      (compileCkaDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _) hqep
      (ckaShifted_init_fin_costW _ q qep_c 1 (t - 2) t t hq192 hqep (by decide) ht
        (by omega) (by omega) le_rfl).1
      (ckaShifted_init_fin_costW _ q qep_c 1 (t - 2) t t hq192 hqep (by decide) ht
        (by omega) (by omega) le_rfl).2
      (fun h0 => by
        subst h0; exact ckaShifted_q0_handle_costW 1 qep_c (t - 2) t t (by decide) hqep ht
          (by omega) (by omega) le_rfl) hg.1
  · simp only [↓reduceIte] at htLo hg ⊢
    have hca : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨htLo, rfl⟩
    dsimp only [redCKAAuthDFCasePaperAtomicProg, redCKAAuthDFShiftedDir2PaperAtomicProg] at hg ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true hca)] at hg ⊢
    exact outerDF_hCost_of_compileCosts hWin hW _
      (compileCkaDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _) hqep
      (ckaShifted_init_fin_costW _ q qep_c 0 (t - 1) 0 t hq192 hqep (by decide) ht
        (by omega) (by omega) (Nat.zero_le t)).1
      (ckaShifted_init_fin_costW _ q qep_c 0 (t - 1) 0 t hq192 hqep (by decide) ht
        (by omega) (by omega) (Nat.zero_le t)).2
      (fun h0 => by
        subst h0; exact ckaShifted_q0_handle_costW 0 qep_c (t - 1) 0 t (by decide) hqep ht
          (by omega) (by omega) (Nat.zero_le t)) hg.1

include hW in
private theorem paper_B_prng_shifted_hCost (authH : Bool) (qep_c t : ℕ) (hqep : qep_c ≤ q + 4)
    (htLo : (if authH then 3 else 2) ≤ t) (ht : t < (qep_c + 1) + 2) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
        (some (t - if authH then 3 else 2)) t) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  have hg := redPRNGAuthDFCasePaperAtomicProg_gRedBounded Dh encPt C ℓ encT (idsOf idA idB) lam
    (qep_c + 1) q t (some (t - if authH then 3 else 2)) ht (by cases authH <;> simp) (by omega)
  cases authH
  · simp only [Bool.false_eq_true, ↓reduceIte] at htLo hg ⊢
    have hca : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨htLo, rfl⟩
    dsimp only [redPRNGAuthDFCasePaperAtomicProg, redPRNGAuthDFShiftedDir2PaperAtomicProg] at hg ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true hca)] at hg ⊢
    exact outerDF_hCost_of_compileCosts hWin hW _
      (compilePrngDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _) hqep
      (prngShifted_init_fin_costW _ q qep_c 0 (t - 1) t false hq192 hqep (by decide) ht
        (by omega) (by omega)).1
      (prngShifted_init_fin_costW _ q qep_c 0 (t - 1) t false hq192 hqep (by decide) ht
        (by omega) (by omega)).2
      (fun h0 => by
        subst h0; exact prngShifted_q0_handle_costW false 0 qep_c (t - 1) t (by decide)
          hqep ht (by omega) (by omega)) hg.1
  · simp only [↓reduceIte] at htLo hg ⊢
    have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
    have hca : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨htLo, rfl⟩
    dsimp only [redPRNGAuthDFCasePaperAtomicProg, redPRNGAuthDFShiftedPaperAtomicProg] at hg ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_left_of_eq_true _ _ (eq_true hca)] at hg ⊢
    exact outerDF_hCost_of_compileCosts hWin hW _
      (compilePrngDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _) hqep
      (prngShifted_init_fin_costW _ q qep_c 1 (t - 2) t true hq192 hqep (by decide) ht
        (by omega) (by omega)).1
      (prngShifted_init_fin_costW _ q qep_c 1 (t - 2) t true hq192 hqep (by decide) ht
        (by omega) (by omega)).2
      (fun h0 => by
        subst h0; exact prngShifted_q0_handle_costW true 1 qep_c (t - 2) t (by decide)
          hqep ht (by omega) (by omega)) hg.1

include hW in
private theorem paper_B_cka_u_hCost (qep_c : ℕ) (hqep : qep_c ≤ q + 4) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1)) (par : Bool) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
        tL par) := by
  have hgd : tL.getD 0 ≤ (qep_c + 1) + 2 := (mem_admissible_getD_le htL).trans (by omega)
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  dsimp only [redCKAAuthDFPaperBucketAtomicProg]
  refine (show PhaseLe _ (fig8AtomicStepBound q (qep_c + 1)) from ?_).mono
    (fig8AtomicStepBound_mono (by omega))
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      smSpecDF_
      (CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
    CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg (q + 1) B0 1 (qep_c + 1)
      maxForwardJumps tL par
  have hc := compileCkaDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R
  have hp : compCostW (ckaOpC B0) ckaSampC ckaQueryC R.init +
      compCostW (ckaOpC B0) ckaSampC ckaQueryC R.finish + 100000 ≤
        fig8AtomicStepBound q (qep_c + 1) ∧
      compCostW (ckaOpC B0) ckaSampC ckaQueryC R.handle + 200000 ≤
        fig8AtomicStepBound q (qep_c + 1) :=
    redCKAAuthDFPaperBucketProg_parts_le B0 q (qep_c + 1) tL par rfl hgd
  change PhaseLe (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R)
    (fig8AtomicStepBound q (qep_c + 1))
  exact ⟨by omega, by omega, by omega⟩

include hW in
private theorem paper_B_prng_u_hCost (qep_c : ℕ) (hqep : qep_c ≤ q + 4) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam
        (qep_c + 1) q tL par t) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  rw [Finset.mem_Ico] at ht
  have hgd : tL.getD 0 ≤ qep_c + 3 := (mem_admissible_getD_le htL).trans (by omega)
  have hg := redPRNGAuthDFPaperBucketHybridAtomicProg_gRedBounded Dh encPt C ℓ encT
    (idsOf idA idB) lam (qep_c + 1) q tL par t ht.2 (by omega) (by omega)
  dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg] at hg ⊢
  split_ifs at hg ⊢ with h1 h2
  · exact outerDF_hCost_of_compileCosts hWin hW _
      (compilePrngDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _) hqep
      (prngBucketSplit_init_fin_costW _ q qep_c tL par false t hq192 hqep ht.2 hgd).1
      (prngBucketSplit_init_fin_costW _ q qep_c tL par false t hq192 hqep ht.2 hgd).2
      (fun h0 => by
        subst h0; exact prngBucketSplit_q0_handle_costW qep_c tL par false t hqep ht.2 hgd)
      hg.1
  · exact outerDF_hCost_of_compileCosts hWin hW _
      (compilePrngDFAtomic_costs ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _) hqep
      (prngBucketSplit_init_fin_costW _ q qep_c tL par true (t - 1) hq192 hqep (by omega) hgd).1
      (prngBucketSplit_init_fin_costW _ q qep_c tL par true (t - 1) hq192 hqep (by omega) hgd).2
      (fun h0 => by
        subst h0; exact prngBucketSplit_q0_handle_costW qep_c tL par true (t - 1) hqep (by omega) hgd)
      hg.1
  · exact outerDF_hCost_of_srcCap hWin hW _
      ((dummyPrngStage2AtomicProg_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam q
        (qep_c + 1)).mono (fig8AtomicStepBound_mono (by omega)))

include hW in
private theorem paper_B_fs_shifted_hCost (authH : Bool) (qep_c t j : ℕ) (stage la : Bool)
    (hqep : qep_c ≤ q + 4) (htLo : (if authH then 3 else 2) ≤ t)
    (ht : t < (qep_c + 1) + 2) (hj : j < q) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1)
        (some (t - if authH then 3 else 2)) t) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  let B0 := (q + 1) * (maxForwardJumps + 1); let qR := min (2 * q) (q + 2)
  have hcond : t ≤ (qep_c + 1) + 3 ∧ qR ≤ 2 * q + 2 := by dsimp only [qR]; omega
  have hcore : ∀ (Δ l : ℕ) (_hΔ : Δ ≤ 1) (_hl : 1 ≤ l) (_hlt : l ≤ t),
      let P : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
          fsMultiIface_ smSpecDF_ prngSMCodecDF_ .unit .unit .bool .bool :=
        Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
          (q + 1) B0 Δ (qep_c + 1) maxForwardJumps l t authH la
      let R := compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1) qR B0 P
      R.totalCost q ≤ ratchetCostBudget q (qep_c + 1) →
      OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R := by
    intro Δ l hΔ hl hlt P R htot
    have hAll : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.init ≤ 10 ^ 9 * (q + 2) ∧
        compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.finish ≤ 10 ^ 9 * (q + 2) ∧
        P.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
        P.finish.queries (fun _ => 1) (fun _ => 0) = 0 :=
      fsShifted_init_fin_costW B0 q qep_c Δ l t authH la hq192 hqep hΔ ht hl hlt
    have hres := compileFsMultiDFAtomic_init_finish_le ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      stage la j (qep_c + 1) qR B0 P hAll.1 hAll.2.1 hAll.2.2.1 hAll.2.2.2
    refine outerDF_hCost_of_raw hWin _ ?_ ?_ ?_
    · exact twenty_mul_le_cap (hres.1.trans (by omega))
    · exact handle_cost_le_of_totalCost R (by omega : 1 ≤ q) hq192 (by omega) htot
    · exact twenty_mul_le_cap (hres.2.trans (by omega))
  cases authH
  · simp only [Bool.false_eq_true, ↓reduceIte] at htLo ⊢
    have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨htLo, rfl⟩
    dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hg := redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded
      ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j qR q (qep_c + 1) t (by omega)
    rw [redFSAuthDFShiftedDir2PaperMultiAtomicProg, ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hg ⊢
    exact hcore 0 (t - 1) (by decide) (by omega) (by omega) hg.1
  · simp only [↓reduceIte] at htLo ⊢
    have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
    have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨htLo, rfl⟩
    dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hg := redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded
      ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j qR q (qep_c + 1) t (by omega)
    rw [redFSAuthDFShiftedPaperMultiAtomicProg, ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hg ⊢
    exact hcore 1 (t - 2) (by decide) (by omega) (by omega) hg.1

include hW in
private theorem paper_B_fs_u_hCost (qep_c : ℕ) (tL : Option ℕ) (par : Bool) (t j : ℕ)
    (stage la : Bool) (hqep : qep_c ≤ q + 4)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) (hj : j < q) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (if healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q then
        redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
          stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep_c + 1) tL par
       else dummyFsStage2AtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  rw [Finset.mem_Ico] at ht
  have hmin : min (qep_c + 1) (q + 11) = qep_c + 1 := Nat.min_eq_left (by omega)
  have hcond : healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q := by omega
  split_ifs
  have hgd : tL.getD 0 ≤ qep_c + 3 := (mem_admissible_getD_le htL).trans (by omega)
  have htLs : ∀ x, tL = some x → x ≤ min (qep_c + 1) (q + 11) + 3 := fun x hx =>
    (mem_admissible_some_le htL x hx).trans (by omega)
  have hg := redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded
    ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la (q * (t - healEpoch tL) + j)
    (min (2 * q) (q + 2)) q (qep_c + 1) tL par
  have hh := handle_cost_le_of_totalCost _ (by omega : 1 ≤ q) hq192 (by omega) hg.1
  let B0 := (q + 1) * (maxForwardJumps + 1); let qR := min (2 * q) (q + 2)
  let jIdx := q * (t - healEpoch tL) + j
  let mkR (b : Bool) : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      fsMultiIface_ smSpecDF_ prngSMCodecDF_ .unit .unit .bool .bool :=
    _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg
      (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps b la tL par
  have hb1 : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) (mkR true).init ≤ 10 ^ 9 * (q + 2) ∧
      compCostW (ckaOpC B0) ckaSampC (fun _ => 0) (mkR true).finish ≤ 10 ^ 9 * (q + 2) :=
    fsBucketMode_init_fin_costW B0 q qep_c true la tL par hq192 hqep hgd
  have hb2 : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) (mkR false).init ≤ 10 ^ 9 * (q + 2) ∧
      compCostW (ckaOpC B0) ckaSampC (fun _ => 0) (mkR false).finish ≤ 10 ^ 9 * (q + 2) :=
    fsBucketMode_init_fin_costW B0 q qep_c false la tL par hq192 hqep hgd
  let cCoin := Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
    (I := fsMultiIface_) (Γ := [.unit]) _root_.CryptoGames.CKA.CKASamp.bit .unit
  have hcCoinW : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) cCoin ≤ 210 := by
    simp [cCoin, compCostW, exprCostW, ckaSampC]
  have hcW := coinBranchRed_compCostW (ckaOpC B0) ckaSampC (fun _ => 0) cCoin (mkR true) (mkR false)
  let P := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 (mkR true) (mkR false)
  have hWi : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.init ≤ 2 * 10 ^ 9 * (q + 2) + 500 := by
    change compCostW (ckaOpC B0) ckaSampC (fun _ => 0) (coinBranchRed cCoin (mkR true) (mkR false)).init ≤ _
    have := hcW.1; dsimp only [mkR] at this; omega
  have hWf : compCostW (ckaOpC B0) ckaSampC (fun _ => 0) P.finish ≤ 2 * 10 ^ 9 * (q + 2) + 500 := by
    change compCostW (ckaOpC B0) ckaSampC (fun _ => 0) (coinBranchRed cCoin (mkR true) (mkR false)).finish ≤ _
    have := hcW.2.2; dsimp only [mkR] at this; omega
  have hQi : P.init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [P, ckaCoinBranchDFRed, coinBranchRed]
    simp only [Comp.queries,
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries, mkR,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen,
      _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC_queries, add_zero, max_self]
  have hQf : P.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [P, ckaCoinBranchDFRed, coinBranchRed]
    simp only [Comp.queries,
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries, mkR,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen, add_zero, max_self]
  have hres := compileFsMultiDFAtomic_init_finish_le ℓ Pt C Dh encPt encT (idsOf idA idB) lam
    stage la jIdx (qep_c + 1) qR B0 P hWi hWf hQi hQf
  have heq := redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt C Dh encPt encT (idsOf idA idB) lam
    stage la jIdx qR q (qep_c + 1) tL par htLs (by omega)
  refine outerDF_hCost_of_raw hWin _ ?_ hh ?_ <;>
    · rw [show redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
          stage la jIdx qR q (qep_c + 1) tL par =
        compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la jIdx (qep_c + 1)
          qR B0 P by simpa [hmin, P, mkR, B0, qR, jIdx] using heq]
      exact twenty_mul_le_cap (by omega)

local macro "clamped_df_hCost0" hpaper:term : tactic =>
  `(tactic| (
    by_cases hq : qep ≤ q + 4
    · rw [clamped_eq_raw_of_le C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
      exact $hpaper qep hq
    · rw [clamped_eq_clamp_of_gt C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions]
      exact $hpaper (q + 4) le_rfl))

local macro "clamped_df_hCost1" hpaper:term "," h1:term : tactic =>
  `(tactic| (
    by_cases hq : qep ≤ q + 4
    · rw [clamped_eq_raw_of_le C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
      exact $hpaper qep hq $h1
    · rw [clamped_eq_clamp_of_gt C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed, clampDFFsRed]
      split_ifs with hc
      · exact $hpaper (q + 4) le_rfl hc
      · exact outerDF_hCost_of_srcCap hWin hW _
          (dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5))))

local macro "clamped_df_hCost2" hpaper:term "," h1:term "," h2:term : tactic =>
  `(tactic| (
    by_cases hq : qep ≤ q + 4
    · rw [clamped_eq_raw_of_le C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
      exact $hpaper qep hq $h1 $h2
    · rw [clamped_eq_clamp_of_gt C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed, clampDFFsRed]
      split_ifs with hc
      · exact $hpaper (q + 4) le_rfl hc.1 hc.2
      · exact outerDF_hCost_of_srcCap hWin hW _
          (dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5))))

include hW in
theorem outerDFHCost_challSimDF :
    OuterDFHCost hWin q (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).challSimDF := by
  clamped_df_hCost0 (fun qc hqc => paper_challSimDF_hCost hWin hW C K idA idB Dh encPt encT decT lam qc hqc)

include hW in
theorem outerDFHCost_B_cka2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 2)) t) := by
  rw [Finset.mem_Ico] at ht
  clamped_df_hCost1 (fun qc hqc hlt =>
    paper_B_cka_shifted_hCost hWin hW C K idA idB Dh encPt encT decT lam true qc t hqc ht.1 hlt), ht.2

include hW in
theorem outerDFHCost_B_cka3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 3)) t) := by
  rw [Finset.mem_Ico] at ht
  clamped_df_hCost1 (fun qc hqc hlt =>
    paper_B_cka_shifted_hCost hWin hW C K idA idB Dh encPt encT decT lam false qc t hqc ht.1 hlt), ht.2

include hW in
theorem outerDFHCost_B_prng2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 2)) t) := by
  rw [Finset.mem_Ico] at ht
  clamped_df_hCost1 (fun qc hqc hlt =>
    paper_B_prng_shifted_hCost hWin hW C K idA idB Dh encPt encT decT lam false qc t hqc ht.1 hlt), ht.2

include hW in
theorem outerDFHCost_B_prng3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 3)) t) := by
  rw [Finset.mem_Ico] at ht
  clamped_df_hCost1 (fun qc hqc hlt =>
    paper_B_prng_shifted_hCost hWin hW C K idA idB Dh encPt encT decT lam true qc t hqc ht.1 hlt), ht.2

include hW in
theorem outerDFHCost_B_fs2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q)
    (stage la : Bool) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 2)) t) := by
  rw [Finset.mem_Ico] at ht
  clamped_df_hCost1 (fun qc hqc hlt =>
    paper_B_fs_shifted_hCost hWin hW C K idA idB Dh encPt encT decT lam false qc t j stage la hqc ht.1 hlt hj), ht.2

include hW in
theorem outerDFHCost_B_fs3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q)
    (stage la : Bool) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 3)) t) := by
  rw [Finset.mem_Ico] at ht
  clamped_df_hCost1 (fun qc hqc hlt =>
    paper_B_fs_shifted_hCost hWin hW C K idA idB Dh encPt encT decT lam true qc t j stage la hqc ht.1 hlt hj), ht.2

include hW in
theorem outerDFHCost_B_cka_u (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u
        tL par) := by
  clamped_df_hCost1 (fun qc hqc htL' =>
    paper_B_cka_u_hCost hWin hW C K idA idB Dh encPt encT decT lam qc hqc tL htL' par), htL

include hW in
theorem outerDFHCost_B_prng_u (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).B_prng_u tL par t) := by
  clamped_df_hCost2 (fun qc hqc htL' ht' =>
    paper_B_prng_u_hCost hWin hW C K idA idB Dh encPt encT decT lam qc hqc tL htL' par t ht'), htL, ht

include hW in
theorem outerDFHCost_B_fs_u (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q) (stage la : Bool) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) := by
  clamped_df_hCost2 (fun qc hqc htL' ht' =>
    paper_B_fs_u_hCost hWin hW C K idA idB Dh encPt encT decT lam qc tL par t j stage la hqc htL' ht' hj), htL, ht

end Exports

end Computational.Proofs.WordRAM.Session.OuterDFSimHCost
