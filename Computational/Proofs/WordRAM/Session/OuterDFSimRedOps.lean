/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported RedOps and RedGenOK1 theorems
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKit  -- proof-setup: allow-public-import RedGenOK1, f8SessQueryCodeAll, dfSessQueryCodeAll, dfSessQueryCode, fsSessQueryCode, and AnsPreds appear in exported theorems
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# `OuterDF` Complete `RedGenOK1` Closers and `simFig8` / `simDeliverForge` `RedOps` (`OuterDFSimRedOps`)

**Not trusted.** Completes operator coverage (`RedOps`) and code-generation (`RedGenOK1 35` at
`RAMMacros.none`, `64 ≤ w ≤ 192`) for the `OuterDF` slice of `v1SessionRedsHaltedClamped`:

* **§1 Closed `RedGenOK1 35` for `challSimDF`, `B_fs`, and `B_fs_u`**: combines
  `OuterDFReachWFOps.{v1SessionRedsHaltedClamped_challSimDF_redOps, v1SessionRedsHaltedClamped_B_fs_redOps, v1SessionRedsHaltedClamped_B_fs_u_redOps}`
  with `OuterDFNativeKit.fig8RedGenOK1_fig8DF` and `Fig8ChallCodecs.fig8RedGenOK1_fs`.
* **§2 Boolean `exprAllOps` / `compAllOps` bridge & `AtomicSessionBridge` SPQR/DR `CompOps`**:
  proves `sessOkOpB` (`sessUnliftedOpB` extended solely by `AtomicPureOp.spqrStateSplit`) on
  `spqrSendAtomicC`, `spqrRecvAtomicC`, `drSendAtomicC`, and `drReceiveAtomicC` via `liftExpr` /
  `liftCompEmpty`.
* **§3 Unconditional `RedOps sessOkOpB` and `InlineTbl`-parameterized `RedGenOK1 35` for
  `simFig8` and `simDeliverForge`**: discharges `simFig8HaltedRawStepC` and `dfStepHaltedC`
  modularly across all send, corrupt, and receive branches, and compiles both reductions at
  `sessSpqrExtCode` (`(compMFTbl ℓ Pt w).orElse extraTbl`) for any `extraTbl` satisfying
  `extraTbl.OK` and `extraTbl.Covers .spqrStateSplit` (instantiated by L1's
  `InlineSpqrStateSplit.atomicSpqrStateSplitTbl` or `InlineTbl.empty` once `compMFTbl` includes
  `.spqrStateSplit`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros)
open ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  AtomicPureOp AtomicSymOp AtomicGroupOp AtomicSpqrKemOp AtomicCurveCheckOp
  atomicSig atomicPureOps atomicFig8Ops atomicSessionOps
  fsaeadHeaderIface fig8SmIface fig8SmIfaceDF)
open SessionPrim (sessPrimSpec)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (orE isSomeE otherE pGet sendsInE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (Bytes paramsV1 toU8 v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimRedOps

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_OK compMFOpB
  compMFOpB_covers compLitK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode GenOK compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR compOps_reSampC)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij fig8SmWireBij
  fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps withAtomicSmp ptStbl
  sessBaseIface noSamp isSamplePt dropSamplePtC liftSessBaseRed reSampEC sessReSampFn
  sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessUnliftedOpB sessPureExtCode
  sessBaseExtCodeC reSampEC_sessBaseExtCodeC_eq gen_of_asmOn_exprOn)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsChalAnsA fig8ChalAnsA
  fig8DFChalAnsA fsSessQueryCode dfSessQueryCode fig8RedGenOK1_fs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (f8SessQueryCodeAll f8SessQueryCodeAll_ok
  dfSessQueryCodeAll dfSessQueryCodeAll_ok fig8RedGenOK1_fig8DF)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftExtCode sessLiftOpPred
  sessInlineExtCode_extOKOn_false compileExpr_sessLiftExtCode_genOK)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (
  v1SessionRedsHaltedClamped_challSimDF_redOps
  v1SessionRedsHaltedClamped_B_fs_redOps
  v1SessionRedsHaltedClamped_B_fs_u_redOps
  v1SessionRedsHaltedClamped_simFig8_eq
  v1SessionRedsHaltedClamped_simDeliverForge_eq)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (exprAllOps compAllOps
  exprAllOps_renExpr compAllOps_renComp compAllOps_wk1Comp)

/-! ## 1. Closed `RedGenOK1 35` for `challSimDF`, `B_fs`, and `B_fs_u` -/

section DeliverForgeRedGenOK1

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `challSimDF` on
`v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_challSimDF_redGenOK1 {w cap capNat : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).challSimDF
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f J_re BR R₀
  exact fig8RedGenOK1_fig8DF hw64 hw192 hcap hcapNat hLawfulPt hPt R₀
    (v1SessionRedsHaltedClamped_challSimDF_redOps C K idA idB Dh encPt encT decT lam qep q)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `B_fs stage la j tL t` on
`v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_B_fs_redGenOK1 {w cap capNat : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fsChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f J_re BR R₀
  exact fig8RedGenOK1_fs hw64 hw192 hcap hcapNat hLawfulPt hPt R₀
    (v1SessionRedsHaltedClamped_B_fs_redOps C K idA idB Dh encPt encT decT lam qep q
      stage la j tL t)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `B_fs_u stage la j tL par t` on
`v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_B_fs_u_redGenOK1 {w cap capNat : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fsChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f J_re BR R₀
  exact fig8RedGenOK1_fs hw64 hw192 hcap hcapNat hLawfulPt hPt R₀
    (v1SessionRedsHaltedClamped_B_fs_u_redOps C K idA idB Dh encPt encT decT lam qep q
      stage la j tL par t)

end DeliverForgeRedGenOK1

/-! ## 2. Boolean `exprAllOps` / `compAllOps` Reflection & `AtomicSessionBridge` SPQR/DR Lemmas -/

section BoolOpReflection

/-- `exprAllOps p e = true` iff `ExprOps (fun o => p o = true) e`. -/
theorem exprAllOps_eq_true_iff {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool) :
    ∀ {Γ : List (Ty S0)} {t : Ty S0} (e : Expr O0 Γ t),
      exprAllOps p e = true ↔ ExprOps (fun o => p o = true) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    ⟨fun _ => trivial, fun _ => rfl⟩
  | _, _, .op o a => by
    dsimp only [exprAllOps, ExprOps]; rw [Bool.and_eq_true, exprAllOps_eq_true_iff p a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    exprAllOps_eq_true_iff p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
    dsimp only [exprAllOps, ExprOps]
    rw [Bool.and_eq_true, exprAllOps_eq_true_iff p a, exprAllOps_eq_true_iff p b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => by
    dsimp only [exprAllOps, ExprOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p c,
      exprAllOps_eq_true_iff p a, exprAllOps_eq_true_iff p b, and_assoc]

/-- `compAllOps p c = true` iff `CompOps (fun o => p o = true) c`. -/
theorem compAllOps_eq_true_iff {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I0 : Iface S0 T} (p : O0.Op → Bool) :
    ∀ {Γ : List (Ty S0)} {t : Ty S0} (c : Comp O0 I0 Γ t),
      compAllOps p c = true ↔ CompOps (fun o => p o = true) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprAllOps_eq_true_iff p e
  | _, _, .bind c k => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, compAllOps_eq_true_iff p c, compAllOps_eq_true_iff p k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p b,
      compAllOps_eq_true_iff p c, compAllOps_eq_true_iff p d, and_assoc]
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, exprAllOps_eq_true_iff p e, compAllOps_eq_true_iff p body]
  | _, _, .consumeFirstM _ l body mk => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p l,
      compAllOps_eq_true_iff p body, exprAllOps_eq_true_iff p mk, and_assoc]
  | _, _, .foldM _ l z body => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p l,
      exprAllOps_eq_true_iff p z, compAllOps_eq_true_iff p body, and_assoc]

/-! ### `pureOkOpB`, `sessOkOpB`, `e2eOkOp`, and `AtomicSessionBridge` lifting -/

/-- Pure op coverage predicate extending `CompMFTable.compMFOpB` solely by `.spqrStateSplit`. -/
@[expose] def pureOkOpB : AtomicPureOp → Bool
  | .spqrStateSplit => true
  | o => compMFOpB o

/-- Pre-lift operator coverage on `atomicSessionOps` allowing `.spqrStateSplit` alongside
`sessUnliftedOpB`. -/
@[expose] def sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => pureOkOpB p
  | .inl (.inl (.inl (.inr _))) => true
  | .inl (.inl (.inr _)) => true
  | .inl (.inr _) => true
  | .inr _ => true

theorem sessOkOpB_imp_or_spqrSplit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : sessOkOpB o = true) :
    sessUnliftedOpB o = true ∨ o = .inl (.inl (.inl (.inl .spqrStateSplit))) := by
  rcases o with ((((p | _) | _) | _) | _)
  · by_cases hp : p = .spqrStateSplit
    · exact Or.inr (hp ▸ rfl)
    · cases p <;> first | exact absurd rfl hp | exact Or.inl h
  all_goals exact Or.inl rfl

section E2EBridge

open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
  (E2EPureOp E2ECurveCheckOp E2ECryptoOp e2eSig e2eOps e2eCurveCheckOps)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCurveOp e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks spqrSendComp spqrRecvComp)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drSendC drReceiveC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  sessPureOp sessSymOp sessCurveOp sessSpqrKemOp
  liftPureOpExpr liftCurveOpExpr liftCryptoOpExpr liftOpExpr
  liftExpr emptyE2EIface liftCompEmpty renExpr renComp wk1Comp
  spqrSendAtomicC spqrRecvAtomicC drSendAtomicC drReceiveAtomicC)

section BridgeHelpers

variable {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool)

@[simp] private theorem ea_v0 {Γ : List (Ty S0)} {t : Ty S0} :
    exprAllOps p (Expr.v0 : Expr O0 (t :: Γ) t) = true := rfl
@[simp] private theorem ea_v1 {Γ : List (Ty S0)} {t a : Ty S0} :
    exprAllOps p (Expr.v1 : Expr O0 (a :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v2 {Γ : List (Ty S0)} {t a b : Ty S0} :
    exprAllOps p (Expr.v2 : Expr O0 (a :: b :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v3 {Γ : List (Ty S0)} {t a b c : Ty S0} :
    exprAllOps p (Expr.v3 : Expr O0 (a :: b :: c :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v4 {Γ : List (Ty S0)} {t a b c d : Ty S0} :
    exprAllOps p (Expr.v4 : Expr O0 (a :: b :: c :: d :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_orE {Γ : List (Ty S0)} (a b : Expr O0 Γ .bool) :
    exprAllOps p (orE a b) = (exprAllOps p a && exprAllOps p b) := by
  dsimp only [orE, exprAllOps]; cases exprAllOps p a <;> rfl
@[simp] private theorem ea_isSomeE {Γ : List (Ty S0)} {t : Ty S0} (e : Expr O0 Γ (.opt t)) :
    exprAllOps p (isSomeE e) = exprAllOps p e := by
  dsimp only [isSomeE, exprAllOps]; cases exprAllOps p e <;> rfl
@[simp] private theorem ea_otherE {Γ : List (Ty S0)} (e : Expr O0 Γ .bool) :
    exprAllOps p (otherE e) = exprAllOps p e := rfl
@[simp] private theorem ea_pGet {Γ : List (Ty S0)} {t : Ty S0}
    (m : Expr O0 Γ (.prod t t)) (q : Expr O0 Γ .bool) :
    exprAllOps p (pGet m q) = (exprAllOps p m && exprAllOps p q) := by
  dsimp only [pGet, exprAllOps, Expr.v0]; cases exprAllOps p m <;> cases exprAllOps p q <;> rfl
@[simp] private theorem ea_sendsInE {Γ : List (Ty S0)} (q : Expr O0 Γ .bool) (ep : Expr O0 Γ .nat) :
    exprAllOps p (sendsInE q ep) = (exprAllOps p q && exprAllOps p ep) := by
  dsimp only [sendsInE, exprAllOps, Expr.v0]; cases exprAllOps p q <;> cases exprAllOps p ep <;> rfl

end BridgeHelpers

private def e2ePureOkB : E2EPureOp → Bool
  | .pbytesLit _ v => decide (v.length ≤ compLitK)
  | .bytesLit _ v => decide (v.length ≤ compLitK)
  | .encodeSessionRecord => false
  | _ => true

section E2EPriv

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private def e2eOkOp : (e2eOps ℓ P C K decT encT).Op → Bool
  | .inl o => e2ePureOkB o
  | .inr _ => true

@[simp] private theorem ea_e2ePureOp {Γ : List (Ty (e2eSig ℓ))} (o : E2EPureOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ)) :
    exprAllOps e2eOkOp (e2ePureOp o a) = (e2ePureOkB o && exprAllOps e2eOkOp a) := rfl

@[simp] private theorem ea_e2eCurveOp {Γ : List (Ty (e2eSig ℓ))} (cc : E2ECurveCheckOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ ((e2eCurveCheckOps ℓ decT encT).dom cc)) :
    exprAllOps e2eOkOp (e2eCurveOp cc a) = exprAllOps e2eOkOp a := rfl

@[simp] private theorem ea_e2eCryptoOp {Γ : List (Ty (e2eSig ℓ))} (c : E2ECryptoOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (c.dom ℓ)) :
    exprAllOps e2eOkOp (e2eCryptoOp c a) = exprAllOps e2eOkOp a := rfl

@[simp] private theorem ea_renExpr_e2e {Γ Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    exprAllOps e2eOkOp (renExpr f e) = exprAllOps e2eOkOp e :=
  exprAllOps_renExpr e2eOkOp f e

@[simp] private theorem ca_renComp_e2e {ι : Type} {T : OracleSpec ι} {I0 : Iface (e2eSig ℓ) T}
    {Γ Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (f : ∀ {u}, Var Γ u → Var Δ u)
    (c : Comp (e2eOps ℓ P C K decT encT) I0 Γ t) :
    compAllOps e2eOkOp (renComp f c) = compAllOps e2eOkOp c :=
  compAllOps_renComp e2eOkOp f c

@[simp] private theorem ca_wk1Comp_e2e {ι : Type} {T : OracleSpec ι} {I0 : Iface (e2eSig ℓ) T}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} (c : Comp (e2eOps ℓ P C K decT encT) I0 [a] b) :
    compAllOps e2eOkOp (wk1Comp (Γ := Γ) c) = compAllOps e2eOkOp c :=
  compAllOps_wk1Comp e2eOkOp c

@[simp] private theorem e2eOk_spqrSendComp {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B 32)
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512)) :
    compAllOps e2eOkOp (spqrSendComp (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I0 e) = exprAllOps e2eOkOp e := by
  dsimp only [spqrSendComp, compAllOps]
  change (exprAllOps e2eOkOp e && true) = exprAllOps e2eOkOp e; exact Bool.and_true _

@[simp] private theorem e2eOk_spqrRecvComp {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B 32)
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B 32))) :
    compAllOps e2eOkOp (spqrRecvComp (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I0 e) = exprAllOps e2eOkOp e := by
  dsimp only [spqrRecvComp, compAllOps]
  change (exprAllOps e2eOkOp e && true) = exprAllOps e2eOkOp e; exact Bool.and_true _

private theorem e2eOk_optBytes32LitE_le {Γ : List (Ty (e2eSig ℓ))} (opt : Option Bytes)
    (h : ∀ bs ∈ opt, bs.length ≤ 128) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.optBytes32LitE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) opt) = true := by
  cases opt with
  | none => rfl
  | some bs =>
    have hbs := h bs rfl
    simp [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.optBytes32LitE, exprAllOps, e2ePureOkB, compLitK, hbs]

@[simp] private theorem e2eOk_sendAddrsE {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) =
      exprAllOps e2eOkOp isB := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE, exprAllOps]
  rw [e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .B .A),
    e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .A .B)]
  simp

@[simp] private theorem e2eOk_expectedAddrsE {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) =
      exprAllOps e2eOkOp isB := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE, exprAllOps]
  rw [e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .A .B),
    e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .B .A)]
  simp

@[simp] private theorem e2eOk_drSendPostE {Γ : List (Ty (e2eSig ℓ))}
    (gE mE partsE scE remIdE pqOutE) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)
      gE mE partsE scE remIdE pqOutE) =
      (exprAllOps e2eOkOp gE && exprAllOps e2eOkOp mE &&
        (exprAllOps e2eOkOp partsE &&
          (exprAllOps e2eOkOp scE && (exprAllOps e2eOkOp remIdE && exprAllOps e2eOkOp pqOutE)))) := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRk,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPrevCtr,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPend,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpEp,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpCEps,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRcs,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE]
  simp [exprAllOps, e2ePureOkB]

@[simp] private theorem e2eOk_drSendC {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (e) :
    compAllOps e2eOkOp (drSendC (spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) =
      exprAllOps e2eOkOp e := by
  dsimp only [drSendC, spqrDslHooks,
    Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPreE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpSc,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPqSt]
  simp [exprAllOps, compAllOps, e2ePureOkB]

@[simp] private theorem e2eOk_drRecvFinishE {Γ : List (Ty (e2eSig ℓ))}
    (cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvFinishE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)
      cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) =
      ((exprAllOps e2eOkOp cE && exprAllOps e2eOkOp partsE) &&
        ((exprAllOps e2eOkOp remIdE && (exprAllOps e2eOkOp msgCtrE && exprAllOps e2eOkOp msgCtE)) &&
          (exprAllOps e2eOkOp midE && (exprAllOps e2eOkOp consOutE && exprAllOps e2eOkOp pqOutE)))) := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvFinishE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk]
  simp [exprAllOps, e2ePureOkB]

@[simp] private theorem e2eOk_drReceiveC {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (e) :
    compAllOps e2eOkOp (drReceiveC (spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) =
      exprAllOps e2eOkOp e := by
  dsimp only [drReceiveC, spqrDslHooks,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvPreE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvChainSetupE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvDhStepE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvConsumeC,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvTakeSkippedE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvAfterAdvE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.pushEvict5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.drop1BE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.getDZero5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.findChainWithIdx5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.replaceFirstChain5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.takeSkippedFromListE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.advanceSingleChainC,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRk,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPrevCtr,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpEp,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpCEps,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpSc,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRcs,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPqSt]
  simp [exprAllOps, compAllOps, e2ePureOkB]

end E2EPriv

section SessLiftPriv

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[simp high] private theorem ea_sessPureOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = (pureOkOpB o && exprAllOps sessOkOpB a) := rfl

@[simp high] private theorem ea_sessPtEncOp {Γ : List (Ty (atomicSig ℓ Pt))} (o) (a : Expr AOps Γ _) :
    exprAllOps sessOkOpB (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPtEncOp
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) =
      exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessSymOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSymOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (sessSymOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessGroupOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessGroupOp
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) =
      exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessPtDecOp {Γ : List (Ty (atomicSig ℓ Pt))} (o) (a : Expr AOps Γ _) :
    exprAllOps sessOkOpB (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPtDecOp
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) =
      exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessCurveOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicCurveCheckOp)
    (a : Expr AOps Γ _) :
    exprAllOps sessOkOpB (sessCurveOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessSpqrKemOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSpqrKemOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (sessSpqrKemOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

private theorem liftPureOpExpr_sessOkOpB {Γ : List (Ty (atomicSig ℓ Pt))}
    (p : E2EPureOp)
    (a : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (p.dom ℓ)))
    (ho : e2ePureOkB p = true) (ha : exprAllOps sessOkOpB a = true) :
    exprAllOps sessOkOpB
      (liftPureOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) p a) = true := by
  cases p <;> dsimp only [e2ePureOkB, liftPureOpExpr] at ho ⊢ <;>
    simp [pureOkOpB, compMFOpB, ho, ha]

private theorem liftCurveOpExpr_sessOkOpB {Γ : List (Ty (atomicSig ℓ Pt))}
    (cc : E2ECurveCheckOp)
    (a : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        ((e2eCurveCheckOps ℓ decT encT).dom cc)))
    (ha : exprAllOps sessOkOpB a = true) :
    exprAllOps sessOkOpB
      (liftCurveOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) cc a) = true := by
  cases cc <;> dsimp only [liftCurveOpExpr] <;> simp [ha]

private theorem liftCryptoOpExpr_sessOkOpB {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : E2ECryptoOp)
    (a : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (c.dom ℓ)))
    (ha : exprAllOps sessOkOpB a = true) :
    exprAllOps sessOkOpB
      (liftCryptoOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) c a) = true := by
  cases c <;> dsimp only [liftCryptoOpExpr] <;>
    simp [exprAllOps, sessOkOpB, pureOkOpB, compMFOpB, compLitK, ha] <;> exact ha

private theorem liftOpExpr_sessOkOpB {Γ : List (Ty (atomicSig ℓ Pt))} :
    (o : (e2eOps ℓ zeroPqxdhPrims C K decT encT).Op) →
    (a : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        ((e2eOps ℓ zeroPqxdhPrims C K decT encT).dom o))) →
    e2eOkOp o = true → exprAllOps sessOkOpB a = true →
    exprAllOps sessOkOpB
      (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) = true
  | .inl p, a, ho, ha => liftPureOpExpr_sessOkOpB p a ho ha
  | .inr (.inl cc), a, _, ha => liftCurveOpExpr_sessOkOpB cc a ha
  | .inr (.inr c), a, _, ha => liftCryptoOpExpr_sessOkOpB c a ha

private theorem liftExpr_sessOkOpB :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      exprAllOps e2eOkOp e = true →
        exprAllOps sessOkOpB
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    fun _ => rfl
  | _, _, .op o a => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    exact liftOpExpr_sessOkOpB o _ h.1 (liftExpr_sessOkOpB a h.2)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    fun h => liftExpr_sessOkOpB a h
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]; rw [liftExpr_sessOkOpB a h.1, liftExpr_sessOkOpB b h.2]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_sessOkOpB c h.1.1, liftExpr_sessOkOpB a h.1.2, liftExpr_sessOkOpB b h.2]; rfl

private theorem liftCompEmpty_sessOkOpB {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t),
      compAllOps e2eOkOp c = true →
        compAllOps sessOkOpB
          (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I' := I') c) = true
  | _, _, .ret e => fun h => liftExpr_sessOkOpB e h
  | _, _, .sample s _ | _, _, .query s _ => s.elim
  | _, _, .bind c k => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftCompEmpty_sessOkOpB c h.1, liftCompEmpty_sessOkOpB k h.2]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftExpr_sessOkOpB b h.1.1, liftCompEmpty_sessOkOpB c h.1.2, liftCompEmpty_sessOkOpB d h.2]; rfl
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    fun h => by
      dsimp only [compAllOps] at h; rw [Bool.and_eq_true] at h
      dsimp only [liftCompEmpty, compAllOps]
      rw [liftExpr_sessOkOpB e h.1, liftCompEmpty_sessOkOpB body h.2]; rfl
  | _, _, .consumeFirstM _ l body mk => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftExpr_sessOkOpB l h.1.1, liftCompEmpty_sessOkOpB body h.1.2, liftExpr_sessOkOpB mk h.2]; rfl
  | _, _, .foldM _ l z body => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftExpr_sessOkOpB l h.1.1, liftExpr_sessOkOpB z h.1.2, liftCompEmpty_sessOkOpB body h.2]; rfl

end SessLiftPriv

/-- Closed `compAllOps sessOkOpB` for `spqrSendAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_spqrSendAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (spqrSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [spqrSendAtomicC, compAllOps]
  rw [compAllOps_wk1Comp, liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

/-- Closed `compAllOps sessOkOpB` for `spqrRecvAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_spqrRecvAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (spqrRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [spqrRecvAtomicC, compAllOps]
  rw [compAllOps_wk1Comp, liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

/-- Closed `compAllOps sessOkOpB` for `drSendAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_drSendAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [drSendAtomicC, compAllOps]
  rw [compAllOps_wk1Comp, liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

/-- Closed `compAllOps sessOkOpB` for `drReceiveAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_drReceiveAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [drReceiveAtomicC, compAllOps]
  rw [compAllOps_wk1Comp, liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

end E2EBridge
end BoolOpReflection

/-! ## 3. `simFig8` and `simDeliverForge` Step `CompOps` and `RedGenOK1` Closers -/

section SimStepOps

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric
  (AstCostSpec astExprM astCompM badOpSpec compOps_of_badOp_zero)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedRawStepC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)

omit [SampleableType Pt] in
private theorem ast_cryptoOptBytesLitE_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (a? : Option Bytes) (ha : ∀ v, a? = some v → v.length ≤ 36) :
    astExprM (badOpSpec (O := AOps) I sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := Γ) a?) ≤ 0 := by
  rcases a? with _ | v
  · exact Nat.le_refl 0
  · have hv := ha v rfl
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, astExprM, badOpSpec,
      sessOkOpB, pureOkOpB, compMFOpB, compLitK]
    simp [decide_eq_true (by omega : v.length ≤ 128)]

omit [SampleableType Pt] in
private theorem ast_snapOptBytesLitE_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (a? : Option Bytes) (ha : ∀ v, a? = some v → v.length ≤ 36) :
    astExprM (badOpSpec (O := AOps) I sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := Γ) a?) ≤ 0 := by
  rcases a? with _ | v
  · exact Nat.le_refl 0
  · have hv := ha v rfl
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, astExprM, badOpSpec,
      sessOkOpB, pureOkOpB, compMFOpB, compLitK]
    simp [decide_eq_true (by omega : v.length ≤ 128)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem liftRen_eq_local {S : Sig} {a : Ty S} {Γ Δ : List (Ty S)}
    (f : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
    ReductionDsl.liftRen (fun ⦃_⦄ w => f w) := by
  funext u v; rcases v with _ | w' <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem renExpr_eq_renameM_local {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e =
      e.renameM (fun ⦃_⦄ v => f v) := by
  induction e generalizing Δ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Expr.renameM, liftRen_eq_local, *]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem renComp_eq_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c =
      c.renameM (fun ⦃_⦄ v => f v) := by
  induction c generalizing Δ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      Comp.renameM, renExpr_eq_renameM_local, liftRen_eq_local, *]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_renExpr_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S O I) {Γ Δ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    astExprM sp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e) =
      astExprM sp e := by
  rw [renExpr_eq_renameM_local]
  exact Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM_renameM sp _ e

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astCompM_renComp_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S O I) {Γ Δ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    astCompM sp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) =
      astCompM sp c := by
  rw [renComp_eq_renameM_local]
  exact Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM_renameM sp _ c

omit [SampleableType Pt] in
private theorem astExprM_liftFig8Expr_badOp {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      astExprM (badOpSpec (O := AOps) I sessOkOpB)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
        astExprM (badOpSpec (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
          (fun o => sessOkOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Sum.inl (Sum.inl o)))) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      exact congrArg _ (astExprM_liftFig8Expr_badOp (I := I) a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_badOp (I := I) a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_badOp (I := I) a, astExprM_liftFig8Expr_badOp (I := I) b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_badOp (I := I) a, astExprM_liftFig8Expr_badOp (I := I) b,
        astExprM_liftFig8Expr_badOp (I := I) c]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_badOp_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (p : O.Op → Bool) :
    ∀ {Γ t} (e : Expr O Γ t), astExprM (badOpSpec I₁ p) e = astExprM (badOpSpec I₂ p) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [astExprM]; exact congrArg _ (astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]
      rw [astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a, astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [astExprM]
      rw [astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a, astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p b,
        astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p c]; rfl

private theorem astCompM_liftCoinToFig8C_badOp :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t),
      astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C c) =
        astCompM (badOpSpec (O := AOps) (ReductionDsl.coinOnlyIface ℓ Pt) sessOkOpB) c
  | _, _, .ret e | _, _, .sample _ e => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)]; rfl
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_badOp c, astCompM_liftCoinToFig8C_badOp k]; rfl
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt),
        astCompM_liftCoinToFig8C_badOp c, astCompM_liftCoinToFig8C_badOp d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt),
        astCompM_liftCoinToFig8C_badOp b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ l,
        astCompM_liftCoinToFig8C_badOp p,
        astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ mk]; rfl
  | _, _, .foldM _ l z b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ l,
        astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ z,
        astCompM_liftCoinToFig8C_badOp b]; rfl

omit [SampleableType Pt] in
private theorem badOp_pbytesLit_idKey {ι : Type} {T : OracleSpec ι} (I : Iface ASig T)
    (ik : IdentityKey) :
    (badOpSpec (O := AOps) I sessOkOpB).cOp
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (AtomicPureOp.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)))))) ≤ 0 := by
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  dsimp only [badOpSpec, sessOkOpB, pureOkOpB, compMFOpB, compLitK]; simp [hlen]

omit [SampleableType Pt] in
private theorem ast_idKeyAtomLitE_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (ik : IdentityKey) :
    astExprM (badOpSpec (O := AOps) I sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.idKeyAtomLitE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := Γ) ik) ≤ 0 := by
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.idKeyAtomLitE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, astExprM, badOpSpec,
    sessOkOpB, pureOkOpB, compMFOpB, compLitK]
  simp [hlen]

local macro "setup_sess_ast_hyps " I:term ", " idA:ident ", " idB:ident : tactic =>
  `(tactic| (
    have hRE1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr AOps Γ t) =>
      astExprM_renExpr_local (badOpSpec (O := AOps) $I sessOkOpB) f e
    have hRC1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp AOps $I Γ t) =>
      astCompM_renComp_local (badOpSpec (O := AOps) $I sessOkOpB) f c
    have hLF := fun {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
      astExprM_liftFig8Expr_badOp (I := $I) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e
    have hIdA := badOp_pbytesLit_idKey (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) $I $idA
    have hIdB := badOp_pbytesLit_idKey (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) $I $idB
    have hIdAE := fun {Γ : List (Ty ASig)} (ik : IdentityKey) =>
      ast_idKeyAtomLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := $I) (Γ := Γ) ik
    have hcAB := fun {Γ : List (Ty ASig)} =>
      ast_cryptoOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := $I) (Γ := Γ)
        (paramsV1 C K $idA $idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
    have hcBA := fun {Γ : List (Ty ASig)} =>
      ast_cryptoOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := $I) (Γ := Γ)
        (paramsV1 C K $idA $idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)
    have hsAB := fun {Γ : List (Ty ASig)} =>
      ast_snapOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := $I) (Γ := Γ)
        (paramsV1 C K $idA $idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
    have hsBA := fun {Γ : List (Ty ASig)} =>
      ast_snapOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := $I) (Γ := Γ)
        (paramsV1 C K $idA $idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)))

private theorem ast_simFig8HaltedStepSendC (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8HaltedStepSendC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q) ≤ 0 := by
  setup_sess_ast_hyps (fig8SmIface ℓ Pt), idA, idB
  have hRE2 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u)
      (e : Expr AOps Γ t) =>
    astExprM_renExpr_local (badOpSpec (O := AOps) (ReductionDsl.coinOnlyIface ℓ Pt) sessOkOpB) f e
  have hRC2 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u)
      (c : Comp AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_renComp_local (badOpSpec (O := AOps) (ReductionDsl.coinOnlyIface ℓ Pt) sessOkOpB) f c
  have hLC := fun {Γ : List (Ty ASig)} {t : Ty ASig}
      (c : Comp AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_liftCoinToFig8C_badOp (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) c
  auto_ast

private theorem ast_simFig8StepCorrC (idA idB : IdentityKey) (q : ℕ) :
    astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.simFig8StepCorrC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q) ≤ 0 := by
  setup_sess_ast_hyps (fig8SmIface ℓ Pt), idA, idB
  auto_ast

private theorem ast_semFwdHookAtomicC (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semFwdHookAtomicC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB L qep B_cap T Kc (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) inpE := by
  setup_sess_ast_hyps (fig8SmIface ℓ Pt), idA, idB
  auto_ast

private theorem ast_simFig8RecvHookC (idA idB : IdentityKey) (qep q : ℕ) :
    let fwdSpec := Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd
      C K Dh encPt encT decT lam idA idB qep q
      fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.recvHookOfBranchesC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB q sameSpec.comp newSpec.comp) ≤ 0 := by
  dsimp only [
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd]
  setup_sess_ast_hyps (fig8SmIface ℓ Pt), idA, idB
  have hFwd := fun (L qep' B_cap T Kc : ℕ) {Γ : List (Ty ASig)} inpE =>
    ast_semFwdHookAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L qep' B_cap T Kc (Γ := Γ) inpE
  auto_ast

private theorem ast_simHaltedStepDispatchC (q : ℕ) (cSend cCorr cRecv)
    (hSend : astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) cSend ≤ 0)
    (hCorr : astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) cCorr ≤ 0)
    (hRecv : astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) cRecv ≤ 0) :
    astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simHaltedStepDispatchC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I' := fig8SmIface ℓ Pt) q cSend cCorr cRecv) ≤ 0 := by
  have hRE1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr AOps Γ t) =>
    astExprM_renExpr_local (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) f e
  have hRC1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp AOps (fig8SmIface ℓ Pt) Γ t) =>
    astCompM_renComp_local (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) f c
  auto_ast

theorem compAllOps_simFig8HaltedRawStepC (idA idB : IdentityKey) (qep q : ℕ) :
    compAllOps sessOkOpB (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
      lam qep q) = true :=
  (compAllOps_eq_true_iff sessOkOpB _).2 <|
    compOps_of_badOp_zero sessOkOpB _ <|
      ast_simHaltedStepDispatchC q _ _ _
        (ast_simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q)
        (ast_simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q)
        (ast_simFig8RecvHookC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q)

private theorem ast_dfSendStepHaltedC (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stE qE m0E chalE rOptE) :
    astCompM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendStepHaltedC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB qep q (Γ := Γ) stE qE m0E chalE rOptE) ≤
      astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) stE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) qE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) m0E +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) chalE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) rOptE := by
  setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
  auto_ast

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendStepHaltedC

private theorem ast_fwdHookC (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) :
    astCompM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdHookC
        C K idA idB Dh encPt encT decT lam qep q (Γ := Γ)
        stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) ≤
      astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) stE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) qBE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) wE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) isDelE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) ci?E +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) pkE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) pq'E +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) honestCE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) c'E := by
  setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
  auto_ast

private theorem ast_fwdEvictC (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stE qBE wE isDelE pkE pq'E c'E) :
    astCompM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdEvictC
        C K idA idB Dh encPt encT decT lam qep q (Γ := Γ)
        stE qBE wE isDelE pkE pq'E c'E) ≤
      astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) stE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) qBE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) wE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) isDelE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) pkE +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) pq'E +
        astExprM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) c'E := by
  setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
  auto_ast

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdHookC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdEvictC

private theorem ast_ite_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {ok : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (hb : astExprM (badOpSpec I ok) b ≤ 0)
    (hc : astCompM (badOpSpec I ok) c ≤ 0)
    (hd : astCompM (badOpSpec I ok) d ≤ 0) :
    astCompM (badOpSpec I ok) (.ite b c d) ≤ 0 := by
  dsimp only [astCompM, badOpSpec] at hb hc hd ⊢; omega

private theorem ast_caseOpt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {ok : O.Op → Bool} {Γ : List (Ty S)} {a t : Ty S}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : astExprM (badOpSpec I ok) e ≤ 0)
    (hn : astCompM (badOpSpec I ok) n ≤ 0)
    (hs : astCompM (badOpSpec I ok) s ≤ 0) :
    astCompM (badOpSpec I ok) (.caseOpt e n s) ≤ 0 := by
  dsimp only [astCompM, badOpSpec] at he hn hs ⊢; omega

private theorem ast_ret_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {ok : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ t} (he : astExprM (badOpSpec I ok) e ≤ 0) :
    astCompM (badOpSpec I ok) (.ret e) ≤ 0 := by
  dsimp only [astCompM, badOpSpec] at he ⊢; omega

private theorem ast_fwdRecvNewC (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvNewC
        C K idA idB Dh encPt encT decT lam qep q) ≤ 0 := by
  setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
  unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvNewC
  refine ast_ite_le (by auto_ast) (ast_ret_le (by auto_ast))
    (ast_ite_le (by auto_ast) (ast_ret_le (by auto_ast))
      (ast_ite_le (by auto_ast) (ast_ret_le (by auto_ast))
        (ast_caseOpt_le (by auto_ast) (ast_ret_le (by auto_ast))
          (ast_ite_le (by auto_ast)
            ((ast_fwdEvictC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) idA idB qep q _ _ _ _ _ _ _).trans (by auto_ast))
            ((ast_fwdHookC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) idA idB qep q _ _ _ _ _ _ _ _ _).trans (by auto_ast))))))

private theorem ast_fwdRecvSameC (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvSameC
        C K idA idB Dh encPt encT decT lam qep q) ≤ 0 := by
  setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
  unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvSameC
  exact ast_ite_le (by auto_ast) (ast_ret_le (by auto_ast))
    ((ast_fwdHookC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB qep q _ _ _ _ _ _ _ _ _).trans (by auto_ast))

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvNewC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRecvSameC

private theorem ast_dfRecvHookC (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd.dfRecvHookC
        C K idA idB Dh encPt encT decT lam qep q) ≤ 0 := by
  setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
  have hNew := ast_fwdRecvNewC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
  have hSame := ast_fwdRecvSameC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
  auto_ast

attribute [local irreducible]
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd.dfRecvHookC

theorem compAllOps_dfStepHaltedC (idA idB : IdentityKey) (qep q : ℕ) :
    compAllOps sessOkOpB (dfStepHaltedC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
      lam qep q) = true :=
  (compAllOps_eq_true_iff sessOkOpB _).2 <|
    compOps_of_badOp_zero sessOkOpB _ <| by
      setup_sess_ast_hyps (fig8SmIfaceDF ℓ Pt), idA, idB
      have hSend := fun {Γ : List (Ty ASig)} stE qE m0E chalE rOptE =>
        ast_dfSendStepHaltedC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γ) stE qE m0E chalE rOptE
      have hRecv := ast_dfRecvHookC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
      auto_ast

/-! ### Top-level `RedOps` & `RedGenOK1` closers on `v1SessionRedsHaltedClamped` -/

/-- **Unconditional `RedOps sessOkOpB` on `R.simFig8`** (`sessUnliftedOpB` + `.spqrStateSplit`). -/
theorem v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHaltedReal]
  split_ifs with hℓ
  · exact ⟨compOps_of_badOp_zero sessOkOpB _ (by auto_ast),
      (compAllOps_eq_true_iff sessOkOpB _).1
        (compAllOps_simFig8HaltedRawStepC idA idB (min qep (q + 4)) q), trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩

/-- **Unconditional `RedOps sessOkOpB` on `R.simDeliverForge`**
(`sessUnliftedOpB` + `.spqrStateSplit`). -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted]
  split_ifs with hℓ
  · exact ⟨compOps_of_badOp_zero sessOkOpB _ (by auto_ast),
      (compAllOps_eq_true_iff sessOkOpB _).1
        (compAllOps_dfStepHaltedC idA idB (min qep (q + 4)) q), trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩

/-- Macro-free `ExtCode` on `atomicSessionOps` extending `compMFTbl ℓ Pt w` by `extraTbl`
(for `.spqrStateSplit`, e.g. L1's `InlineSpqrStateSplit.atomicSpqrStateSplitTbl` or
`InlineTbl.empty` once `compMFTbl` includes `.spqrStateSplit`). -/
@[expose] def sessSpqrExtCode [BitCodec Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) :
    ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl))

omit [SampleableType Pt] in
/-- `ExtOKOn (fun _ => False)` for `sessSpqrExtCode` (discharges `NatCodecHolesRB.extOK`). -/
theorem sessSpqrExtCode_extOKOn_false [BitCodec Pt] {w B : ℕ} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w M enc B
      (sessSpqrExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w extraTbl) :=
  sessInlineExtCode_extOKOn_false ((compMFTbl ℓ Pt w).orElse extraTbl) hB

omit [DecidableEq Pt] [Zero Pt] in
private theorem compOps_dropSamplePtC_local {O' : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} (P : O'.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hc | exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_local P c h.1 hc.1, compOps_dropSamplePtC_local P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_local P c h.1 hc.2.1,
        compOps_dropSamplePtC_local P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC_local P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_local P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_local P f h hc.2.2⟩

/-- `reSampR` + `liftSessBaseRed` maps `RedOps sessOkOpB` to `sessLiftOpPred pureOkOpB`. -/
theorem reSamp_liftSessBaseRed_redOps_spqrSplit {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessOkOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => pureOkOpB o = true))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => pureOkOpB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := fun o ho => by
    rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, sessOkOpB o = true →
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := fun o hQ => by
    rcases o with (((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    compOps_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨compOps_dropSamplePtC_local P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_local P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_local P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1,
    (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

omit [SampleableType Pt] in
/-- Expression compilation correctness for `sessSpqrExtCode` on all `pureOkOpB` ops (`compMFOpB` +
`.spqrStateSplit`) from `extraTbl.OK` and `extraTbl.Covers .spqrStateSplit`. -/
theorem compileExpr_sessSpqrExtCode_ok [BitCodec Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : ℕ} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : extraTbl.Covers .spqrStateSplit)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOK w M (aEnc ℓ Pt) B
      (compileExpr w (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprLen (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprReq (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprExtra (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e) e := by
  have hCovers : ∀ o : AtomicPureOp, pureOkOpB o = true →
      ((compMFTbl ℓ Pt w).orElse extraTbl).Covers o := fun o hp => by
    by_cases hs : o = .spqrStateSplit
    · subst hs; exact InlineTbl.orElse_covers (Or.inr hCov)
    · have hMF : compMFOpB o = true := by cases o <;> first | exact absurd rfl hs | exact hp
      exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o hMF))
  have hInline := inlineE_extOKOn ((compMFTbl ℓ Pt w).orElse extraTbl) hB
    (InlineTbl.orElse_OK (compMFTbl_OK ℓ Pt w B hw64) hOK) (M := M)
  have hExt : ExtOKOn (fun o => pureOkOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)) :=
    { findB_ok := hInline.findB_ok, anyB_ok := hInline.anyB_ok,
      mapB_ok := hInline.mapB_ok, foldrB_ok := hInline.foldrB_ok,
      op_ok := fun o a ga la ra Xa hp ha => hInline.op_ok o a ga la ra Xa (hCovers o hp) ha }
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sessLiftExtCode_genOK _
    (fun e₀ he₀ => compileExpr_okOn _ hExt hB hw e₀ he₀) e he

/-- Master `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `sessSpqrExtCode`. -/
theorem sessRedGenOK1_spqrExtCode [BitCodec Pt] {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35)
    (hCov : extraTbl.Covers .spqrStateSplit)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hqc :
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w (by omega) hI
      @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) A 35 (fun _ => True)
        ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC f (sessBaseExtCodeC w hw0 qc))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  intro hw0 f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hAllU : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {Γ' : List (Ty S')} {t' : Ty S'} (cm : Comp O' I' Γ' t'),
      QueriesIn (fun _ : I'.Tag => True) cm := fun cm => by
    induction cm with
    | ret _ | sample _ _ | query _ _ => trivial
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | foldM _ _ _ _ ih | consumeFirstM _ _ _ _ ih => exact ih
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact gen_of_asmOn_exprOn
    (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
    (atomicSampCodeR (I := J_re) w hw0 rfl)
    ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩
    concreteCompMapCfmCode
    (fun _ => True)
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by omega) (by omega) extraTbl hOK hCov e he)
    (atomicSampCodeR_ok35' (I := J_re) A hw64 rfl)
    hqc
    (concreteCompMapCfmCode_ok (by omega))
    (reSamp_liftSessBaseRed_redOps_spqrSplit f hOps)
    ⟨hAllU _, hAllU _, hAllU _⟩
    (by omega)

/-- **`RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `simFig8` on
`v1SessionRedsHaltedClamped`** (all 32 `SessOp` tags including `.spqr .spqrChainAddEpoch`),
parameterized over `extraTbl : InlineTbl (atomicPureOps ℓ Pt)` covering `.spqrStateSplit`. -/
theorem v1SessionRedsHaltedClamped_simFig8_redGenOK1_of_extraTbl {w cap capNat : ℕ}
    [BitCodec Pt] [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35)
    (hCov : extraTbl.Covers .spqrStateSplit)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simFig8
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8ChalAnsA w cap capNat)
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC f (sessBaseExtCodeC w hw0 (f8SessQueryCodeAll w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) R)) := by
  intro hw0 f J_re BR R
  exact sessRedGenOK1_spqrExtCode hw64 hw192 extraTbl hOK hCov (fig8SmWireBij ℓ Pt)
    (f8SessQueryCodeAll w hw0 cap capNat) R
    (v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit C K idA idB Dh encPt encT decT lam qep q)
    (f8SessQueryCodeAll_ok hw0 hcap hcapNat hLawfulPt hPt RAMMacros.none)

/-- **`RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `simDeliverForge` on
`v1SessionRedsHaltedClamped`** (all 32 `SessOp` tags including `.spqr .spqrChainAddEpoch`),
parameterized over `extraTbl : InlineTbl (atomicPureOps ℓ Pt)` covering `.spqrStateSplit`. -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_redGenOK1_of_extraTbl {w cap capNat : ℕ}
    [BitCodec Pt] [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35)
    (hCov : extraTbl.Covers .spqrStateSplit)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat)
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCodeAll w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) R)) := by
  intro hw0 f J_re BR R
  exact sessRedGenOK1_spqrExtCode hw64 hw192 extraTbl hOK hCov (fig8SmDFWireBij ℓ Pt)
    (dfSessQueryCodeAll w hw0 cap capNat) R
    (v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit C K idA idB Dh encPt encT decT
      lam qep q)
    (dfSessQueryCodeAll_ok hw0 hcap hcapNat hLawfulPt hPt RAMMacros.none)

end SimStepOps

end Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
