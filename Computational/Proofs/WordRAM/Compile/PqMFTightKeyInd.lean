/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFDescTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs

/-!
# Tight Per-Phase Layout & `descBits` Bounds for Canonicalized `KeyInd` Reductions (`PqMFTightKeyInd`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd

open OracleSpec
open CodeSize (compLitW compNodes exprLitW exprNodes wideSum)
open CodeSizeCompile (GenW)
open CodeSizeDepth (compOpW exprOpW)
open CodeSizeReq (compReq_le_nodes)
open CompCompile (compLen compReq compileComp)
open CompGen (codePrim)
open CompileRed (PhaseCode RedCode compilePhase)
open CompileRed2 (RedCode2)
open CompileSim (compileRedB)
open CompileSim2 (compileRed2B)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename mapComp mapExpr mapOpExpr
  tlPrimKeyInd tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyKindBaseInit
  gdh1KeyKindInitC gdhKindRoArm initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm
  shcr1KeyKindBaseInit shcr1KeyKindInitC sig1KeyKindBaseInit sig1KeyKindInitC sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  gdh1KeyKindFinishCH gdh1KeyKindHandleCH gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH
  gdhKindInitiateSessLegH shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
  shcrKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH
  sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6 shcrLiftLegArmK shcrRoArmK shcrRoListAtomicE
  wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrAccArmPostKH
  shcrInitArmPostKH shcrInitArmPreKH shcrKindHandlePostCH shcrKindHandlePreCH shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  gdhLift1Key liftGdhAtomic roParsedPostPosShadowAtomicC roParsedShadowAtomicC
  roRawFallbackShadowAtomicC runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlInsertAtPathC
  avlSearchB192C avlTy)
open ExprCompile (Gen)
open Form1.KindFuel (withKindFuels withKindFuels2)
open Form1.Pqxdh.CanonComp (CanonWidths PBT canonAuthPTagQuery canonAuthPrimC canonAuthPrimR2
  canonAuthSigDdhC castPB k_add_pnatSub pnatSub querySerReSamp tightWidths widenPBE widenSigDom)
open Form1.Pqxdh.Desc (compQueries compSamps exprLen_pqEMF_le isPqMFTbl0Op
  natFieldBits_le_386_of_lt_w192 natFieldBits_le_of_lt_two_pow natFieldBits_two_pow_20_le
  pqTightExprLen redQueries1 redQueries2 redSamps1 redSamps2)
open Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatAuthSigDdh pqECNatReSamp
  pqECNatReSamp_extRC)
open Form1.Pqxdh.KeyIndKernelSim (canonKiGdhR canonKiSigR)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Form1.Pqxdh.PqCanonClampIn (clampExprSize clampExprTightLen clampIn2 clampPhase1 clampPhase3
  clampTypeOpW1954 compNodes_clampPhase1_le compNodes_clampPhase3_le compOpW_clampPhase1_le
  compOpW_clampPhase3_le compQueries_clampPhase1 compQueries_clampPhase3 compSamps_clampPhase1
  compSamps_clampPhase3 pqTightExprLen_clampFixedE_le renClamp1 renClamp3)
open Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2 pqSigDdhToAuthC)
open Native.PqAnsBridge (PqIfaceAnsBridge)
open Native.PqPhaseCodec (layW_bool layW_fin2Pair layW_keyIndQ layW_pbPair natRC2)
open Native.PqPhaseLaySer (boolLay fin2PairLay keyIndQLay keyIndRSer pbPairLay pbSer unitSer)
open Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer pqAuthSigDdhQuerySer)
open PqMFDescTight (pqEMF_extWOp_1954)
open PqMFTable (pqEMF pqEMF_extR)
open PqSampR (atomicSampCodeR_L64 pqSampR)
open ReSamp (SampFn reSampC reSampI reSampR2)
open UnifSamp (wordCap)
open UnifSampRandAtomic (atomicSampCodeR)
open _root_.MainSecurity (BitCodec Fits natFieldBits ramProgramBits)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty Var pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface
  pqSigAndDdhIface)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (B pqGapDhIface pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bernoulliRatioGdhC chooseArm2C)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)

@[expose] def canonKiShcrHR2 (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w) :=
  reSampR2 (pqBaseSampFn w hw)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))

/-! ## 1. Tight `compLen` & `compReq` bounds on `(pqEMF w, pqECNatReSamp …)` -/

@[expose] def pqTightCompLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Nat
  | _, _, .ret e => pqTightExprLen e
  | _, _, .bind c k => pqTightCompLen c + pqTightCompLen k + 6
  | _, _, .ite b c d => pqTightExprLen b + pqTightCompLen c + pqTightCompLen d + 6
  | _, _, .caseOpt e n s => pqTightExprLen e + pqTightCompLen n + pqTightCompLen s + 21
  | _, _, .caseSum e l r => pqTightExprLen e + pqTightCompLen l + pqTightCompLen r + 39
  | _, _, .sample _ e => pqTightExprLen e + 47
  | _, _, .query _ e => pqTightExprLen e + 725
  | _, _, .iter _ e b => pqTightExprLen e + pqTightCompLen b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => pqTightExprLen e + pqTightCompLen b + 52
  | _, _, .consumeFirstM _ l p mk => pqTightExprLen l + pqTightCompLen p + pqTightExprLen mk + 104
  | _, _, .foldM _ l z f => pqTightExprLen l + pqTightExprLen z + pqTightCompLen f + 47

section NatCompBounds

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

private theorem pqTightCompLen_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    pqTightCompLen cm = AutoCompileMiscPqTight.tightCompLenOf pqTightExprLen 47 725 cm := by
  induction cm <;> simp [pqTightCompLen, AutoCompileMiscPqTight.tightCompLenOf, *]

theorem compLen_pqECNatReSamp_le {w cap : Nat} (hw : 64 ≤ w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen (pqEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm ≤
        pqTightCompLen cm + 420 * compQueries cm := by
  intro Γ t cm; rw [pqTightCompLen_eq]
  have hSmp := atomicSampCodeR_L64 (I := reSampI I f) (C := 47) hw le_rfl hI
  have hQry := (querySerReSamp Sr f).queryL (by omega) cap
  exact AutoCompileMiscPqTight.compLen_asmExtCodeC_gen (pqEMF w)
    (atomicSampCodeR w (by omega) hI) ((querySerReSamp Sr f).nativeQueryCode (by omega) cap)
    pqTightExprLen 47 725 420 (fun e => exprLen_pqEMF_le hw e) (fun s => hSmp.1 s)
    (fun g => by have := hQry.len_le g; omega) cm

theorem compReq_pqECNatReSamp_le_nodes {w cap : Nat} (hw : 64 ≤ w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t) :
    compReq (pqEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm ≤ 7 * compNodes cm :=
  compReq_le_nodes (pqEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (by decide)
    (pqEMF_extR w hw) (pqECNatReSamp_extRC w (by omega) f hI Sr cap) cm

end NatCompBounds

/-! ## 2. Additive `reSampC` / `pq*ToAuthC` / `canonAuth*C` static count transfer -/

section CanonTransfer

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {Γ : List (Ty S)} {t : Ty S}

theorem compNodes_reSampC (f : SampFn I) (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by induction c <;> simp [reSampC, compNodes, *] <;> rfl

theorem pqTightCompLen_reSampC {I : Iface pqAtomicSig T} {Γ t} (f : SampFn I)
    (c : Comp pqAtomicOps I Γ t) : pqTightCompLen (reSampC f c) = pqTightCompLen c := by
  induction c <;> simp [reSampC, pqTightCompLen, *] <;> rfl

theorem compSamps_reSampC (f : SampFn I) (c : Comp O I Γ t) :
    compSamps (reSampC f c) = compSamps c := by induction c <;> simp [reSampC, compSamps, *]

theorem compQueries_reSampC (f : SampFn I) (c : Comp O I Γ t) :
    compQueries (reSampC f c) = compQueries c := by induction c <;> simp [reSampC, compQueries, *]

theorem compLitW_reSampC (f : SampFn I) (c : Comp O I Γ t) :
    compLitW (reSampC f c) = compLitW c := by induction c <;> simp [reSampC, compLitW, *] <;> rfl

theorem compOpW_reSampC (opW : O.Op → Nat) (f : SampFn I) (c : Comp O I Γ t) :
    compOpW opW (reSampC f c) = compOpW opW c := by induction c <;> simp [reSampC, compOpW, *] <;> rfl

private theorem castPB_stats {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) :
    exprNodes (castPB h e) = exprNodes e ∧ pqTightExprLen (castPB h e) = pqTightExprLen e ∧
    exprLitW (castPB h e) = exprLitW e ∧
    exprOpW (fun _ => 1954) (castPB h e) = exprOpW (fun _ => 1954) e := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem widenPBE_bounds (k M : ℕ+) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) :
    exprNodes (widenPBE k M e) ≤ exprNodes e + 1 ∧
    pqTightExprLen (widenPBE k M e) ≤ pqTightExprLen e + 98 ∧
    exprLitW (widenPBE k M e) = exprLitW e ∧
    exprOpW (fun _ => 1954) (widenPBE k M e) ≤ exprOpW (fun _ => 1954) e + 1954 := by
  unfold widenPBE; split_ifs with h hlt
  · obtain ⟨h1, h2, h3, h4⟩ := castPB_stats h e; exact ⟨by omega, by omega, h3, by omega⟩
  · obtain ⟨h1, h2, h3, h4⟩ := castPB_stats (k_add_pnatSub hlt)
      (.op (O := pqAtomicOps) (.pbytesWiden k (pnatSub M k hlt)) e)
    rw [h1, h2, h3, h4]; dsimp only [exprNodes, pqTightExprLen, exprLitW, exprOpW]
    split <;> exact ⟨by omega, by omega, rfl, by omega⟩
  · dsimp only [exprNodes, pqTightExprLen, exprLitW, exprOpW]
    split <;> exact ⟨by omega, by omega, rfl, by omega⟩

theorem widenSigDom_bounds (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprNodes (widenSigDom m M e) ≤ exprNodes e + 12 ∧
    pqTightExprLen (widenSigDom m M e) ≤ pqTightExprLen e + 203 ∧
    exprLitW (widenSigDom m M e) = exprLitW e ∧
    exprOpW (fun _ => 1954) (widenSigDom m M e) ≤ exprOpW (fun _ => 1954) e + 1954 := by
  by_cases h : m = M
  · subst h; rw [show widenSigDom m m e = e by simp [widenSigDom]]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, Nat.le_add_right _ _⟩
  · simp only [widenSigDom, h, ↓reduceDIte]
    obtain ⟨h1, h2, h3, h4⟩ := widenPBE_bounds m M
      (.fst (.snd (.var .zero : Expr pqAtomicOps (.prod (PBT 32) (.prod (PBT m) (PBT 64)) :: Γ) _)))
    dsimp only [exprNodes, pqTightExprLen, exprLitW, exprOpW] at h1 h2 h3 h4 ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem canonAuthPTagQuery_inl_bounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : pqAuthPrimIface.Tag), Expr pqAtomicOps Γ (pqAuthPrimIface.dom t) →
      Comp pqAtomicOps I Γ (pqAuthPrimIface.cod t))
    (hinj : ∀ (t : pqAuthPrimIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom t)),
      compNodes (inj t e) = exprNodes e + 1 ∧ pqTightCompLen (inj t e) = pqTightExprLen e + 725 ∧
      compSamps (inj t e) = 0 ∧ compQueries (inj t e) = 1 ∧ compLitW (inj t e) = exprLitW e ∧
      compOpW (fun _ => 1954) (inj t e) = exprOpW (fun _ => 1954) e)
    (t0 : ReductionDsl.PTag) (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom (.inl t0))) :
    compNodes (canonAuthPTagQuery W inj (.inl t0) e) ≤ exprNodes e + 13 ∧
    pqTightCompLen (canonAuthPTagQuery W inj (.inl t0) e) ≤ pqTightExprLen e + 928 ∧
    compSamps (canonAuthPTagQuery W inj (.inl t0) e) = 0 ∧
    compQueries (canonAuthPTagQuery W inj (.inl t0) e) = 1 ∧
    compLitW (canonAuthPTagQuery W inj (.inl t0) e) = exprLitW e ∧
    compOpW (fun _ => 1954) (canonAuthPTagQuery W inj (.inl t0) e) ≤ exprOpW (fun _ => 1954) e + 1954 := by
  cases t0 with
  | sigSign m | sigVerify m =>
    obtain ⟨h1, h2, h3, h4⟩ := widenSigDom_bounds m W.sig e
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hinj _ _
    dsimp only [canonAuthPTagQuery]
    exact ⟨by rw [j1]; omega, by rw [j2]; omega, j3, j4, by rw [j5, h3], by rw [j6]; exact h4⟩
  | hkdfDerive96 m =>
    obtain ⟨h1, h2, h3, h4⟩ := widenPBE_bounds m W.hkdf e
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hinj _ _
    dsimp only [canonAuthPTagQuery]
    exact ⟨by rw [j1]; omega, by rw [j2]; omega, j3, j4, by rw [j5, h3], by rw [j6]; exact h4⟩
  | _ =>
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hinj _ _
    dsimp only [canonAuthPTagQuery]
    exact ⟨by rw [j1]; omega, by rw [j2]; omega, j3, j4, j5, by rw [j6]; exact Nat.le_add_right _ _⟩

private theorem mapQueryComp_ki_bounds {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface pqAtomicSig T₁} {I₂ : Iface pqAtomicSig T₂} {fOp : pqAtomicOps.Op → Nat}
    (tr : ∀ {Γ t}, Comp pqAtomicOps I₁ Γ t → Comp pqAtomicOps I₂ Γ t)
    (hRet : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), tr (.ret e) = .ret e)
    (hSmp : ∀ {Γ} (s : I₁.smp.Samp) (e : Expr pqAtomicOps Γ (I₁.smp.sDom s)),
      compNodes (tr (.sample s e)) = 1 + exprNodes e ∧
      pqTightCompLen (tr (.sample s e)) = pqTightExprLen e + 47 ∧
      compSamps (tr (.sample s e)) = 1 ∧ compQueries (tr (.sample s e)) = 0 ∧
      compLitW (tr (.sample s e)) = exprLitW e ∧ compOpW fOp (tr (.sample s e)) = exprOpW fOp e)
    (hBind : ∀ {Γ a t} (c : Comp pqAtomicOps I₁ Γ a) (k : Comp pqAtomicOps I₁ (a :: Γ) t),
      tr (.bind c k) = .bind (tr c) (tr k))
    (hIte : ∀ {Γ t} (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps I₁ Γ t),
      tr (.ite b c d) = .ite b (tr c) (tr d))
    (hOpt : ∀ {Γ a t} (e : Expr pqAtomicOps Γ (.opt a)) (n : Comp pqAtomicOps I₁ Γ t)
      (s : Comp pqAtomicOps I₁ (a :: Γ) t), tr (.caseOpt e n s) = .caseOpt e (tr n) (tr s))
    (hSum : ∀ {Γ a b t} (e : Expr pqAtomicOps Γ (.sum a b)) (l : Comp pqAtomicOps I₁ (a :: Γ) t)
      (r : Comp pqAtomicOps I₁ (b :: Γ) t), tr (.caseSum e l r) = .caseSum e (tr l) (tr r))
    (hIter : ∀ {Γ t} K (e : Expr pqAtomicOps Γ t) (b : Comp pqAtomicOps I₁ (t :: Γ) t),
      tr (.iter K e b) = .iter K e (tr b))
    (hFind : ∀ {Γ t} K (e : Expr pqAtomicOps Γ (.list t)) (b : Comp pqAtomicOps I₁ (t :: Γ) .bool),
      tr (.findM K e b) = .findM K e (tr b))
    (hAny : ∀ {Γ t} K (e : Expr pqAtomicOps Γ (.list t)) (b : Comp pqAtomicOps I₁ (t :: Γ) .bool),
      tr (.anyM K e b) = .anyM K e (tr b))
    (hMap : ∀ {Γ a b} K (e : Expr pqAtomicOps Γ (.list a)) (f : Comp pqAtomicOps I₁ (a :: Γ) b),
      tr (.mapM K e f) = .mapM K e (tr f))
    (hCfm : ∀ {Γ a} K (l : Expr pqAtomicOps Γ (.list a)) (p : Comp pqAtomicOps I₁ (a :: Γ) .bool)
      (mk : Expr pqAtomicOps (a :: Γ) a), tr (.consumeFirstM K l p mk) = .consumeFirstM K l (tr p) mk)
    (hFold : ∀ {Γ a b} K (l : Expr pqAtomicOps Γ (.list a)) (z : Expr pqAtomicOps Γ b)
      (f : Comp pqAtomicOps I₁ (a :: b :: Γ) b), tr (.foldM K l z f) = .foldM K l z (tr f))
    (hQry : ∀ {Γ} (g : I₁.Tag) (e : Expr pqAtomicOps Γ (I₁.dom g)),
      compNodes (tr (.query g e)) ≤ exprNodes e + 13 ∧
      pqTightCompLen (tr (.query g e)) ≤ pqTightExprLen e + 928 ∧
      compSamps (tr (.query g e)) = 0 ∧ compQueries (tr (.query g e)) = 1 ∧
      compLitW (tr (.query g e)) = exprLitW e ∧ compOpW fOp (tr (.query g e)) ≤ exprOpW fOp e + 1954)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNodes (tr c) ≤ compNodes c + 12 * compQueries c ∧
    pqTightCompLen (tr c) ≤ pqTightCompLen c + 203 * compQueries c ∧
    compSamps (tr c) = compSamps c ∧ compQueries (tr c) = compQueries c ∧
    compLitW (tr c) = compLitW c ∧ compOpW fOp (tr c) ≤ compOpW fOp c + 1954 * compQueries c := by
  induction c with
  | ret e => simp [hRet, compNodes, pqTightCompLen, compSamps, compQueries, compLitW, compOpW]
  | sample s e =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hSmp s e
    simp only [compNodes, pqTightCompLen, compSamps, compQueries, compLitW, compOpW, Nat.mul_zero, Nat.add_zero]
    exact ⟨h1.le, h2.le, h3, h4, h5, h6.le⟩
  | query g e =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hQry g e
    dsimp only [compNodes, pqTightCompLen, compSamps, compQueries, compLitW, compOpW]
    exact ⟨by omega, by omega, h3, h4, h5, by rw [Nat.mul_one]; exact h6⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [hBind, hIte, hOpt, hSum, compNodes, pqTightCompLen, compSamps, compQueries, compLitW, compOpW]
    obtain ⟨_, _, _, _, _, _⟩ := ih1; obtain ⟨_, _, _, _, _, _⟩ := ih2
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [hIter, hFind, hAny, hMap, hCfm, hFold, compNodes, pqTightCompLen, compSamps, compQueries, compLitW, compOpW]
    obtain ⟨_, _, s1, q1, _, _⟩ := ih
    exact ⟨by omega, by omega, s1, q1, by omega, by omega⟩

theorem canonKiPrim_bounds (W : CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      compNodes (canonAuthPrimC W (pqPrimToAuthC c)) ≤ compNodes c + 12 * compQueries c ∧
      pqTightCompLen (canonAuthPrimC W (pqPrimToAuthC c)) ≤ pqTightCompLen c + 203 * compQueries c ∧
      compSamps (canonAuthPrimC W (pqPrimToAuthC c)) = compSamps c ∧
      compQueries (canonAuthPrimC W (pqPrimToAuthC c)) = compQueries c ∧
      compLitW (canonAuthPrimC W (pqPrimToAuthC c)) = compLitW c ∧
      compOpW (fun _ => 1954) (canonAuthPrimC W (pqPrimToAuthC c)) ≤
        compOpW (fun _ => 1954) c + 1954 * compQueries c := fun c =>
  mapQueryComp_ki_bounds (fun c' => canonAuthPrimC W (pqPrimToAuthC c'))
    (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun g e => canonAuthPTagQuery_inl_bounds W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      (fun _ _ => ⟨by simp [compNodes]; omega, rfl, rfl, rfl, rfl, rfl⟩) g e) c

theorem canonKiSigDdh_bounds (W : CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      compNodes (canonAuthSigDdhC W (pqSigDdhToAuthC c)) ≤ compNodes c + 12 * compQueries c ∧
      pqTightCompLen (canonAuthSigDdhC W (pqSigDdhToAuthC c)) ≤ pqTightCompLen c + 203 * compQueries c ∧
      compSamps (canonAuthSigDdhC W (pqSigDdhToAuthC c)) = compSamps c ∧
      compQueries (canonAuthSigDdhC W (pqSigDdhToAuthC c)) = compQueries c ∧
      compLitW (canonAuthSigDdhC W (pqSigDdhToAuthC c)) = compLitW c ∧
      compOpW (fun _ => 1954) (canonAuthSigDdhC W (pqSigDdhToAuthC c)) ≤
        compOpW (fun _ => 1954) c + 1954 * compQueries c := fun c =>
  mapQueryComp_ki_bounds (fun c' => canonAuthSigDdhC W (pqSigDdhToAuthC c'))
    (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun g e => by
      rcases g with t0 | (m | ⟨⟩)
      · exact canonAuthPTagQuery_inl_bounds W (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (.inl t') e')
          (fun _ _ => ⟨by simp [compNodes]; omega, rfl, rfl, rfl, rfl, rfl⟩) t0 e
      · obtain ⟨w1, w2, w3, w4⟩ := widenPBE_bounds m W.sig e
        exact ⟨(Nat.add_le_add_left w1 1).trans (by omega), (Nat.add_le_add_right w2 725).trans (by omega),
          rfl, rfl, w3, w4⟩
      · exact ⟨by show 1 + exprNodes e ≤ _; omega, by show pqTightExprLen e + 725 ≤ _; omega,
          rfl, rfl, rfl, Nat.le_add_right _ _⟩) c

end CanonTransfer

/-! ## 3. Single-pass 5-tuple Boolean checker `compKSB` & `dispatchKeyIndQ` splitter -/

structure KStats where
  nodes : Nat
  len   : Nat
  samps : Nat
  qrys  : Nat
  opW   : Nat

@[expose] def KStats.leB (a b : KStats) : Bool :=
  Nat.ble a.nodes b.nodes && Nat.ble a.len b.len &&
    Nat.ble a.samps b.samps && Nat.ble a.qrys b.qrys && Nat.ble a.opW b.opW

@[expose] def KStats.Le (a b : KStats) : Prop :=
  a.nodes ≤ b.nodes ∧ a.len ≤ b.len ∧ a.samps ≤ b.samps ∧ a.qrys ≤ b.qrys ∧ a.opW ≤ b.opW

@[expose] def exprKS : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → KStats
  | _, _, .var _ => ⟨1, 6, 0, 0, 0⟩
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => ⟨1, 4, 0, 0, 0⟩
  | _, _, .nil => ⟨1, 11, 0, 0, 0⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a =>
      let sa := exprKS a; ⟨1 + sa.nodes, sa.len + 8, 0, 0, sa.opW⟩
  | _, _, .fst a | _, _, .snd a => let sa := exprKS a; ⟨1 + sa.nodes, sa.len + 9, 0, 0, sa.opW⟩
  | _, _, .inl a | _, _, .inr a | _, _, .some a =>
      let sa := exprKS a; ⟨1 + sa.nodes, sa.len + 16, 0, 0, sa.opW⟩
  | _, _, .len l => let sl := exprKS l; ⟨1 + sl.nodes, sl.len + 5, 0, 0, sl.opW⟩
  | _, _, .tconst a => let sa := exprKS a; ⟨1 + sa.nodes, sa.len + 13, 0, 0, sa.opW⟩
  | _, _, .op o a =>
      let sa := exprKS a
      ⟨1 + sa.nodes, sa.len + (if isPqMFTbl0Op o then 48 else 98), 0, 0, 1954 + sa.opW⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      let sa := exprKS a; let sb := exprKS b
      ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 10, 0, 0, sa.opW + sb.opW⟩
  | _, _, .lt a b =>
      let sa := exprKS a; let sb := exprKS b
      ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 11, 0, 0, sa.opW + sb.opW⟩
  | _, _, .eqN a b =>
      let sa := exprKS a; let sb := exprKS b
      ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 15, 0, 0, sa.opW + sb.opW⟩
  | _, _, .pair a b =>
      let sa := exprKS a; let sb := exprKS b
      ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 18, 0, 0, sa.opW + sb.opW⟩
  | _, _, .letE x b =>
      let sx := exprKS x; let sb := exprKS b
      ⟨1 + sx.nodes + sb.nodes, sx.len + sb.len + 6, 0, 0, sx.opW + sb.opW⟩
  | _, _, .cons x l =>
      let sx := exprKS x; let sl := exprKS l
      ⟨1 + sx.nodes + sl.nodes, sx.len + sl.len + 28, 0, 0, sx.opW + sl.opW⟩
  | _, _, .take n l =>
      let sn := exprKS n; let sl := exprKS l
      ⟨1 + sn.nodes + sl.nodes, sn.len + sl.len + 19, 0, 0, sn.opW + sl.opW⟩
  | _, _, .appendL _ a b =>
      let sa := exprKS a; let sb := exprKS b
      ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 37, 0, 0, sa.opW + sb.opW⟩
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q =>
      let sl := exprKS l; let sq := exprKS q
      ⟨1 + sl.nodes + sq.nodes, sl.len + sq.len + 98, 0, 0, sl.opW + sq.opW⟩
  | _, _, .tget m i =>
      let sm := exprKS m; let si := exprKS i
      ⟨1 + sm.nodes + si.nodes, sm.len + si.len + 26, 0, 0, sm.opW + si.opW⟩
  | _, _, .ite c a b =>
      let sc := exprKS c; let sa := exprKS a; let sb := exprKS b
      ⟨1 + sc.nodes + sa.nodes + sb.nodes, sc.len + sa.len + sb.len + 6, 0, 0, sc.opW + sa.opW + sb.opW⟩
  | _, _, .caseOpt e n s =>
      let se := exprKS e; let sn := exprKS n; let ss := exprKS s
      ⟨1 + se.nodes + sn.nodes + ss.nodes, se.len + sn.len + ss.len + 21, 0, 0, se.opW + sn.opW + ss.opW⟩
  | _, _, .caseSum e l r =>
      let se := exprKS e; let sl := exprKS l; let sr := exprKS r
      ⟨1 + se.nodes + sl.nodes + sr.nodes, se.len + sl.len + sr.len + 39, 0, 0, se.opW + sl.opW + sr.opW⟩
  | _, _, .foldrB _ l z f =>
      let sl := exprKS l; let sz := exprKS z; let sf := exprKS f
      ⟨1 + sl.nodes + sz.nodes + sf.nodes, sl.len + sz.len + sf.len + 98, 0, 0, sl.opW + sz.opW + sf.opW⟩
  | _, _, .tset m i a =>
      let sm := exprKS m; let si := exprKS i; let sa := exprKS a
      ⟨1 + sm.nodes + si.nodes + sa.nodes, sm.len + si.len + sa.len + 52, 0, 0, sm.opW + si.opW + sa.opW⟩

@[expose] def compKS {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → KStats
  | _, _, .ret e => let se := exprKS e; ⟨1 + se.nodes, se.len, 0, 0, se.opW⟩
  | _, _, .bind c k =>
      let sc := compKS c; let sk := compKS k
      ⟨1 + sc.nodes + sk.nodes, sc.len + sk.len + 6, sc.samps + sk.samps, sc.qrys + sk.qrys, sc.opW + sk.opW⟩
  | _, _, .ite b c d =>
      let sb := exprKS b; let sc := compKS c; let sd := compKS d
      ⟨1 + sb.nodes + sc.nodes + sd.nodes, sb.len + sc.len + sd.len + 6, sc.samps + sd.samps,
        sc.qrys + sd.qrys, sb.opW + sc.opW + sd.opW⟩
  | _, _, .caseOpt e n s =>
      let se := exprKS e; let sn := compKS n; let ss := compKS s
      ⟨1 + se.nodes + sn.nodes + ss.nodes, se.len + sn.len + ss.len + 21, sn.samps + ss.samps,
        sn.qrys + ss.qrys, se.opW + sn.opW + ss.opW⟩
  | _, _, .caseSum e l r =>
      let se := exprKS e; let sl := compKS l; let sr := compKS r
      ⟨1 + se.nodes + sl.nodes + sr.nodes, se.len + sl.len + sr.len + 39, sl.samps + sr.samps,
        sl.qrys + sr.qrys, se.opW + sl.opW + sr.opW⟩
  | _, _, .sample _ e => let se := exprKS e; ⟨1 + se.nodes, se.len + 47, 1, 0, se.opW⟩
  | _, _, .query _ e => let se := exprKS e; ⟨1 + se.nodes, se.len + 725, 0, 1, se.opW⟩
  | _, _, .iter _ e b =>
      let se := exprKS e; let sb := compKS b
      ⟨1 + se.nodes + sb.nodes, se.len + sb.len + 28, sb.samps, sb.qrys, se.opW + sb.opW⟩
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      let se := exprKS e; let sb := compKS b
      ⟨1 + se.nodes + sb.nodes, se.len + sb.len + 52, sb.samps, sb.qrys, se.opW + sb.opW⟩
  | _, _, .consumeFirstM _ l p mk =>
      let sl := exprKS l; let sp := compKS p; let sm := exprKS mk
      ⟨1 + sl.nodes + sp.nodes + sm.nodes, sl.len + sp.len + sm.len + 104, sp.samps, sp.qrys,
        sl.opW + sp.opW + sm.opW⟩
  | _, _, .foldM _ l z f =>
      let sl := exprKS l; let sz := exprKS z; let sf := compKS f
      ⟨1 + sl.nodes + sz.nodes + sf.nodes, sl.len + sz.len + sf.len + 47, sf.samps, sf.qrys,
        sl.opW + sz.opW + sf.opW⟩

@[expose] def exprKSB (B : KStats) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Bool := (exprKS e).leB B

@[expose] def compKSB (B : KStats) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Bool :=
  (compKS c).leB B

theorem exprKS_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    exprKS e = ⟨exprNodes e, pqTightExprLen e, 0, 0, exprOpW (fun _ => 1954) e⟩ := by
  induction e <;> simp only [exprKS, exprNodes, pqTightExprLen, exprOpW, *]

theorem compKS_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compKS c = ⟨compNodes c, pqTightCompLen c, compSamps c, compQueries c, compOpW (fun _ => 1954) c⟩ := by
  induction c <;> simp only [compKS, compNodes, pqTightCompLen, compSamps, compQueries, compOpW,
    exprKS_eq, *]

theorem compKS_bounds_of_ksb {B : KStats} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (h : compKSB B c = true) :
    compNodes c ≤ B.nodes ∧ pqTightCompLen c ≤ B.len ∧ compSamps c ≤ B.samps ∧
      compQueries c ≤ B.qrys ∧ compOpW (fun _ => 1954) c ≤ B.opW := by
  simp only [compKSB, compKS_eq, KStats.leB, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem compKSB_mono {B B' : KStats} (h : B.Le B') {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} (hc : compKSB B c = true) : compKSB B' c = true := by
  obtain ⟨_, _, _, _, _⟩ := h
  simp only [compKSB, KStats.leB, Bool.and_eq_true, Nat.ble_eq] at hc ⊢
  exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem exprKS_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a), exprKS (exprRename ξ e) = exprKS e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprKS, *]

theorem compKS_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a), compKS (compRename ξ c) = compKS c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compKS, exprKS_rename, *]

@[expose] def KStats.clamp (t : Ty pqAtomicSig) (B : KStats) : KStats :=
  ⟨B.nodes + clampExprSize 1 t + 2, B.len + clampExprTightLen 6 t + 6, B.samps, B.qrys, B.opW + clampTypeOpW1954 t⟩

private theorem compKSB_clamp_aux {B : KStats} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {t cl : Ty pqAtomicSig}
    {c c' : Comp pqAtomicOps I Γ t} (hc : compKSB B c = true)
    (cN : compNodes c' ≤ compNodes c + clampExprSize 1 cl + 2)
    (cL : pqTightCompLen c' ≤ pqTightCompLen c + clampExprTightLen 6 cl + 6)
    (cS : compSamps c' = compSamps c) (cQ : compQueries c' = compQueries c)
    (cO : compOpW (fun _ => 1954) c' ≤ compOpW (fun _ => 1954) c + clampTypeOpW1954 cl) :
    compKSB (KStats.clamp cl B) c' = true := by
  obtain ⟨_, _, _, _, hO⟩ := compKS_bounds_of_ksb hc
  simp only [compKSB, compKS_eq, KStats.clamp, KStats.leB, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, le_trans cO (Nat.add_le_add_right hO _)⟩

theorem compKSB_clampPhase1 {B : KStats} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} {c : Comp pqAtomicOps I [rIn] out} (hc : compKSB B c = true) :
    compKSB (KStats.clamp rIn B) (clampPhase1 c) = true :=
  compKSB_clamp_aux hc (compNodes_clampPhase1_le c) (by
    unfold clampPhase1; split_ifs
    · have hv := pqTightExprLen_clampFixedE_le (Γ := [rIn]) rIn (.var .zero)
      have hren := congrArg KStats.len (compKS_rename c renClamp1)
      simp only [compKS_eq] at hren; dsimp only [pqTightCompLen, pqTightExprLen] at hv ⊢; omega
    · omega) (compSamps_clampPhase1 c) (compQueries_clampPhase1 c) (compOpW_clampPhase1_le c)

theorem compKSB_clampPhase3 {B : KStats} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} {c : Comp pqAtomicOps I [t₀, t₁, rIn2] out}
    (hc : compKSB B c = true) :
    compKSB (KStats.clamp rIn2 B) (clampPhase3 c) = true :=
  compKSB_clamp_aux hc (compNodes_clampPhase3_le c) (by
    unfold clampPhase3; split_ifs
    · have hv := pqTightExprLen_clampFixedE_le (Γ := [t₀, t₁, rIn2]) rIn2 (.var (.succ (.succ .zero)))
      have hren := congrArg KStats.len (compKS_rename c renClamp3)
      simp only [compKS_eq] at hren; dsimp only [pqTightCompLen, pqTightExprLen] at hv ⊢; omega
    · omega) (compSamps_clampPhase3 c) (compQueries_clampPhase3 c) (compOpW_clampPhase3_le c)

@[expose] def KStats.bind (a b : KStats) : KStats :=
  ⟨1 + a.nodes + b.nodes, a.len + b.len + 6, a.samps + b.samps, a.qrys + b.qrys, a.opW + b.opW⟩

@[expose] def KStats.iteSame (b0 b : KStats) : KStats :=
  ⟨1 + b0.nodes + 2 * b.nodes, b0.len + 2 * b.len + 6, 2 * b.samps, 2 * b.qrys, b0.opW + 2 * b.opW⟩

theorem compKSB_bind {B1 B2 : KStats} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) t}
    (hc : compKSB B1 c = true) (hk : compKSB B2 k = true) :
    compKSB (KStats.bind B1 B2) (.bind c k) = true := by
  simp only [compKSB, compKS_eq, compNodes, pqTightCompLen, compSamps, compQueries, compOpW,
    KStats.bind, KStats.leB, Bool.and_eq_true, Nat.ble_eq] at hc hk ⊢
  exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem compKSB_ite_same {B0 B : KStats} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t}
    (hb : exprKSB B0 b = true) (hc : compKSB B c = true) (hd : compKSB B d = true) :
    compKSB (KStats.iteSame B0 B) (.ite b c d) = true := by
  simp only [compKSB, exprKSB, compKS_eq, exprKS_eq, compNodes, pqTightCompLen, compSamps,
    compQueries, compOpW, KStats.iteSame, KStats.leB, Bool.and_eq_true, Nat.ble_eq] at hb hc hd ⊢
  exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩

@[expose] def KStats.dispatch14 (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : KStats) : KStats :=
  let a := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  ⟨(a.map KStats.nodes).sum + 35, (a.map KStats.len).sum + 650,
    (a.map KStats.samps).sum, (a.map KStats.qrys).sum, (a.map KStats.opW).sum⟩

theorem compKSB_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : KStats)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Comp pqAtomicOps I _ R}
    (hq : exprKSB ⟨10, 65, 0, 0, 0⟩ qE = true)
    (h1 : compKSB s1 a1 = true) (h2 : compKSB s2 a2 = true) (h3 : compKSB s3 a3 = true)
    (h4 : compKSB s4 a4 = true) (h5 : compKSB s5 a5 = true) (h6 : compKSB s6 a6 = true)
    (h7 : compKSB s7 a7 = true) (h8 : compKSB s8 a8 = true) (h9 : compKSB s9 a9 = true)
    (h10 : compKSB s10 a10 = true) (h11 : compKSB s11 a11 = true) (h12 : compKSB s12 a12 = true)
    (h13 : compKSB s13 a13 = true) (h14 : compKSB s14 a14 = true) :
    compKSB (KStats.dispatch14 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14)
      (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp only [compKSB, exprKSB, KStats.leB, Bool.and_eq_true, Nat.ble_eq] at *
  simp only [dispatchKeyIndQ, compKS, compKS_rename, exprKS, Expr.v0, KStats.dispatch14,
    List.map, List.sum_cons, List.sum_nil]
  generalize exprKS qE = xq at hq ⊢; rcases xq with ⟨_, _, _, _, _⟩
  generalize compKS a1 = x1 at h1 ⊢; rcases x1 with ⟨_, _, _, _, _⟩
  generalize compKS a2 = x2 at h2 ⊢; rcases x2 with ⟨_, _, _, _, _⟩
  generalize compKS a3 = x3 at h3 ⊢; rcases x3 with ⟨_, _, _, _, _⟩
  generalize compKS a4 = x4 at h4 ⊢; rcases x4 with ⟨_, _, _, _, _⟩
  generalize compKS a5 = x5 at h5 ⊢; rcases x5 with ⟨_, _, _, _, _⟩
  generalize compKS a6 = x6 at h6 ⊢; rcases x6 with ⟨_, _, _, _, _⟩
  generalize compKS a7 = x7 at h7 ⊢; rcases x7 with ⟨_, _, _, _, _⟩
  generalize compKS a8 = x8 at h8 ⊢; rcases x8 with ⟨_, _, _, _, _⟩
  generalize compKS a9 = x9 at h9 ⊢; rcases x9 with ⟨_, _, _, _, _⟩
  generalize compKS a10 = x10 at h10 ⊢; rcases x10 with ⟨_, _, _, _, _⟩
  generalize compKS a11 = x11 at h11 ⊢; rcases x11 with ⟨_, _, _, _, _⟩
  generalize compKS a12 = x12 at h12 ⊢; rcases x12 with ⟨_, _, _, _, _⟩
  generalize compKS a13 = x13 at h13 ⊢; rcases x13 with ⟨_, _, _, _, _⟩
  generalize compKS a14 = x14 at h14 ⊢; rcases x14 with ⟨_, _, _, _, _⟩
  dsimp only at *; exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩

/-! ## 4. Legacy `legacyCompKS` & factored `compKSB` certificates for all 4 base `KeyInd` reductions -/

private def KStats.ret (e : KStats) : KStats := ⟨1 + e.nodes, e.len, 0, 0, e.opW⟩

private def KStats.ite3 (b c d : KStats) : KStats :=
  ⟨1 + b.nodes + c.nodes + d.nodes, b.len + c.len + d.len + 6,
    c.samps + d.samps, c.qrys + d.qrys, b.opW + c.opW + d.opW⟩

private def KStats.caseOpt3 (e n s : KStats) : KStats :=
  ⟨1 + e.nodes + n.nodes + s.nodes, e.len + n.len + s.len + 21,
    n.samps + s.samps, n.qrys + s.qrys, e.opW + n.opW + s.opW⟩

private def KStats.caseSum3 (e l r : KStats) : KStats :=
  ⟨1 + e.nodes + l.nodes + r.nodes, e.len + l.len + r.len + 39,
    l.samps + r.samps, l.qrys + r.qrys, e.opW + l.opW + r.opW⟩

private def legacyOpLen : pqxdhOps.Op → Nat
  | .inl (.widen _ _) | .inl (.len _) | .inl (.eq _ _)
  | .inr .ofNat | .inr .toNat | .inr .eq => 48
  | _ => 98

private theorem exprKS_mapOpExpr (o : pqxdhOps.Op) {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy (pqxdhOps.dom o))) :
    exprKS (mapOpExpr o a) =
      let sa := exprKS a; ⟨1 + sa.nodes, sa.len + legacyOpLen o, 0, 0, 1954 + sa.opW⟩ := by
  rcases o with o | o <;> cases o <;> rfl

private noncomputable def eNodesRec {S_sig : Sig} {O : Ops S_sig}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t) : Nat :=
  @Expr.rec S_sig O (fun _ _ _ => Nat)
    (fun _ => 1) 1 (fun _ => 1) (fun _ => 1)
    (fun _ _ a b => 1 + a + b) (fun _ _ a b => 1 + a + b)
    (fun _ _ a => 1 + a) (fun _ _ a => 1 + a) (fun _ _ a => 1 + a)
    (fun _ _ a b => 1 + a + b) (fun _ _ a b => 1 + a + b)
    (fun _ a => 1 + a) (fun _ _ a b => 1 + a + b)
    (fun _ _ _ c a b => 1 + c + a + b)
    (fun _ _ a b => 1 + a + b) (fun _ a => 1 + a) (fun _ a => 1 + a)
    (fun _ a => 1 + a) (fun _ a => 1 + a) 1 (fun _ a => 1 + a)
    (fun _ _ _ e n s => 1 + e + n + s) (fun _ _ _ e l r => 1 + e + l + r)
    (fun _ _ x b => 1 + x + b) (fun _ _ a => 1 + a)
    1 (fun _ _ x l => 1 + x + l) (fun _ l => 1 + l) (fun _ _ n l => 1 + n + l)
    (fun _ _ _ a b => 1 + a + b) (fun _ _ _ l q => 1 + l + q) (fun _ _ _ l q => 1 + l + q)
    (fun _ _ _ l q => 1 + l + q) (fun _ _ _ _ l z f => 1 + l + z + f)
    (fun _ a => 1 + a) (fun _ _ m i => 1 + m + i) (fun _ _ _ m i a => 1 + m + i + a)
    Γ t e

private noncomputable def eLenRec {S_sig : Sig} {O : Ops S_sig} (opLen : O.Op → Nat)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t) : Nat :=
  @Expr.rec S_sig O (fun _ _ _ => Nat)
    (fun _ => 6) 4 (fun _ => 4) (fun _ => 4)
    (fun _ _ a b => a + b + 10) (fun _ _ a b => a + b + 10)
    (fun _ _ a => a + 8) (fun _ _ a => a + 8) (fun _ _ a => a + 8)
    (fun _ _ a b => a + b + 11) (fun _ _ a b => a + b + 15)
    (fun _ a => a + 8) (fun _ _ a b => a + b + 10)
    (fun _ _ _ c a b => c + a + b + 6)
    (fun _ _ a b => a + b + 18) (fun _ a => a + 9) (fun _ a => a + 9)
    (fun _ a => a + 16) (fun _ a => a + 16) 4 (fun _ a => a + 16)
    (fun _ _ _ e n s => e + n + s + 21) (fun _ _ _ e l r => e + l + r + 39)
    (fun _ _ x b => x + b + 6) (fun o _ a => a + opLen o)
    11 (fun _ _ x l => x + l + 28) (fun _ l => l + 5) (fun _ _ n l => n + l + 19)
    (fun _ _ _ a b => a + b + 37) (fun _ _ _ l q => l + q + 98) (fun _ _ _ l q => l + q + 98)
    (fun _ _ _ l q => l + q + 98) (fun _ _ _ _ l z f => l + z + f + 98)
    (fun _ a => a + 13) (fun _ _ m i => m + i + 26) (fun _ _ _ m i a => m + i + a + 52)
    Γ t e

private noncomputable def eOpWRec {S_sig : Sig} {O : Ops S_sig}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t) : Nat :=
  @Expr.rec S_sig O (fun _ _ _ => Nat)
    (fun _ => 0) 0 (fun _ => 0) (fun _ => 0)
    (fun _ _ a b => a + b) (fun _ _ a b => a + b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a + b) (fun _ _ a b => a + b)
    (fun _ a => a) (fun _ _ a b => a + b)
    (fun _ _ _ c a b => c + a + b)
    (fun _ _ a b => a + b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) 0 (fun _ a => a)
    (fun _ _ _ e n s => e + n + s) (fun _ _ _ e l r => e + l + r)
    (fun _ _ x b => x + b) (fun _ _ a => 1954 + a)
    0 (fun _ _ x l => x + l) (fun _ l => l) (fun _ _ n l => n + l)
    (fun _ _ _ a b => a + b) (fun _ _ _ l q => l + q) (fun _ _ _ l q => l + q)
    (fun _ _ _ l q => l + q) (fun _ _ _ _ l z f => l + z + f)
    (fun _ a => a) (fun _ _ m i => m + i) (fun _ _ _ m i a => m + i + a)
    Γ t e

private def atomicOpLen (o : pqAtomicOps.Op) : Nat := if isPqMFTbl0Op o then 48 else 98

private noncomputable def exprKSRec {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : KStats :=
  ⟨eNodesRec e, eLenRec atomicOpLen e, 0, 0, eOpWRec e⟩

private noncomputable def cNodesRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Nat :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Nat)
    (fun e => 1 + eNodesRec e)
    (fun _ _ sc sk => 1 + sc + sk)
    (fun b _ _ sc sd => 1 + eNodesRec b + sc + sd)
    (fun e _ _ sn ss => 1 + eNodesRec e + sn + ss)
    (fun e _ _ sl sr => 1 + eNodesRec e + sl + sr)
    (fun _ e => 1 + eNodesRec e) (fun _ e => 1 + eNodesRec e)
    (fun _ e _ sb => 1 + eNodesRec e + sb) (fun _ e _ sb => 1 + eNodesRec e + sb)
    (fun _ e _ sb => 1 + eNodesRec e + sb) (fun _ e _ sb => 1 + eNodesRec e + sb)
    (fun _ l _ mk sp => 1 + eNodesRec l + sp + eNodesRec mk)
    (fun _ l z _ sf => 1 + eNodesRec l + eNodesRec z + sf)
    Γ t c

private noncomputable def cLenRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Nat :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Nat)
    (fun e => eLenRec atomicOpLen e)
    (fun _ _ sc sk => sc + sk + 6)
    (fun b _ _ sc sd => eLenRec atomicOpLen b + sc + sd + 6)
    (fun e _ _ sn ss => eLenRec atomicOpLen e + sn + ss + 21)
    (fun e _ _ sl sr => eLenRec atomicOpLen e + sl + sr + 39)
    (fun _ e => eLenRec atomicOpLen e + 47) (fun _ e => eLenRec atomicOpLen e + 725)
    (fun _ e _ sb => eLenRec atomicOpLen e + sb + 28) (fun _ e _ sb => eLenRec atomicOpLen e + sb + 52)
    (fun _ e _ sb => eLenRec atomicOpLen e + sb + 52) (fun _ e _ sb => eLenRec atomicOpLen e + sb + 52)
    (fun _ l _ mk sp => eLenRec atomicOpLen l + sp + eLenRec atomicOpLen mk + 104)
    (fun _ l z _ sf => eLenRec atomicOpLen l + eLenRec atomicOpLen z + sf + 47)
    Γ t c

private noncomputable def cSampsRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Nat :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Nat)
    (fun _ => 0) (fun _ _ sc sk => sc + sk)
    (fun _ _ _ sc sd => sc + sd) (fun _ _ _ sn ss => sn + ss) (fun _ _ _ sl sr => sl + sr)
    (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb)
    (fun _ _ _ _ sp => sp) (fun _ _ _ _ sf => sf)
    Γ t c

private noncomputable def cQrysRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Nat :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Nat)
    (fun _ => 0) (fun _ _ sc sk => sc + sk)
    (fun _ _ _ sc sd => sc + sd) (fun _ _ _ sn ss => sn + ss) (fun _ _ _ sl sr => sl + sr)
    (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb)
    (fun _ _ _ _ sp => sp) (fun _ _ _ _ sf => sf)
    Γ t c

private noncomputable def cOpWRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Nat :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Nat)
    (fun e => eOpWRec e) (fun _ _ sc sk => sc + sk)
    (fun b _ _ sc sd => eOpWRec b + sc + sd) (fun e _ _ sn ss => eOpWRec e + sn + ss)
    (fun e _ _ sl sr => eOpWRec e + sl + sr)
    (fun _ e => eOpWRec e) (fun _ e => eOpWRec e)
    (fun _ e _ sb => eOpWRec e + sb) (fun _ e _ sb => eOpWRec e + sb)
    (fun _ e _ sb => eOpWRec e + sb) (fun _ e _ sb => eOpWRec e + sb)
    (fun _ l _ mk sp => eOpWRec l + sp + eOpWRec mk)
    (fun _ l z _ sf => eOpWRec l + eOpWRec z + sf)
    Γ t c

private noncomputable def compKSRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : KStats :=
  ⟨cNodesRec c, cLenRec c, cSampsRec c, cQrysRec c, cOpWRec c⟩

private theorem exprKS_eq_rec {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : exprKS e = exprKSRec e := by
  induction e <;> simp only [exprKS, exprKSRec, eNodesRec, eLenRec, eOpWRec, atomicOpLen, *]

private theorem compKS_eq_rec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compKS c = compKSRec c := by
  induction c <;> simp only [compKS, compKSRec, cNodesRec, cLenRec, cSampsRec, cQrysRec, cOpWRec,
    exprKS_eq_rec, exprKSRec, *]

private def fastLe (a b : Nat) : Bool :=
  Nat.beq (Nat.sub a b) 0

private def fastEq (a b : Nat) : Bool :=
  Nat.beq (Nat.sub a b) 0 && Nat.beq (Nat.sub b a) 0

private theorem fastLe_eq_ble (a b : Nat) : fastLe a b = Nat.ble a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastLe, Nat.beq_eq, Nat.ble_eq]
  exact Nat.sub_eq_zero_iff_le

private theorem fastEq_eq_true_iff (a b : Nat) : fastEq a b = true ↔ a = b := by
  simp only [fastEq, Bool.and_eq_true, Nat.beq_eq]
  change (a - b = 0 ∧ b - a = 0) ↔ a = b
  omega

private def KStats.fastLeB (a b : KStats) : Bool :=
  fastLe a.nodes b.nodes && fastLe a.len b.len && fastLe a.samps b.samps &&
  fastLe a.qrys b.qrys && fastLe a.opW b.opW

private theorem KStats.leB_of_fast {a b : KStats} (h : a.fastLeB b = true) : a.leB b = true := by
  simpa only [KStats.fastLeB, KStats.leB, fastLe_eq_ble] using h

private theorem compKSB_of_rec {B : KStats} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (h : (compKSRec c).fastLeB B = true) : compKSB B c = true := by
  rw [compKSB, compKS_eq_rec]; exact KStats.leB_of_fast h

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "kl_rfl" : tactic => `(tactic| exact KStats.leB_of_fast (by as_aux_lemma => kernel_rfl))
local macro "kb_rfl" : tactic => `(tactic| exact compKSB_of_rec (by as_aux_lemma => kernel_rfl))

section LegacyKS

private noncomputable def legacyExprKS {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (e : Expr pqxdhOps Γ t) : KStats :=
  ⟨eNodesRec e, eLenRec legacyOpLen e, 0, 0, eOpWRec e⟩

private theorem exprKS_mapExpr {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (e : Expr pqxdhOps Γ t) :
    exprKS (mapExpr e) = legacyExprKS e := by
  induction e <;> simp only [mapExpr, exprKS, legacyExprKS, eNodesRec, eLenRec, eOpWRec,
    exprKS_mapOpExpr, *]

private def mapSampKS : _root_.SignalPqxdh.LegacyCosted.PSamp → KStats
  | .bool | .index _ => ⟨2, 51, 1, 0, 0⟩
  | .bytes32 => ⟨6, 161, 1, 0, 1954⟩
  | .random64 => ⟨13, 438, 2, 0, 5862⟩
  | .drKey96 => ⟨18, 519, 3, 0, 5862⟩
  | .msgKeys80 => ⟨19, 567, 3, 0, 7816⟩

private def kiPrimQryKS : _root_.SignalPqxdh.LegacyCosted.PTag → KStats → KStats
  | .rootCreateChain, _ => ⟨6, 222, 0, 0, 3908⟩
  | .chainKdfSeed, _ | .chainKdfNext, _ | .aeadEnc _ _ _, _ => ⟨3, 102, 0, 0, 1954⟩
  | .spqrInitSend _ _, _ | .spqrInitRecv _ _, _ | .aeadDec _ _ _, _ => ⟨2, 4, 0, 0, 0⟩
  | .deriveMsgKeys _, _ => ⟨9, 342, 0, 0, 5862⟩
  | _, se => ⟨1 + se.nodes, se.len + 725, 0, 1, se.opW⟩

private def kiSigDdhQryKS : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → KStats → KStats
  | .inl g, se => kiPrimQryKS g se
  | .inr _, se => ⟨1 + se.nodes, se.len + 725, 0, 1, se.opW⟩

private def kiGdhQryKS : pqGapDhIface.Tag → KStats → KStats
  | .inl g, se => kiPrimQryKS g se
  | .inr _, se => ⟨1 + se.nodes, se.len + 725, 0, 1, se.opW⟩

private noncomputable def lcNodes {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (sKS : I.smp.Samp → KStats) (qKS : I.Tag → KStats → KStats)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps I Γ t) : Nat :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Nat)
    (fun e => 1 + eNodesRec e) (fun _ _ sc sk => 1 + sc + sk)
    (fun b _ _ sc sd => 1 + eNodesRec b + sc + sd)
    (fun e _ _ sn ss => 1 + eNodesRec e + sn + ss)
    (fun e _ _ sl sr => 1 + eNodesRec e + sl + sr)
    (fun s _ => (sKS s).nodes)
    (fun g e => (qKS g ⟨eNodesRec e, 0, 0, 0, 0⟩).nodes)
    (fun _ e _ sb => 1 + eNodesRec e + sb) (fun _ e _ sb => 1 + eNodesRec e + sb)
    (fun _ e _ sb => 1 + eNodesRec e + sb) (fun _ e _ sb => 1 + eNodesRec e + sb)
    (fun _ l _ mk sp => 1 + eNodesRec l + sp + eNodesRec mk)
    (fun _ l z _ sf => 1 + eNodesRec l + eNodesRec z + sf)
    Γ t c

private noncomputable def lcLen {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (sKS : I.smp.Samp → KStats) (qKS : I.Tag → KStats → KStats)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps I Γ t) : Nat :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Nat)
    (fun e => eLenRec legacyOpLen e) (fun _ _ sc sk => sc + sk + 6)
    (fun b _ _ sc sd => eLenRec legacyOpLen b + sc + sd + 6)
    (fun e _ _ sn ss => eLenRec legacyOpLen e + sn + ss + 21)
    (fun e _ _ sl sr => eLenRec legacyOpLen e + sl + sr + 39)
    (fun s _ => (sKS s).len)
    (fun g e => (qKS g ⟨0, eLenRec legacyOpLen e, 0, 0, 0⟩).len)
    (fun _ e _ sb => eLenRec legacyOpLen e + sb + 28) (fun _ e _ sb => eLenRec legacyOpLen e + sb + 52)
    (fun _ e _ sb => eLenRec legacyOpLen e + sb + 52) (fun _ e _ sb => eLenRec legacyOpLen e + sb + 52)
    (fun _ l _ mk sp => eLenRec legacyOpLen l + sp + eLenRec legacyOpLen mk + 104)
    (fun _ l z _ sf => eLenRec legacyOpLen l + eLenRec legacyOpLen z + sf + 47)
    Γ t c

private noncomputable def lcSamps {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (sKS : I.smp.Samp → KStats) (qKS : I.Tag → KStats → KStats)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps I Γ t) : Nat :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Nat)
    (fun _ => 0) (fun _ _ sc sk => sc + sk)
    (fun _ _ _ sc sd => sc + sd) (fun _ _ _ sn ss => sn + ss) (fun _ _ _ sl sr => sl + sr)
    (fun s _ => (sKS s).samps)
    (fun g _ => (qKS g ⟨0, 0, 0, 0, 0⟩).samps)
    (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb)
    (fun _ _ _ _ sp => sp) (fun _ _ _ _ sf => sf)
    Γ t c

private noncomputable def lcQrys {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (sKS : I.smp.Samp → KStats) (qKS : I.Tag → KStats → KStats)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps I Γ t) : Nat :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Nat)
    (fun _ => 0) (fun _ _ sc sk => sc + sk)
    (fun _ _ _ sc sd => sc + sd) (fun _ _ _ sn ss => sn + ss) (fun _ _ _ sl sr => sl + sr)
    (fun s _ => (sKS s).qrys)
    (fun g _ => (qKS g ⟨0, 0, 0, 0, 0⟩).qrys)
    (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb) (fun _ _ _ sb => sb)
    (fun _ _ _ _ sp => sp) (fun _ _ _ _ sf => sf)
    Γ t c

private noncomputable def lcOpW {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (sKS : I.smp.Samp → KStats) (qKS : I.Tag → KStats → KStats)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps I Γ t) : Nat :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Nat)
    (fun e => eOpWRec e) (fun _ _ sc sk => sc + sk)
    (fun b _ _ sc sd => eOpWRec b + sc + sd)
    (fun e _ _ sn ss => eOpWRec e + sn + ss)
    (fun e _ _ sl sr => eOpWRec e + sl + sr)
    (fun s _ => (sKS s).opW)
    (fun g e => (qKS g ⟨0, 0, 0, 0, eOpWRec e⟩).opW)
    (fun _ e _ sb => eOpWRec e + sb) (fun _ e _ sb => eOpWRec e + sb)
    (fun _ e _ sb => eOpWRec e + sb) (fun _ e _ sb => eOpWRec e + sb)
    (fun _ l _ mk sp => eOpWRec l + sp + eOpWRec mk)
    (fun _ l z _ sf => eOpWRec l + eOpWRec z + sf)
    Γ t c

private noncomputable def legacyCompKS {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (sKS : I.smp.Samp → KStats) (qKS : I.Tag → KStats → KStats)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps I Γ t) : KStats :=
  ⟨lcNodes sKS qKS c, lcLen sKS qKS c, lcSamps sKS qKS c, lcQrys sKS qKS c, lcOpW sKS qKS c⟩

private def KStats.eqB (a b : KStats) : Bool :=
  fastEq a.nodes b.nodes && fastEq a.len b.len && fastEq a.samps b.samps &&
  fastEq a.qrys b.qrys && fastEq a.opW b.opW

private theorem KStats.eq_of_eqB {a b : KStats} (h : a.eqB b = true) : a = b := by
  cases a; cases b
  simp only [KStats.eqB, Bool.and_eq_true, fastEq_eq_true_iff] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl

private theorem compKS_mapSamp {ι : Type} {T : OracleSpec ι}
    (A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    compKS (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp A (Γ := Γ) s) = mapSampKS s := by
  cases s <;> exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_mapComp_tlPrimKeyInd {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    compKS (mapComp tlPrimKeyInd c) = legacyCompKS mapSampKS kiPrimQryKS c := by
  induction c with
  | sample s _ => exact compKS_mapSamp _ s
  | query g e =>
      cases g with
      | rootCreateChain | chainKdfSeed | chainKdfNext | spqrInitSend _ _ | spqrInitRecv _ _
      | deriveMsgKeys _ | aeadEnc _ _ _ | aeadDec _ _ _ => exact KStats.eq_of_eqB (by rw [compKS_eq_rec]; k_rfl)
      | _ => exact congrArg (fun s : KStats => KStats.mk (1 + s.nodes) (s.len + 725) 0 1 s.opW) (exprKS_mapExpr e)
  | _ => simp only [mapComp, compKS, exprKS_mapExpr, legacyCompKS, legacyExprKS,
      lcNodes, lcLen, lcSamps, lcQrys, lcOpW, *]

private theorem compKS_mapComp_tlSigDdhKeyInd {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) :
    compKS (mapComp tlSigDdhKeyInd c) = legacyCompKS mapSampKS kiSigDdhQryKS c := by
  induction c with
  | sample s _ => exact compKS_mapSamp _ s
  | query g e =>
      rcases g with g | (m | ⟨⟩)
      · cases g with
        | rootCreateChain | chainKdfSeed | chainKdfNext | spqrInitSend _ _ | spqrInitRecv _ _
        | deriveMsgKeys _ | aeadEnc _ _ _ | aeadDec _ _ _ => exact KStats.eq_of_eqB (by rw [compKS_eq_rec]; k_rfl)
        | _ => exact congrArg (fun s : KStats => KStats.mk (1 + s.nodes) (s.len + 725) 0 1 s.opW) (exprKS_mapExpr e)
      · exact congrArg (fun s : KStats => KStats.mk (1 + s.nodes) (s.len + 725) 0 1 s.opW) (exprKS_mapExpr e)
      · exact congrArg (fun s : KStats => KStats.mk (1 + s.nodes) (s.len + 725) 0 1 s.opW) (exprKS_mapExpr e)
  | _ => simp only [mapComp, compKS, exprKS_mapExpr, legacyCompKS, legacyExprKS,
      lcNodes, lcLen, lcSamps, lcQrys, lcOpW, *]

private theorem legacyCompKS_bind {Γ a t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ a)
    (k : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (a :: Γ) t) :
    legacyCompKS mapSampKS kiSigDdhQryKS (.bind c k) =
      KStats.bind (legacyCompKS mapSampKS kiSigDdhQryKS c) (legacyCompKS mapSampKS kiSigDdhQryKS k) := rfl

private theorem legacyCompKS_ite {Γ t} (b : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) :
    legacyCompKS mapSampKS kiSigDdhQryKS (.ite b c d) =
      KStats.ite3 (legacyExprKS b) (legacyCompKS mapSampKS kiSigDdhQryKS c)
        (legacyCompKS mapSampKS kiSigDdhQryKS d) := rfl

private theorem legacyCompKS_liftGdhComp {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    legacyCompKS mapSampKS kiSigDdhQryKS (liftGdhComp c) = legacyCompKS mapSampKS kiGdhQryKS c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with g | ⟨⟩ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ KStats.bind ih1 ih2
  | ite b _ _ ih1 ih2 => exact congrArg₂ (KStats.ite3 (legacyExprKS b)) ih1 ih2
  | caseOpt e _ _ ih1 ih2 =>
      exact congrArg₂ (fun a b : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes + b.nodes) (eLenRec legacyOpLen e + a.len + b.len + 21)
         (a.samps + b.samps) (a.qrys + b.qrys) (eOpWRec e + a.opW + b.opW)) ih1 ih2
  | caseSum e _ _ ih1 ih2 =>
      exact congrArg₂ (fun a b : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes + b.nodes) (eLenRec legacyOpLen e + a.len + b.len + 39)
         (a.samps + b.samps) (a.qrys + b.qrys) (eOpWRec e + a.opW + b.opW)) ih1 ih2
  | iter _ e _ ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes) (eLenRec legacyOpLen e + a.len + 28)
         a.samps a.qrys (eOpWRec e + a.opW)) ih
  | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes) (eLenRec legacyOpLen e + a.len + 52)
         a.samps a.qrys (eOpWRec e + a.opW)) ih
  | consumeFirstM _ l _ mk ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec l + a.nodes + eNodesRec mk)
         (eLenRec legacyOpLen l + a.len + eLenRec legacyOpLen mk + 104)
         a.samps a.qrys (eOpWRec l + a.opW + eOpWRec mk)) ih
  | foldM _ l z _ ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec l + eNodesRec z + a.nodes)
         (eLenRec legacyOpLen l + eLenRec legacyOpLen z + a.len + 47)
         a.samps a.qrys (eOpWRec l + eOpWRec z + a.opW)) ih

private theorem legacyCompKS_liftGdhToSigDdh {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    legacyCompKS mapSampKS kiSigDdhQryKS
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh c) =
      legacyCompKS mapSampKS kiGdhQryKS c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with g | ⟨⟩ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ KStats.bind ih1 ih2
  | ite b _ _ ih1 ih2 => exact congrArg₂ (KStats.ite3 (legacyExprKS b)) ih1 ih2
  | caseOpt e _ _ ih1 ih2 =>
      exact congrArg₂ (fun a b : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes + b.nodes) (eLenRec legacyOpLen e + a.len + b.len + 21)
         (a.samps + b.samps) (a.qrys + b.qrys) (eOpWRec e + a.opW + b.opW)) ih1 ih2
  | caseSum e _ _ ih1 ih2 =>
      exact congrArg₂ (fun a b : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes + b.nodes) (eLenRec legacyOpLen e + a.len + b.len + 39)
         (a.samps + b.samps) (a.qrys + b.qrys) (eOpWRec e + a.opW + b.opW)) ih1 ih2
  | iter _ e _ ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes) (eLenRec legacyOpLen e + a.len + 28)
         a.samps a.qrys (eOpWRec e + a.opW)) ih
  | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec e + a.nodes) (eLenRec legacyOpLen e + a.len + 52)
         a.samps a.qrys (eOpWRec e + a.opW)) ih
  | consumeFirstM _ l _ mk ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec l + a.nodes + eNodesRec mk)
         (eLenRec legacyOpLen l + a.len + eLenRec legacyOpLen mk + 104)
         a.samps a.qrys (eOpWRec l + a.opW + eOpWRec mk)) ih
  | foldM _ l z _ ih =>
      exact congrArg (fun a : KStats =>
        KStats.mk (1 + eNodesRec l + eNodesRec z + a.nodes)
         (eLenRec legacyOpLen l + eLenRec legacyOpLen z + a.len + 47)
         a.samps a.qrys (eOpWRec l + eOpWRec z + a.opW)) ih

private theorem compKS_runAt1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (c : Comp pqAtomicOps I [A] R) :
    compKS (runAt1 aE c) = KStats.bind (KStats.ret (exprKS aE)) (compKS c) := by
  simp only [runAt1, compKS, compKS_rename, KStats.bind, KStats.ret]

private theorem compKS_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    compKS (runAt2 aE bE c) =
      KStats.bind (KStats.ret (exprKS bE)) (KStats.bind (KStats.ret (exprKS aE)) (compKS c)) := by
  simp only [runAt2, compKS, compKS_rename, exprKS_rename, KStats.bind, KStats.ret]

private theorem compKS_runAt3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    compKS (runAt3 aE bE cE m) =
      KStats.bind (KStats.ret (exprKS cE))
        (KStats.bind (KStats.ret (exprKS bE)) (KStats.bind (KStats.ret (exprKS aE)) (compKS m))) := by
  simp only [runAt3, compKS, compKS_rename, exprKS_rename, KStats.bind, KStats.ret]

private theorem compKS_runAt4 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D)
    (m : Comp pqAtomicOps I [A, B, C, D] R) :
    compKS (runAt4 aE bE cE dE m) =
      KStats.bind (KStats.ret (exprKS dE))
        (KStats.bind (KStats.ret (exprKS cE))
          (KStats.bind (KStats.ret (exprKS bE)) (KStats.bind (KStats.ret (exprKS aE)) (compKS m)))) := by
  simp only [runAt4, compKS, compKS_rename, exprKS_rename, KStats.bind, KStats.ret]

private theorem compKS_runAt5 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    compKS (runAt5 aE bE cE dE eE m) =
      KStats.bind (KStats.ret (exprKS eE))
        (KStats.bind (KStats.ret (exprKS dE))
          (KStats.bind (KStats.ret (exprKS cE))
            (KStats.bind (KStats.ret (exprKS bE)) (KStats.bind (KStats.ret (exprKS aE)) (compKS m))))) := by
  simp only [runAt5, compKS, compKS_rename, exprKS_rename, KStats.bind, KStats.ret]

private theorem compKS_runAt6 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    compKS (runAt6 aE bE cE dE eE fE m) =
      KStats.bind (KStats.ret (exprKS fE))
        (KStats.bind (KStats.ret (exprKS eE))
          (KStats.bind (KStats.ret (exprKS dE))
            (KStats.bind (KStats.ret (exprKS cE))
              (KStats.bind (KStats.ret (exprKS bE)) (KStats.bind (KStats.ret (exprKS aE)) (compKS m)))))) := by
  simp only [runAt6, compKS, compKS_rename, exprKS_rename, KStats.bind, KStats.ret]

private theorem compKS_bind_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) t) :
    compKS (.bind c k) = KStats.bind (compKS c) (compKS k) := rfl

private theorem compKS_ret_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    compKS (I := I) (.ret e) = KStats.ret (exprKS e) := rfl

private theorem compKS_ite_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps I Γ t) :
    compKS (.ite b c d) = KStats.ite3 (exprKS b) (compKS c) (compKS d) := rfl

private theorem compKS_caseOpt_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt a)) (n : Comp pqAtomicOps I Γ t) (s : Comp pqAtomicOps I (a :: Γ) t) :
    compKS (.caseOpt e n s) = KStats.caseOpt3 (exprKS e) (compKS n) (compKS s) := rfl

private theorem compKS_caseSum_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b)) (l : Comp pqAtomicOps I (a :: Γ) t)
    (r : Comp pqAtomicOps I (b :: Γ) t) :
    compKS (.caseSum e l r) = KStats.caseSum3 (exprKS e) (compKS l) (compKS r) := rfl

private theorem compKS_avlSearchB192C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) :
    compKS (avlSearchB192C (I := I) cap tblE keyE) =
      KStats.bind (KStats.ret (exprKS (.pair tblE keyE))) ⟨111, 1215, 0, 0, 3908⟩ := by
  unfold avlSearchB192C; rw [compKS_bind_eq, compKS_ret_eq]
  exact congrArg (KStats.bind _) (KStats.eq_of_eqB (by rw [compKS_eq_rec]; k_rfl))

private theorem compKS_avlInsertAtPathC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ _)
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    compKS (avlInsertAtPathC (I := I) cap tblE pathE keyE valE) =
      KStats.bind (KStats.ret (exprKS (.pair (.pair tblE pathE) (.pair keyE valE)))) ⟨844, 8327, 0, 0, 0⟩ := by
  unfold avlInsertAtPathC; rw [compKS_bind_eq, compKS_ret_eq]
  exact congrArg (KStats.bind _) (KStats.eq_of_eqB (by rw [compKS_eq_rec]; k_rfl))

private theorem legacyKS_acceptOpkGdh2ShadowBH (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty)
    (sm : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (bSt : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (fgSc : Var Γ₄ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)
    (x : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy) :
    legacyCompKS mapSampKS kiGdhQryKS
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH.acceptOpkGdh2ShadowBH
        (Δ := Δ) S f pa sm bSt fgSc x) = ⟨3624, 97815, 12, 79, 244250⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem legacyKS_acceptNoOpkGdhShadowBH (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (bSt : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (fgSc : Var Γ₃ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy) :
    legacyCompKS mapSampKS kiGdhQryKS
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH.acceptNoOpkGdhShadowBH
        (Δ := Δ) S f sm bSt fgSc x) = ⟨1826, 48152, 6, 38, 128964⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_var {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (v : Var Γ t) :
    exprKS (.var v) = ⟨1, 6, 0, 0, 0⟩ := rfl
private theorem exprKS_v0 {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} :
    exprKS (Expr.v0 (Γ := Γ) (t := t)) = ⟨1, 6, 0, 0, 0⟩ := rfl
private theorem exprKS_v1 {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig} :
    exprKS (Expr.v1 (Γ := Γ) (a := a) (t := t)) = ⟨1, 6, 0, 0, 0⟩ := rfl
private theorem exprKS_v2 {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig} :
    exprKS (Expr.v2 (Γ := Γ) (a := a) (b := b) (t := t)) = ⟨1, 6, 0, 0, 0⟩ := rfl
private theorem exprKS_v3 {Γ : List (Ty pqAtomicSig)} {a b c t : Ty pqAtomicSig} :
    exprKS (Expr.v3 (Γ := Γ) (a := a) (b := b) (c := c) (t := t)) = ⟨1, 6, 0, 0, 0⟩ := rfl
private theorem exprKS_v4 {Γ : List (Ty pqAtomicSig)} {a b c d t : Ty pqAtomicSig} :
    exprKS (Expr.v4 (Γ := Γ) (a := a) (b := b) (c := c) (d := d) (t := t)) = ⟨1, 6, 0, 0, 0⟩ := rfl
private theorem exprKS_unit {Γ : List (Ty pqAtomicSig)} :
    exprKS (Γ := Γ) .unit = ⟨1, 4, 0, 0, 0⟩ := rfl
private theorem exprKS_bool {Γ : List (Ty pqAtomicSig)} (b : Bool) :
    exprKS (Γ := Γ) (.bool b) = ⟨1, 4, 0, 0, 0⟩ := rfl
private theorem exprKS_nat {Γ : List (Ty pqAtomicSig)} (n : Nat) :
    exprKS (Γ := Γ) (.nat n) = ⟨1, 4, 0, 0, 0⟩ := rfl
private theorem exprKS_none {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} :
    exprKS (Γ := Γ) (t := .opt t) .none = ⟨1, 4, 0, 0, 0⟩ := rfl
private theorem exprKS_fst {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.prod a b)) :
    exprKS (.fst e) = let s := exprKS e; ⟨1 + s.nodes, s.len + 9, 0, 0, s.opW⟩ := rfl
private theorem exprKS_snd {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.prod a b)) :
    exprKS (.snd e) = let s := exprKS e; ⟨1 + s.nodes, s.len + 9, 0, 0, s.opW⟩ := rfl
private theorem exprKS_pair {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (x : Expr pqAtomicOps Γ a) (y : Expr pqAtomicOps Γ b) :
    exprKS (.pair x y) =
      let sx := exprKS x; let sy := exprKS y
      ⟨1 + sx.nodes + sy.nodes, sx.len + sy.len + 18, 0, 0, sx.opW + sy.opW⟩ := rfl
private theorem exprKS_inl {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (x : Expr pqAtomicOps Γ a) :
    exprKS (.inl (u := b) x) = let s := exprKS x; ⟨1 + s.nodes, s.len + 16, 0, 0, s.opW⟩ := rfl
private theorem exprKS_inr {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (x : Expr pqAtomicOps Γ b) :
    exprKS (.inr (t := a) x) = let s := exprKS x; ⟨1 + s.nodes, s.len + 16, 0, 0, s.opW⟩ := rfl
private theorem exprKS_some {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (x : Expr pqAtomicOps Γ a) :
    exprKS (.some x) = let s := exprKS x; ⟨1 + s.nodes, s.len + 16, 0, 0, s.opW⟩ := rfl
private theorem exprKS_eqN {Γ : List (Ty pqAtomicSig)}
    (x y : Expr pqAtomicOps Γ .nat) :
    exprKS (.eqN x y) =
      let sx := exprKS x; let sy := exprKS y
      ⟨1 + sx.nodes + sy.nodes, sx.len + sy.len + 15, 0, 0, sx.opW + sy.opW⟩ := rfl
private theorem exprKS_op {Γ : List (Ty pqAtomicSig)}
    (o : pqAtomicOps.Op) (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)) :
    exprKS (.op o a) =
      let s := exprKS a
      ⟨1 + s.nodes, s.len + (if isPqMFTbl0Op o then 48 else 98), 0, 0, 1954 + s.opW⟩ := rfl

private theorem exprKS_aop_finVal {Γ : List (Ty pqAtomicSig)} (n : Nat)
    (v : Var Γ (.base (.fin n))) :
    exprKS (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop
      (.finVal n) (.var v)) = ⟨2, 104, 0, 0, 1954⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_aop_finVal_v0 {Γ : List (Ty pqAtomicSig)} (n : Nat) :
    exprKS (Γ := .base (.fin n) :: Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop
        (.finVal n) .v0) = ⟨2, 104, 0, 0, 1954⟩ :=
  exprKS_aop_finVal n .zero

private theorem exprKS_finPairToNatE {Γ : List (Ty pqAtomicSig)} (a b : Nat) :
    exprKS (Γ := .prod (.base (.fin a)) (.base (.fin b)) :: Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finPairToNatE
        a b .v0) = ⟨7, 244, 0, 0, 3908⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_finTripleToNatE {Γ : List (Ty pqAtomicSig)} (a b c : Nat) :
    exprKS (Γ := .prod (.base (.fin a)) (.prod (.base (.fin b)) (.base (.fin c))) :: Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finTripleToNatE
        a b c .v0) = ⟨13, 393, 0, 0, 5862⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_finSidToNatExpr {Γ : List (Ty pqAtomicSig)} (S : Setup) :
    exprKS (Γ := _ :: Γ)
      (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0) =
      ⟨55, 1553, 0, 0, 19540⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_initPayToNatE {Γ : List (Ty pqAtomicSig)} (N_s : Nat) (S : Setup) :
    exprKS (Γ := _ :: Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.initPayToNatE
        N_s S .v0) = ⟨12, 295, 0, 0, 3908⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_accPayToNatE {Γ : List (Ty pqAtomicSig)} (N_o : Nat) (S : Setup)
    (v : Var Γ _) :
    exprKS (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.accPayToNatE
      N_o S (.var v)) = ⟨19, 453, 0, 0, 5862⟩ :=
  KStats.eq_of_eqB (by k_rfl)

private theorem exprKS_accPayToNatE_v0 {Γ : List (Ty pqAtomicSig)} (N_o : Nat) (S : Setup) :
    exprKS (Γ := _ :: Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.accPayToNatE
        N_o S .v0) = ⟨19, 453, 0, 0, 5862⟩ :=
  exprKS_accPayToNatE N_o S .zero

private theorem exprKS_accPayToNatE_v3 {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    (N_o : Nat) (S : Setup) :
    exprKS (Γ := a :: b :: c :: _ :: Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.accPayToNatE
        N_o S .v3) = ⟨19, 453, 0, 0, 5862⟩ :=
  exprKS_accPayToNatE N_o S (.succ (.succ (.succ .zero)))

private theorem exprKS_shcrRoListAtomicE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)) :
    exprKS (shcrRoListAtomicE sE) =
      let sx := exprKS sE; ⟨13 + sx.nodes, sx.len + 111, 0, 0, sx.opW⟩ := by
  unfold shcrRoListAtomicE; dsimp only [exprKS]; rw [exprKS_rename, exprKS_mapExpr]
  have h : legacyExprKS (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrGetRoE
      (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy]) (.var .zero)) =
      ⟨12, 105, 0, 0, 0⟩ := KStats.eq_of_eqB (by k_rfl)
  rw [h]; dsimp only; congr 1; omega

private theorem exprKS_atomicRNoneE {S : Setup} {Γ : List (Ty pqAtomicSig)} :
    exprKS (Γ := Γ) (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.atomicRNoneE (S := S)) =
      ⟨2, 20, 0, 0, 0⟩ := rfl

private theorem exprKS_letE {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (x : Expr pqAtomicOps Γ a) (y : Expr pqAtomicOps (a :: Γ) b) :
    exprKS (.letE x y) =
      let sx := exprKS x; let sy := exprKS y
      ⟨1 + sx.nodes + sy.nodes, sx.len + sy.len + 6, 0, 0, sx.opW + sy.opW⟩ := rfl

private theorem compKS_roShadowQueryC {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift I₁ A) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} (rE : Expr pqAtomicOps Γ _) (tE : Expr pqAtomicOps Γ _)
    (sE : Expr pqAtomicOps Γ _) :
    compKS (roShadowQueryC tl cap rE tE sE) =
      KStats.bind (KStats.ret (exprKS (.pair rE (.pair tE (.pair sE
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop
          (.pbytesToBytes 192) sE)))))) ⟨1036, 10599, 3, 0, 9770⟩ := by
  unfold roShadowQueryC
  rw [compKS_bind_eq, compKS_ret_eq]
  refine congrArg (KStats.bind _) ?_
  simp only [compKS_bind_eq, compKS_avlSearchB192C, compKS_caseOpt_eq, compKS_avlInsertAtPathC]
  exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_roRawFallback_gdh (f : KeyIndKFuels) :
    compKS (roRawFallbackShadowAtomicC gdhLift1Key f) = ⟨1136, 11738, 3, 0, 13678⟩ := by
  unfold roRawFallbackShadowAtomicC
  simp only [compKS_bind_eq, compKS_avlSearchB192C, compKS_caseOpt_eq, compKS_avlInsertAtPathC,
    compKS_runAt3, compKS_ret_eq, exprKS_mapExpr]
  exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_liftGdhAtomic_1key {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compKS (liftGdhAtomic gdhLift1Key c) = legacyCompKS mapSampKS kiGdhQryKS c := by
  unfold liftGdhAtomic gdhLift1Key; dsimp only
  rw [compKS_mapComp_tlSigDdhKeyInd, legacyCompKS_liftGdhComp]

private theorem compKS_roParsedPostPos_gdh (f : KeyIndKFuels) :
    compKS (roParsedPostPosShadowAtomicC gdhLift1Key f) = ⟨1734, 23712, 3, 8, 54712⟩ := by
  unfold roParsedPostPosShadowAtomicC
  simp only [compKS_bind_eq, compKS_avlSearchB192C, compKS_caseOpt_eq, compKS_avlInsertAtPathC,
    compKS_runAt3, compKS_runAt4, compKS_ret_eq, exprKS_rename, exprKS_mapExpr,
    compKS_liftGdhAtomic_1key]
  exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_roParsedShadowAtomicC_gdh (f : KeyIndKFuels) :
    compKS (roParsedShadowAtomicC gdhLift1Key f) = ⟨5934, 79275, 12, 23, 181722⟩ := by
  unfold roParsedShadowAtomicC; dsimp only
  simp only [compKS_ite_eq, compKS_bind_eq, compKS_runAt1, compKS_runAt3, exprKS_rename,
    exprKS_mapExpr, compKS_roRawFallback_gdh, compKS_roParsedPostPos_gdh,
    compKS_liftGdhAtomic_1key]
  exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_liftSigDdhNoFgArm (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q])
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [stTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy)) :
    compKS (liftSigDdhNoFgArm S payE arm) =
      KStats.bind (KStats.bind (KStats.ret (exprKS payE))
        (KStats.bind (KStats.ret ⟨2, 15, 0, 0, 0⟩) (legacyCompKS mapSampKS kiSigDdhQryKS arm)))
        ⟨9, 81, 0, 0, 0⟩ := by
  unfold liftSigDdhNoFgArm
  rw [compKS_bind_eq, compKS_runAt2, compKS_mapComp_tlSigDdhKeyInd]; rfl

private theorem compKS_liftSigDdhSessArm (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q])
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
        (.prod stTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy))) :
    compKS (liftSigDdhSessArm S payE arm) =
      KStats.bind (KStats.bind (KStats.ret (exprKS payE))
        (KStats.bind (KStats.ret ⟨11, 108, 0, 0, 0⟩) (legacyCompKS mapSampKS kiSigDdhQryKS arm)))
        ⟨22, 210, 0, 0, 0⟩ := by
  unfold liftSigDdhSessArm
  rw [compKS_bind_eq, compKS_runAt2, compKS_mapComp_tlSigDdhKeyInd]; rfl

private theorem compKS_shcrLiftLegArmK (S : Setup) {A : Ty pqAtomicSig} {P : PT}
    (payE : Expr pqAtomicOps [A, _, _] (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy P))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [_, P] _) :
    compKS (shcrLiftLegArmK S payE leg) =
      KStats.bind (KStats.bind (KStats.ret (exprKS payE))
        (KStats.bind (KStats.ret ⟨2, 15, 0, 0, 0⟩) (legacyCompKS mapSampKS kiPrimQryKS leg)))
        ⟨9, 81, 0, 0, 0⟩ := by
  unfold shcrLiftLegArmK
  rw [compKS_bind_eq, compKS_runAt2, compKS_mapComp_tlPrimKeyInd]; rfl

private theorem compKS_shcrRoArmK (S : Setup) (capRo : Nat) :
    compKS (shcrRoArmK S capRo) = ⟨1243, 12612, 3, 0, 11724⟩ := by
  unfold shcrRoArmK
  simp only [compKS_bind_eq, compKS_roShadowQueryC, compKS_runAt3, compKS_mapComp_tlPrimKeyInd,
    compKS_ret_eq, exprKS_shcrRoListAtomicE, exprKS_pair, exprKS_fst, exprKS_snd,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, exprKS_op,
    exprKS_v0, exprKS_v1, exprKS_v2]
  exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_shcrInitArmPostKH (S : Setup) (K_on capRo N_s : Nat) (opk : Bool) :
    compKS (shcrInitArmPostKH S K_on capRo N_s opk) =
      if opk then ⟨2768, 50110, 8, 28, 95746⟩ else ⟨2768, 50118, 8, 28, 95746⟩ := by
  unfold shcrInitArmPostKH
  simp only [compKS_bind_eq, compKS_runAt2, compKS_mapComp_tlPrimKeyInd, compKS_caseSum_eq,
    compKS_roShadowQueryC, compKS_runAt4, compKS_ret_eq, exprKS_initPayToNatE,
    exprKS_shcrRoListAtomicE, exprKS_pair, exprKS_fst, exprKS_snd,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, exprKS_op,
    exprKS_v0, exprKS_v1, exprKS_v3, exprKS_v4]
  cases opk <;> exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_shcrInitArmPreKH (S : Setup) (K_on capRo N_s : Nat) (opk : Bool) :
    compKS (shcrInitArmPreKH S K_on capRo N_s opk) =
      if opk then ⟨3296, 62313, 8, 37, 117240⟩ else ⟨3296, 62329, 8, 37, 117240⟩ := by
  unfold shcrInitArmPreKH
  simp only [compKS_bind_eq, compKS_runAt2, compKS_mapComp_tlPrimKeyInd, compKS_caseOpt_eq,
    compKS_rename, compKS_shcrInitArmPostKH, compKS_ret_eq, exprKS_initPayToNatE,
    exprKS_pair, exprKS_fst, exprKS_snd, exprKS_inl, exprKS_inr, exprKS_v0, exprKS_v1]
  cases opk <;> exact KStats.eq_of_eqB (by k_rfl)

private theorem compKS_shcrAccArmPostKH (S : Setup) (K_on capRo N_o : Nat) (opk : Bool) :
    compKS (shcrAccArmPostKH S K_on capRo N_o opk) =
      if opk then ⟨3081, 51510, 6, 23, 144596⟩ else ⟨2917, 49007, 6, 22, 142642⟩ := by
  unfold shcrAccArmPostKH
  simp only [compKS_bind_eq, compKS_runAt2, compKS_mapComp_tlPrimKeyInd, compKS_caseOpt_eq,
    compKS_roShadowQueryC, compKS_runAt5, compKS_ret_eq, exprKS_accPayToNatE_v0,
    exprKS_accPayToNatE_v3, exprKS_shcrRoListAtomicE, exprKS_pair, exprKS_fst, exprKS_snd,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, exprKS_op,
    exprKS_v0, exprKS_v1, exprKS_v2, exprKS_v3, exprKS_v4]
  cases opk <;> exact KStats.eq_of_eqB (by k_rfl)

end LegacyKS

theorem sigH_init_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨200, 2500, 5, 0, 20000⟩ (sigKeyInd1KeyKindAtomicProgH S b).init = true := by
  show compKSB _ (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> kb_rfl

theorem sigH_handle_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨22500, 443000, 60, 268, 1120000⟩ (sigKeyInd1KeyKindAtomicProgH S b).handle = true := by
  show compKSB _ (sig1KeyKindHandleCH S b) = true
  unfold sig1KeyKindHandleCH; dsimp only
  refine compKSB_mono (B := KStats.dispatch14
    ⟨350, 4260, 1, 1, 8000⟩ ⟨300, 3070, 0, 0, 6000⟩ ⟨770, 16030, 10, 8, 61000⟩
    ⟨360, 4630, 1, 1, 14000⟩ ⟨2800, 73720, 8, 58, 198000⟩ ⟨2800, 73670, 8, 58, 196000⟩
    ⟨3800, 99630, 12, 79, 255000⟩ ⟨1970, 49530, 6, 38, 135000⟩ ⟨1470, 16800, 0, 0, 24000⟩
    ⟨6030, 80010, 12, 23, 182000⟩ ⟨10, 50, 0, 0, 0⟩ ⟨1140, 13190, 0, 0, 24000⟩
    ⟨260, 3970, 0, 2, 6000⟩ ⟨340, 3590, 0, 0, 8000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  refine compKSB_dispatchKeyIndQ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_aop_finVal_v0]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_aop_finVal_v0]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finPairToNatE]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finTripleToNatE]; kl_rfl)
    ?_ ?_ ?_ ?_
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finSidToNatExpr]; kl_rfl)
    ?_ (by rw [compKSB, compKS_ret_eq]; simp only [exprKS_pair, exprKS_atomicRNoneE, exprKS_v1]; decide)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finSidToNatExpr]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_v0]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finPairToNatE]; kl_rfl)
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_initPayToNatE]
    unfold sigKindInitiateSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind, legacyCompKS_ite]; rw [legacyCompKS_liftGdhToSigDdh]; kl_rfl
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_initPayToNatE]
    unfold sigKindInitiateSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind, legacyCompKS_ite]; rw [legacyCompKS_liftGdhToSigDdh]; kl_rfl
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_accPayToNatE_v0]
    unfold sigKindAcceptOpkSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind, legacyCompKS_ite]; rw [legacyCompKS_liftGdhToSigDdh, legacyKS_acceptOpkGdh2ShadowBH]; kl_rfl
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_accPayToNatE_v0]
    unfold sigKindAcceptNoOpkSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind, legacyCompKS_ite]; rw [legacyCompKS_liftGdhToSigDdh, legacyKS_acceptNoOpkGdhShadowBH]; kl_rfl
  · unfold sigKindRoArm
    rw [compKSB, compKS_ite_eq, compKS_bind_eq, compKS_runAt2, compKS_roParsedShadowAtomicC_gdh]
    unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigHasForgeryAtomicE
      Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigGetFgAtomicE
      Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sigSetFgAtomicE
    simp only [compKS_ret_eq, exprKS_atomicRNoneE, exprKS_letE, exprKS_rename, exprKS_mapExpr,
      exprKS_pair, exprKS_fst, exprKS_snd, exprKS_v0, exprKS_v1, exprKS_v2]
    kl_rfl

theorem sigH_finish_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨50, 500, 0, 0, 5000⟩ (sigKeyInd1KeyKindAtomicProgH S b).finish = true := by kb_rfl

section GdhInitKSB

private theorem gdhKS_bern {Δ : List PT} (A B_w : Nat) :
    compKSB ⟨40, 300, 3, 0, 4000⟩
      (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B_w))) = true := by
  unfold bernoulliRatioGdhC
  split
  · k_rfl
  split
  · k_rfl
  split <;> k_rfl

private theorem gdhKS_choose {K : KStats} {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (h1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], compKSB K (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) = true)
    (h2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], compKSB K (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) = true) :
    compKSB ⟨2 * K.nodes + 60, 2 * K.len + 400, 2 * K.samps + 3, 2 * K.qrys, 2 * K.opW + 4000⟩
      (mapComp tlSigDdhKeyInd (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) = true := by
  unfold chooseArm2C
  split
  · exact compKSB_mono (by simp only [KStats.Le]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) h2
  split
  · exact compKSB_mono (by simp only [KStats.Le]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) h1
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
  refine compKSB_mono (B := KStats.bind ⟨40, 300, 3, 0, 4000⟩ (KStats.iteSame ⟨10, 60, 0, 0, 0⟩ K))
    (by simp only [KStats.Le, KStats.bind, KStats.iteSame]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_
  exact compKSB_bind (gdhKS_bern w1 w2) (compKSB_ite_same (B0 := ⟨10, 60, 0, 0, 0⟩) (B := K) (by k_rfl) h1 h2)

private theorem gdhKS_params (S : Setup) (b : QueryBudget) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    compKSB ⟨1500, 5000, 20, 0, 50000⟩
      (mapComp tlSigDdhKeyInd (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) = true := by
  unfold initParams1KeyKindC
  split; · k_rfl
  refine compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩
    (gdhKS_choose (K := ⟨2 * 300 + 60, 2 * 900 + 400, 2 * 2 + 3, 2 * 0, 2 * 8000 + 4000⟩) _ _ _ _ ?_ ?_) <;>
    intros <;> refine gdhKS_choose (K := ⟨300, 900, 2, 0, 8000⟩) _ _ _ _ ?_ ?_ <;>
    intros <;> (split <;> k_rfl)

theorem gdhH_init_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨1900, 10000, 25, 0, 80000⟩ (fgKeyInd1KeyGapDhKindAtomicProgH S b).init = true := by
  show compKSB _ (gdh1KeyKindInitC S b) = true
  unfold gdh1KeyKindInitC gdh1KeyKindBaseInit
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  refine compKSB_mono
    (B := KStats.bind (KStats.bind ⟨50, 500, 0, 0, 0⟩
      (KStats.bind ⟨1500, 5000, 20, 0, 50000⟩ ⟨200, 2000, 2, 0, 10000⟩)) ⟨100, 2000, 0, 0, 20000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  exact compKSB_bind (compKSB_bind (by k_rfl) (compKSB_bind (gdhKS_params S b _) (by k_rfl))) (by k_rfl)

end GdhInitKSB

theorem gdhH_handle_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨22500, 440000, 60, 270, 1040000⟩ (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle = true := by
  show compKSB _ (gdh1KeyKindHandleCH S b) = true
  unfold gdh1KeyKindHandleCH; dsimp only
  refine compKSB_mono (B := KStats.dispatch14
    ⟨250, 3300, 1, 1, 6000⟩ ⟨280, 2800, 0, 0, 2000⟩ ⟨680, 15100, 10, 8, 60000⟩
    ⟨280, 3800, 1, 1, 10000⟩ ⟨2450, 66100, 8, 54, 158000⟩ ⟨2450, 66100, 8, 54, 156000⟩
    ⟨3800, 99700, 12, 79, 255000⟩ ⟨1970, 49600, 6, 38, 135000⟩ ⟨1470, 16900, 0, 0, 24000⟩
    ⟨6030, 80100, 12, 23, 182000⟩ ⟨10, 60, 0, 0, 0⟩ ⟨1140, 13300, 0, 0, 24000⟩
    ⟨260, 4000, 0, 2, 6000⟩ ⟨340, 3700, 0, 0, 8000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  refine compKSB_dispatchKeyIndQ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_aop_finVal_v0]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_aop_finVal_v0]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finPairToNatE]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finTripleToNatE]; kl_rfl)
    ?_ ?_ ?_ ?_
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finSidToNatExpr]; kl_rfl)
    ?_ (by rw [compKSB, compKS_ret_eq]; simp only [exprKS_pair, exprKS_atomicRNoneE, exprKS_v1]; decide)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finSidToNatExpr]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_v0]; kl_rfl)
    (by rw [compKSB, compKS_liftSigDdhNoFgArm, exprKS_finPairToNatE]; kl_rfl)
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_initPayToNatE]
    unfold gdhKindInitiateSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind]; rw [legacyCompKS_liftGdhComp]; kl_rfl
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_initPayToNatE]
    unfold gdhKindInitiateSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind]; rw [legacyCompKS_liftGdhComp]; kl_rfl
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_accPayToNatE_v0]
    unfold gdhKindAcceptOpkSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind]; rw [legacyCompKS_liftGdhComp, legacyKS_acceptOpkGdh2ShadowBH]; kl_rfl
  · rw [compKSB, compKS_liftSigDdhSessArm, exprKS_accPayToNatE_v0]
    unfold gdhKindAcceptNoOpkSessLegH _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
    simp only [legacyCompKS_bind]; rw [legacyCompKS_liftGdhComp, legacyKS_acceptNoOpkGdhShadowBH]; kl_rfl
  · unfold gdhKindRoArm
    rw [compKSB, compKS_bind_eq, compKS_runAt2, compKS_roParsedShadowAtomicC_gdh]
    simp only [compKS_ret_eq, exprKS_pair, exprKS_fst, exprKS_snd, exprKS_v0, exprKS_v1, exprKS_v2]
    decide

theorem gdhH_finish_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨450, 13000, 0, 10, 35000⟩ (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish = true := by
  show compKSB _ (gdh1KeyKindFinishCH S b) = true
  unfold gdh1KeyKindFinishCH
  rw [compKSB, compKS_runAt2, compKS_liftGdhAtomic_1key]
  simp only [exprKS_fst, exprKS_v0, exprKS_v1]; kl_rfl

theorem shcrK_init_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨200, 2000, 5, 0, 12000⟩ (shcr1KeyKindInitC S b) = true := by
  simp only [shcr1KeyKindInitC, shcr1KeyKindBaseInit]; split <;> kb_rfl

private theorem shcrKH_sharedArms_ksb (S : Setup) (K_on : Nat) :
    compKSB ⟨226, 3072, 1, 1, 4000⟩ (shcrLiftLegArmK S (P := .nat)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop (.finVal S.N_id) .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitPrin1KeyLeg K_on)) = true ∧
    compKSB ⟨246, 2572, 0, 0, 2000⟩ (shcrLiftLegArmK S (P := .nat)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop (.finVal S.N_id) .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrCorruptLeg K_on)) = true ∧
    compKSB ⟨1016, 21972, 19, 11, 81000⟩ (shcrLiftLegArmK S (P := .prod .nat .nat)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finPairToNatE S.N_id S.N_recv .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrActiveGenSpkLeg S K_on)) = true ∧
    compKSB ⟨256, 3572, 1, 1, 8000⟩ (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrGenOpkLeg K_on)) = true ∧
    compKSB ⟨1416, 16372, 0, 0, 20000⟩ (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrTestLeg K_on)) = true ∧
    compKSB ⟨106, 872, 0, 0, 0⟩ (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRevDhLeg K_on)) = true ∧
    compKSB ⟨1096, 12772, 0, 0, 20000⟩ (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRevSessLeg K_on)) = true ∧
    compKSB ⟨216, 3472, 0, 2, 2000⟩ (shcrLiftLegArmK S (P := B 32) .v0
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRegKeyLeg) = true ∧
    compKSB ⟨296, 3072, 0, 0, 4000⟩ (shcrLiftLegArmK S (P := .prod .nat .nat)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finPairToNatE S.N_id S.N_recv .v0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRevSpkLeg K_on)) = true :=
  ⟨by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_aop_finVal_v0]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_aop_finVal_v0]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_finPairToNatE]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_finTripleToNatE]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_finSidToNatExpr]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_unit]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_finSidToNatExpr]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_v0]; kl_rfl,
   by rw [compKSB, compKS_shcrLiftLegArmK, exprKS_finPairToNatE]; kl_rfl⟩

private theorem compKSB_wrapInl {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrimIface Γ a} {B B' : KStats}
    (hc : compKSB B c = true) (hB : (KStats.bind B ⟨3, 22, 0, 0, 0⟩).Le B') :
    compKSB B' (.bind c (.ret (@Expr.inl _ _ _ a b .v0))) = true :=
  compKSB_mono hB (compKSB_bind hc rfl)

theorem shcrKH_handlePre_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨19000, 335000, 55, 172, 685000⟩ (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := by
  show compKSB _ (shcrKindHandlePreCH true S _ _) = true
  unfold shcrKindHandlePreCH; dsimp only [↓reduceIte]
  have h := shcrKH_sharedArms_ksb S (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.keyIndCoreFuels S b).M_on
  refine compKSB_mono (B := KStats.dispatch14
    ⟨230, 3100, 1, 1, 4000⟩ ⟨250, 2600, 0, 0, 2000⟩ ⟨1020, 22000, 19, 11, 81000⟩
    ⟨260, 3600, 1, 1, 8000⟩ ⟨3310, 71800, 8, 50, 120000⟩ ⟨3310, 71800, 8, 50, 120000⟩
    ⟨3140, 55600, 6, 28, 147000⟩ ⟨2980, 53100, 6, 27, 145000⟩ ⟨1420, 16400, 0, 0, 20000⟩
    ⟨1260, 12800, 3, 0, 12000⟩ ⟨110, 900, 0, 0, 0⟩ ⟨1100, 12800, 0, 0, 20000⟩
    ⟨220, 3500, 0, 2, 2000⟩ ⟨300, 3100, 0, 0, 4000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  exact compKSB_dispatchKeyIndQ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (compKSB_wrapInl h.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (by rw [compKSB, compKS_shcrInitArmPreKH]; decide)
    (by rw [compKSB, compKS_shcrInitArmPreKH]; decide)
    (compKSB_wrapInl (B := ⟨3081, 51510, 6, 23, 144596⟩) (by rw [compKSB, compKS_shcrAccArmPostKH]; decide)
      ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl (B := ⟨2917, 49007, 6, 22, 142642⟩) (by rw [compKSB, compKS_shcrAccArmPostKH]; decide)
      ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.2.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl (B := ⟨1243, 12612, 3, 0, 11724⟩) (by rw [compKSB, compKS_shcrRoArmK]; decide)
      ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.2.2.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.2.2.2.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.2.2.2.2.2.1 ⟨by decide, by decide, by decide, by decide, by decide⟩)
    (compKSB_wrapInl h.2.2.2.2.2.2.2.2 ⟨by decide, by decide, by decide, by decide, by decide⟩)

theorem shcrKH_chDone_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨25, 100, 0, 0, 0⟩ (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true := by kb_rfl

theorem shcrKH_resume_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨2300, 37500, 10, 20, 75000⟩ (shcrKeyInd1KeyKindAtomicProgH S b).resume = true := by
  show compKSB _ (shcr1KeyKindResumeCH S b) = true
  unfold shcr1KeyKindResumeCH shcrKindResumeCH; dsimp only
  rw [compKSB, compKS_bind_eq, compKS_runAt3, compKS_mapComp_tlPrimKeyInd,
    compKS_bind_eq, compKS_roShadowQueryC, compKS_bind_eq, compKS_runAt6, compKS_mapComp_tlPrimKeyInd]
  simp only [compKS_ret_eq, exprKS_shcrRoListAtomicE, exprKS_pair, exprKS_fst, exprKS_snd,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, exprKS_op,
    exprKS_v0, exprKS_v1, exprKS_v2, exprKS_v3, exprKS_v4]
  kl_rfl

theorem shcrKH_handlePost_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨18000, 304000, 55, 146, 641000⟩ (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := by
  show compKSB _ (shcrKindHandlePostCH true S _ _) = true
  unfold shcrKindHandlePostCH; dsimp only [↓reduceIte]
  have h := shcrKH_sharedArms_ksb S (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.keyIndCoreFuels S b).M_on
  refine compKSB_mono (B := KStats.dispatch14
    ⟨230, 3100, 1, 1, 4000⟩ ⟨250, 2600, 0, 0, 2000⟩ ⟨1020, 22000, 19, 11, 81000⟩
    ⟨260, 3600, 1, 1, 8000⟩ ⟨2800, 56800, 8, 37, 98000⟩ ⟨2800, 56800, 8, 37, 98000⟩
    ⟨3140, 55600, 6, 28, 147000⟩ ⟨2980, 53100, 6, 27, 145000⟩ ⟨1420, 16400, 0, 0, 20000⟩
    ⟨1260, 12800, 3, 0, 12000⟩ ⟨110, 900, 0, 0, 0⟩ ⟨1100, 12800, 0, 0, 20000⟩
    ⟨220, 3500, 0, 2, 2000⟩ ⟨300, 3100, 0, 0, 4000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  exact compKSB_dispatchKeyIndQ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.1)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.1)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.1)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.2.1)
    (by rw [compKSB, compKS_shcrInitArmPostKH]; decide)
    (by rw [compKSB, compKS_shcrInitArmPostKH]; decide)
    (by rw [compKSB, compKS_shcrAccArmPostKH]; decide)
    (by rw [compKSB, compKS_shcrAccArmPostKH]; decide)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.2.2.1)
    (by rw [compKSB, compKS_shcrRoArmK]; decide)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.2.2.2.1)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.2.2.2.2.1)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.2.2.2.2.2.1)
    (compKSB_mono ⟨by decide, by decide, by decide, by decide, by decide⟩ h.2.2.2.2.2.2.2.2)

theorem shcrKH_finish_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨120, 2000, 0, 2, 8000⟩ (shcrKeyInd1KeyKindAtomicProgH S b).finish = true := by kb_rfl

/-! ## 5. Concrete per-phase `compLen` & `compReq` bounds for `canonKi*` -/

section CanonPhaseLayout

private theorem canon_phase_len_req {ι₀ ιT ιW : Type} {T₀ : OracleSpec ι₀} {T : OracleSpec ιT}
    {Wspec : OracleSpec ιW} [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {I₀ : Iface pqAtomicSig T₀} {I : Iface pqAtomicSig T} {B : PqIfaceAnsBridge I Wspec}
    {w cap : Nat} (hw : 64 ≤ w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I₀ Γ t} {c' : Comp pqAtomicOps I Γ t} {K : KStats} {L R : Nat}
    (hc : compKSB K c = true)
    (hCan : compNodes c' ≤ compNodes c + 12 * compQueries c ∧
      pqTightCompLen c' ≤ pqTightCompLen c + 203 * compQueries c ∧ compQueries c' = compQueries c)
    (hL : K.len + 623 * K.qrys ≤ L := by decide) (hR : 7 * (K.nodes + 12 * K.qrys) ≤ R := by decide) :
    compLen (pqEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampC f c') ≤ L ∧
      compReq (pqEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) (reSampC f c') ≤ R := by
  obtain ⟨_, _, _, _, _⟩ := compKS_bounds_of_ksb hc; obtain ⟨_, _, _⟩ := hCan
  have hl := compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr (reSampC f c')
  have hr := compReq_pqECNatReSamp_le_nodes (cap := cap) hw f hI Sr (reSampC f c')
  rw [pqTightCompLen_reSampC, compQueries_reSampC] at hl; rw [compNodes_reSampC] at hr
  exact ⟨by omega, by omega⟩

private theorem sigDdh_phase_le {w cap : Nat} (hw : 64 ≤ w) {Γ t}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) {K : KStats} {L R : Nat}
    (hc : compKSB K c = true) (hL : K.len + 623 * K.qrys ≤ L := by decide)
    (hR : 7 * (K.nodes + 12 * K.qrys) ≤ R := by decide) :
    let EC := pqECNatAuthSigDdh w (by omega) cap
    let c' := reSampC (pqBaseSampFn w (by omega)) (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c))
    compLen (pqEMF w) EC c' ≤ L ∧ compReq (pqEMF w) EC c' ≤ R := by
  intro EC c'; let b := canonKiSigDdh_bounds tightWidths c
  exact canon_phase_len_req (cap := cap) hw (pqBaseSampFn w (by omega)) rfl
    (pqAuthSigDdhQuerySer (by omega)) hc ⟨b.1, b.2.1, b.2.2.2.1⟩ hL hR

private theorem prim_phase_le {w cap : Nat} (hw : 64 ≤ w) {Γ t}
    (c : Comp pqAtomicOps pqPrimIface Γ t) {K : KStats} {L R : Nat}
    (hc : compKSB K c = true) (hL : K.len + 623 * K.qrys ≤ L := by decide)
    (hR : 7 * (K.nodes + 12 * K.qrys) ≤ R := by decide) :
    let EC := pqECNatAuthPrim w (by omega) cap
    let c' := reSampC (pqBaseSampFn w (by omega)) (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    compLen (pqEMF w) EC c' ≤ L ∧ compReq (pqEMF w) EC c' ≤ R := by
  intro EC c'; let b := canonKiPrim_bounds tightWidths c
  exact canon_phase_len_req (cap := cap) hw (pqBaseSampFn w (by omega)) rfl
    (pqAuthPrimQuerySer (by omega)) hc ⟨b.1, b.2.1, b.2.2.2.1⟩ hL hR

theorem canonKiSig_phase_bounds (S : Setup) (b : QueryBudget) {w cap : Nat} (hw : 64 ≤ w) :
    let EC := pqECNatAuthSigDdh w (by omega) cap
    let R := canonKiSigR S b w (by omega)
    compLen (pqEMF w) EC R.init ≤ 2800 ∧ compReq (pqEMF w) EC R.init ≤ 1500 ∧
      compLen (pqEMF w) EC R.handle ≤ 610000 ∧ compReq (pqEMF w) EC R.handle ≤ 181000 ∧
      compLen (pqEMF w) EC R.finish ≤ 500 ∧ compReq (pqEMF w) EC R.finish ≤ 350 :=
  let ⟨lI, rI⟩ := sigDdh_phase_le (cap := cap) hw _ (compKSB_clampPhase1 (sigH_init_ksb S b))
  let ⟨lS, rS⟩ := sigDdh_phase_le (cap := cap) hw _ (sigH_handle_ksb S b)
  let ⟨lF, rF⟩ := sigDdh_phase_le (cap := cap) hw _ (sigH_finish_ksb S b)
  ⟨lI, rI, lS, rS, lF, rF⟩

theorem canonKiGdh_phase_bounds (S : Setup) (b : QueryBudget) {w cap : Nat} (hw : 64 ≤ w) :
    let EC := pqECNatAuthSigDdh w (by omega) cap
    let R := canonKiGdhR S b w (by omega)
    compLen (pqEMF w) EC R.init ≤ 10500 ∧ compReq (pqEMF w) EC R.init ≤ 14000 ∧
      compLen (pqEMF w) EC R.handle ≤ 610000 ∧ compReq (pqEMF w) EC R.handle ≤ 181000 ∧
      compLen (pqEMF w) EC R.finish ≤ 20000 ∧ compReq (pqEMF w) EC R.finish ≤ 4500 :=
  let ⟨lI, rI⟩ := sigDdh_phase_le (cap := cap) hw _ (compKSB_clampPhase1 (gdhH_init_ksb S b))
  let ⟨lS, rS⟩ := sigDdh_phase_le (cap := cap) hw _ (gdhH_handle_ksb S b)
  let ⟨lF, rF⟩ := sigDdh_phase_le (cap := cap) hw _ (gdhH_finish_ksb S b)
  ⟨lI, rI, lS, rS, lF, rF⟩

theorem canonKiShcrH_phase_bounds (S : Setup) (b : QueryBudget) {w cap : Nat} (hw : 64 ≤ w) :
    let EC := pqECNatAuthPrim w (by omega) cap
    let R := canonKiShcrHR2 S b w (by omega)
    compLen (pqEMF w) EC R.init ≤ 2500 ∧ compReq (pqEMF w) EC R.init ≤ 1500 ∧
      compLen (pqEMF w) EC R.handlePre ≤ 445000 ∧ compReq (pqEMF w) EC R.handlePre ≤ 150000 ∧
      compLen (pqEMF w) EC R.chDone ≤ 100 ∧ compReq (pqEMF w) EC R.chDone ≤ 200 ∧
      compLen (pqEMF w) EC R.resume ≤ 52000 ∧ compReq (pqEMF w) EC R.resume ≤ 18000 ∧
      compLen (pqEMF w) EC R.handlePost ≤ 396000 ∧ compReq (pqEMF w) EC R.handlePost ≤ 140000 ∧
      compLen (pqEMF w) EC R.finish ≤ 4000 ∧ compReq (pqEMF w) EC R.finish ≤ 1200 :=
  let ⟨l1, r1⟩ := prim_phase_le (cap := cap) hw _ (compKSB_clampPhase1 (shcrK_init_ksb S b))
  let ⟨l2, r2⟩ := prim_phase_le (cap := cap) hw _ (shcrKH_handlePre_ksb S b)
  let ⟨l3, r3⟩ := prim_phase_le (cap := cap) hw _ (shcrKH_chDone_ksb S b)
  let ⟨l4, r4⟩ := prim_phase_le (cap := cap) hw _ (compKSB_clampPhase3 (shcrKH_resume_ksb S b))
  let ⟨l5, r5⟩ := prim_phase_le (cap := cap) hw _ (shcrKH_handlePost_ksb S b)
  let ⟨l6, r6⟩ := prim_phase_le (cap := cap) hw _ (compKSB_clampPhase3 (shcrKH_finish_ksb S b))
  ⟨l1, r1, l2, r2, l3, r3, l4, r4, l5, r5, l6, r6⟩

end CanonPhaseLayout

/-! ## 6. Sharp `compLitW` & two-threshold `pqECNatReSamp` `GenW` shift -/

section NatDescShift

theorem exprLitW_le_two_size_nodes {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : exprLitW e ≤ 2 * e.size + 2 * exprNodes e := by
  induction e <;> simp only [exprLitW, Expr.size, exprNodes] <;> omega

theorem compLitW_le_two_size_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW c ≤ 2 * c.size + 2 * compNodes c := by
  induction c with
  | ret e | sample _ e | query _ e =>
    have := exprLitW_le_two_size_nodes e; simp only [compLitW, Comp.size, compNodes]; omega
  | bind _ _ ihc ihk => simp only [compLitW, Comp.size, compNodes]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := exprLitW_le_two_size_nodes b; simp only [compLitW, Comp.size, compNodes]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := exprLitW_le_two_size_nodes e; simp only [compLitW, Comp.size, compNodes]; omega
  | consumeFirstM _ l _ mk ih | foldM _ l mk _ ih =>
    have := exprLitW_le_two_size_nodes l; have := exprLitW_le_two_size_nodes mk
    simp only [compLitW, Comp.size, compNodes]; omega

theorem genW_pqNatQuery_shift {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {N₀ N w cap : Nat} (hw : 0 < w)
    (hN₀ : 15 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N) (hcap : cap ≤ N)
    (Sr : PqIfaceQuerySer B w) (g : I.Tag) {gE : Gen} {lE rE La : Nat}
    (hE : GenW N₀ gE lE rE La) :
    GenW N₀ (codePrim gE lE ((Sr.nativeQueryCode hw cap).gQ g))
      (lE + (Sr.nativeQueryCode hw cap).lQ g + 6)
      (max 3 (max (rE + 1) ((Sr.nativeQueryCode hw cap).rQ g + 2)))
      (La + 5 * natFieldBits N) :=
  AutoCompileMiscPqTight.genW_pqNatQuery_shift_core hw hN₀ hwN₀ hNN hcap Sr g hE

@[expose] def pqOpW1954 (_ : _root_.ReductionDsl.AtomicPureOp) : Nat := 1954

section NatDescCore

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

local notation "ECN(" w "," f "," hI "," Sr "," cap ")" => pqECNatReSamp w (by omega) f hI Sr cap

theorem compileComp_pqECNat_genW_shift {N₀ N w cap : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      GenW N₀ (compileComp w (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compLitW cm + compOpW pqOpW1954 cm +
          compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)) :=
  AutoCompileMiscPqTight.compileComp_asmExtCodeC_atomicSmp_genW (pqEMF w) pqOpW1954 hw (by omega)
    hN₀ hwN₀ hNN hwc (pqEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) f hI
    ((querySerReSamp Sr f).nativeQueryCode (by omega) cap)
    (fun g _ _ _ _ hE => genW_pqNatQuery_shift (by omega) (by omega) hwN₀ hNN hcap
      (querySerReSamp Sr f) g hE)

structure NatPhaseOK (N₀ cP Wpc dstMax : Nat) (pc : PhaseCode) : Prop where
  len_le  : pc.pre.length + pc.suf.length ≤ cP
  wide_le : wideSum N₀ pc.pre + wideSum N₀ pc.suf ≤ Wpc
  offs_le : ∀ k ∈ pc.offs, k ≤ N₀
  dst_le  : pc.dst ≤ dstMax

theorem compilePhase_pqECNat_bits_shift {N₀ N w cap cP Wpc dstMax : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    {pc : PhaseCode} (hpc : NatPhaseOK N₀ cP Wpc dstMax pc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hd : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm ≤ N₀)
    (hl : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm ≤ N₀) :
    ramProgramBits (compilePhase w (pqEMF w) (ECN(w, f, hI, Sr, cap)) pc cm) ≤
      12 + natFieldBits (N₀ + cP + 1) +
        (cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm + 1) * (44 + natFieldBits N₀) +
        Wpc + compLitW cm + compOpW pqOpW1954 cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
  have := AutoCompileMiscPqTight.compilePhase_bits_of_genW (pqEMF w) (ECN(w, f, hI, Sr, cap)) pc cm
    (by omega) hpc.len_le hpc.wide_le hpc.offs_le (by have := hpc.dst_le; omega)
    (by have := hpc.len_le; omega) (compileComp_pqECNat_genW_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr cm)
  omega

theorem wordCap_bounds_of_w64 {w cap : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) :
    512 ≤ (2 : Nat) ^ 20 ∧ w ≤ 2 ^ 20 ∧ 2 ^ 20 ≤ wordCap w ∧ cap ≤ wordCap w ∧
      natFieldBits (wordCap w) ≤ 386 := by
  have hpow : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h20 : (2 : Nat) ^ 20 + 1 ≤ 2 ^ 64 := by norm_num
  have hlt : wordCap w < 2 ^ w := by unfold wordCap; omega
  have hc : cap ≤ wordCap w := by unfold Fits wordCap at *; omega
  exact ⟨by decide, by omega, by unfold wordCap; omega, hc, natFieldBits_le_386_of_lt_w192 hlt hw192⟩

private theorem mkPhaseBits20 {w cap cP Wpc dstMax : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hcP : cP ≤ 12000) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    {pc : PhaseCode} (hpc : NatPhaseOK (2 ^ 20) cP Wpc dstMax pc)
    {Γ t} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hd : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm ≤ 2 ^ 20)
    (hl : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm ≤ 2 ^ 20) :
    ramProgramBits (compilePhase w (pqEMF w) (ECN(w, f, hI, Sr, cap)) pc cm) ≤
      (12 + 44 + (cP + 1) * 88) + Wpc + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm * 88 +
        compLitW cm + compOpW pqOpW1954 cm + compSamps cm * (47 * 386) + compQueries cm * (5 * 386) := by
  obtain ⟨hN₀, hwN₀, hNN, hcW, hnfbN⟩ := wordCap_bounds_of_w64 hw hw192 hcap
  have b := compilePhase_pqECNat_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcW f hI Sr hpc cm hd hl
  have hn1 : natFieldBits (2 ^ 20 + cP + 1) ≤ 44 := natFieldBits_le_of_lt_two_pow (k := 21) (by omega)
  have hn0 : 44 + natFieldBits (2 ^ 20) ≤ 88 := by have := natFieldBits_two_pow_20_le; omega
  have := Nat.mul_le_mul_left (cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm + 1) hn0
  have := Nat.mul_le_mul_left (compSamps cm) (Nat.mul_le_mul_left 47 hnfbN)
  have := Nat.mul_le_mul_left (compQueries cm) (Nat.mul_le_mul_left 5 hnfbN)
  have : (cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm + 1) * 88 =
    (cP + 1) * 88 + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm * 88 := by ring
  omega

private theorem add_phase_bound {pA pB H1 H2 WA WB LA LB LitA LitB OA OB SA SB QA QB : Nat}
    (hA : pA ≤ H1 + WA + LA * 88 + LitA + OA + SA * (47 * 386) + QA * (5 * 386))
    (hB : pB ≤ H2 + WB + LB * 88 + LitB + OB + SB * (47 * 386) + QB * (5 * 386)) :
    pA + pB ≤ (H1 + H2) + (WA + WB) + (LA + LB) * 88 + (LitA + LitB) + (OA + OB) +
      (SA + SB) * (47 * 386) + (QA + QB) * (5 * 386) := by
  have : LA * 88 + LB * 88 = (LA + LB) * 88 ∧ SA * (47 * 386) + SB * (47 * 386) = (SA + SB) * (47 * 386) ∧
      QA * (5 * 386) + QB * (5 * 386) = (QA + QB) * (5 * 386) := ⟨by ring, by ring, by ring⟩
  omega

theorem compileRedB_pqECNat_descBits_le {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (B_mult : Nat) {w cap cP WpcI WpcS WpcF dstMax : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcP : cP ≤ 12000)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out) (rc : RedCode) (ks : List Nat)
    (hpcI : NatPhaseOK (2 ^ 20) cP WpcI dstMax rc.init) (hpcS : NatPhaseOK (2 ^ 20) cP WpcS dstMax rc.step)
    (hpcF : NatPhaseOK (2 ^ 20) cP WpcF dstMax rc.fin)
    (hdI : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.init ≤ 2 ^ 20)
    (hdS : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.handle ≤ 2 ^ 20)
    (hdF : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.finish ≤ 2 ^ 20)
    (hlI : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.init ≤ 2 ^ 20)
    (hlS : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.handle ≤ 2 ^ 20)
    (hlF : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.finish ≤ 2 ^ 20) :
    let EC := ECN(w, f, hI, Sr, cap)
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤
      3 * (12 + 44 + (cP + 1) * 88) + (WpcI + WpcS + WpcF) +
        (compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle + compLen (pqEMF w) EC R.finish) * 88 +
        (compLitW R.init + compLitW R.handle + compLitW R.finish) +
        (compOpW pqOpW1954 R.init + compOpW pqOpW1954 R.handle + compOpW pqOpW1954 R.finish) +
        redSamps1 R * (47 * 386) + redQueries1 R * (5 * 386) := by
  intro EC
  have h13 := add_phase_bound
    (add_phase_bound (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcI R.init hdI hlI)
      (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcS R.handle hdS hlS))
    (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcF R.finish hdF hlF)
  rw [show (12 + 44 + (cP + 1) * 88) + (12 + 44 + (cP + 1) * 88) + (12 + 44 + (cP + 1) * 88) =
    3 * (12 + 44 + (cP + 1) * 88) by omega] at h13; exact h13

theorem compileRed2B_pqECNat_descBits_le {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (B_mult : Nat)
    {w cap cP WpcI WpcP WpcC WpcR WpcO WpcF dstMax : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcP : cP ≤ 12000)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hpcI : NatPhaseOK (2 ^ 20) cP WpcI dstMax rc.init) (hpcP : NatPhaseOK (2 ^ 20) cP WpcP dstMax rc.pre)
    (hpcC : NatPhaseOK (2 ^ 20) cP WpcC dstMax rc.cd) (hpcR : NatPhaseOK (2 ^ 20) cP WpcR dstMax rc.res)
    (hpcO : NatPhaseOK (2 ^ 20) cP WpcO dstMax rc.post) (hpcF : NatPhaseOK (2 ^ 20) cP WpcF dstMax rc.fin)
    (hdI : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.init ≤ 2 ^ 20)
    (hdP : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.handlePre ≤ 2 ^ 20)
    (hdC : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.chDone ≤ 2 ^ 20)
    (hdR : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.resume ≤ 2 ^ 20)
    (hdO : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.handlePost ≤ 2 ^ 20)
    (hdF : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.finish ≤ 2 ^ 20)
    (hlI : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.init ≤ 2 ^ 20)
    (hlP : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.handlePre ≤ 2 ^ 20)
    (hlC : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.chDone ≤ 2 ^ 20)
    (hlR : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.resume ≤ 2 ^ 20)
    (hlO : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.handlePost ≤ 2 ^ 20)
    (hlF : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) R.finish ≤ 2 ^ 20) :
    let EC := ECN(w, f, hI, Sr, cap)
    (withKindFuels2 (compileRed2B B_mult w (pqEMF w) EC R rc) ksPre ksPost).descBits ≤
      6 * (12 + 44 + (cP + 1) * 88) + (WpcI + WpcP + WpcC + WpcR + WpcO + WpcF) +
        (compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handlePre + compLen (pqEMF w) EC R.chDone +
          compLen (pqEMF w) EC R.resume + compLen (pqEMF w) EC R.handlePost + compLen (pqEMF w) EC R.finish) * 88 +
        (compLitW R.init + compLitW R.handlePre + compLitW R.chDone +
          compLitW R.resume + compLitW R.handlePost + compLitW R.finish) +
        (compOpW pqOpW1954 R.init + compOpW pqOpW1954 R.handlePre + compOpW pqOpW1954 R.chDone +
          compOpW pqOpW1954 R.resume + compOpW pqOpW1954 R.handlePost + compOpW pqOpW1954 R.finish) +
        redSamps2 R * (47 * 386) + redQueries2 R * (5 * 386) := by
  intro EC
  have h16 := add_phase_bound (add_phase_bound (add_phase_bound (add_phase_bound
    (add_phase_bound (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcI R.init hdI hlI)
      (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcP R.handlePre hdP hlP))
    (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcC R.chDone hdC hlC))
    (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcR R.resume hdR hlR))
    (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcO R.handlePost hdO hlO))
    (mkPhaseBits20 hw hw192 hcap hcP f hI Sr hpcF R.finish hdF hlF)
  rw [show (12 + 44 + (cP + 1) * 88) + (12 + 44 + (cP + 1) * 88) + (12 + 44 + (cP + 1) * 88) +
    (12 + 44 + (cP + 1) * 88) + (12 + 44 + (cP + 1) * 88) + (12 + 44 + (cP + 1) * 88) =
    6 * (12 + 44 + (cP + 1) * 88) by omega] at h16; exact h16

end NatDescCore

end NatDescShift

/-! ## 7. Native `PqPhaseCodec` (`natRC2`) Bundle for Hoisted `canonKiShcrHR2` -/

@[expose] def canonKiShcrHNatRC2 (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (cap FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : Nat)
    (dst : Nat := 3) : RedCode2 :=
  natRC2 (by omega) (pqEMF w) (pqECNatAuthPrim w (by omega) cap) (canonKiShcrHR2 S b w (by omega))
    FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    (pbPairLay 1568 3168) (layW_pbPair (by omega) 1568 3168) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [true]) (pbSer w 1568 [true])
    boolLay (layW_bool w) (pbSer w 1568 [])
    (pbPairLay 32 1568) (layW_pbPair (by omega) 32 1568) (keyIndRSer w [])
    (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair (by omega) 32 1568))
    (pbSer w 1568 []) dst

end Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd
