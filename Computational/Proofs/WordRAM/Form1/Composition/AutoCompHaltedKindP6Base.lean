/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`HaltedKindRedCodeResidualWide`, `compTwoOpsInst` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`haltedPureKindRedSat`, `redsHalted` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`kindNatRC`, `CompXB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
-- proof-setup: allow-public-import (`KSuppNF`, `lowerKindC` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
-- proof-setup: allow-public-import (`KindInitDesSerOK`, `KindFinDesSerOKG`, `KindStepShp` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
-- proof-setup: allow-public-import (`rOrig` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
-- proof-setup: allow-public-import (`NatWidthOK` in exported `kindNatWidthOK_*` signatures)
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec
-- proof-setup: allow-public-import (`RAMWordWindow` in exported signatures)
public import Computational.Specifications.MainSecurity.OracleWordRAM
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Consolidated P6 Base DesSer, Init/Fin, Heap Ceilings, & StepShp Support (`AutoCompHaltedKindP6Base`)

Untrusted, proofs only (`std3`). Consolidated internal P6 closure support.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base

open scoped BigOperators
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted
  redsHalted_kindRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (e2eFreshScanInnerFactor
  e2ePerStepWeightedFactor)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy emptyDrvStateAtomicE
  finishKindClampedE initKindC sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (haltedKindStepCost kindHandleHalted_cost_le
  kindRedHalted kindRedHalted_totalCost_le_leaf)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped mkKindSubprogramsHaltedClamped_endpointCost_le
  mkKindSubprogramsHaltedClamped_stepCost_le)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.CompileSim (dsl_phase_cost_le_totalCost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax fits_mono)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (compInit_dsInit
  withCodecSat_totalCost)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (five12_le_sessionIOBound
  gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC kindXI)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindInitDesSerOK KindStepSem KindStepShp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (rOrig)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindQTot kindΔ
  kindΔ_init_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (kindReachShp
  kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
  (haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC lowerKindC_bind lowerKindC_ret
  lowerKindC_sample_pure lowerKindE_pure pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (p6SmStep_stepC_eq)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpPost)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (chArmShp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (finRetE_shp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (armShpIn_of_stepArmPre
  stepShpPre_of_reach trackE_shp_step)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (inlRetE_sat)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (recvTailShp_full)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (trArmShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps
  stepGenC_KSuppNF_of_arms)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compFinish_dsFin_flex
  compNatFB compNatHB compNatRC_pccaps_193 compNatTDF compNatTDI compNatTSF compNatTSI compNatTSS
  compNat_inOK compNat_layoutOK_kind compNat_sR_fits_w two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag hwPos pureKindRedOf_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF
  compFullEMF_extOKOn_cap exprUnInl_cost)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd_cons envTl_cons)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit
  e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs kindWire modelRAMTime modelRAMTimeByKind)
open _root_.MainSecurity (BitCodec Fits RAMMacros RAMWidthOK RAMWordWindow nativeWire ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicPureOps atomicSig keyIndQdec
  keyIndQT)
open _root_.SignalPqxdh (QueryBudget Setup)

section S_InitFinQueriesAndXB

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] [BitCodec Pt] in
private theorem exprExtra_pureifyExpr_zero {MP' : ModelPrimArgs ℓ Pt}
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode (atomicPureOps ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP'.P MP'.sp.C MP'.sp.K MP'.sp.decT MP'.sp.encT) Γ t)
    (h : ExprOps IsPureE2EOp e) (h0 : ExprOps (fun _ => False) e) (ρ : Env Γ) :
    exprExtra E (pureifyExpr e h) ρ = 0 :=
  (exprExtra_eq_exprWork E _ ρ).trans
    (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ h h0))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem sampX_le_six (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (s : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).smp.Samp) (x) :
    (concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qc).sampX s x ≤ 6 := by
  change (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).XS s x + 6 ≤ 6
  have h0 : (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).XS s x = 0 := by
    unfold compKindSampCode
    exact Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS
      (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (hwPos hWin))
      rfl s x
  rw [h0]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Static `wtW`-queries of `Rk.init` are zero (hence `≤ M * rOrig.init.cost`). -/
theorem Rk_init_queries_wtW_le {MP' : ModelPrimArgs ℓ Pt} {qDR qInst : ℕ}
    (wtW : (compKindIface S ℓ Pt MP' w (hwPos hWin)).Tag → ℕ) (M : ℕ) :
    (haltedPureKindRedSat S ℓ MP' qep w hWin b qStart qDR qInst).init.queries wtW (fun _ => 0) ≤
      M * (rOrig S ℓ MP' qep b qStart qDR qInst).init.cost := by
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP' qep w hWin b qStart qDR qInst
  have h0 : (haltedPureKindRedSat S ℓ MP' qep w hWin b qStart qDR qInst).init.queries wtW
      (fun _ => 0) = 0 := by
    rw [hI]
    change (lowerKindC S ℓ MP' w (hwPos hWin)
      (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))).queries wtW _ = 0
    rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
      lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
      lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
      lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
    rfl
  rw [h0]; exact Nat.zero_le _

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Static `wtW`-queries of `Rk.finish` are zero (hence `≤ M * rOrig.finish.cost`). -/
theorem Rk_finish_queries_wtW_le {MP' : ModelPrimArgs ℓ Pt} {qDR qInst : ℕ}
    (wtW : (compKindIface S ℓ Pt MP' w (hwPos hWin)).Tag → ℕ) (M : ℕ) :
    (haltedPureKindRedSat S ℓ MP' qep w hWin b qStart qDR qInst).finish.queries wtW (fun _ => 0) ≤
      M * (rOrig S ℓ MP' qep b qStart qDR qInst).finish.cost := by
  obtain ⟨-, -, hF⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP' qep w hWin b qStart qDR qInst
  have hno := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := MP'.P) (C := MP'.sp.C)
    (K := MP'.sp.K) (decT := MP'.sp.decT) (encT := MP'.sp.encT) S (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP'.P) (C := MP'.sp.C)
        (K := MP'.sp.K) (decT := MP'.sp.decT) (encT := MP'.sp.encT)
        (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) _ hno
  have h0 : (haltedPureKindRedSat S ℓ MP' qep w hWin b qStart qDR qInst).finish.queries wtW
      (fun _ => 0) = 0 := by
    rw [hF]
    change (lowerKindC S ℓ MP' w (hwPos hWin)
      (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP'.P) (C := MP'.sp.C)
        (K := MP'.sp.K) (decT := MP'.sp.decT) (encT := MP'.sp.encT) (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))).queries
      wtW (fun _ => 0) = 0
    rw [lowerKindC_ret, lowerKindE_pure _ _ _ _ _ _ hpure]
    rfl
  rw [h0]; exact Nat.zero_le _

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (1)**: init extra cost `XI := fun _ => 6 ≤ kindXI`. -/
theorem kindNatRC_xb_init :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    ∃ XI, CompXB qcs.A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax := by
  intro qDR qInst Rk E EC rc
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart qDR qInst
  refine ⟨fun _ => 6, ?_, by change 6 ≤ kindXI; unfold kindXI; decide⟩
  change CompXB qcs.A E EC
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst).init _
  rw [hI]
  change CompXB qcs.A E EC (lowerKindC S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))) _
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  refine .bind _ _ (fun _ => 6) (fun _ => 0) _
    (.bind _ _ (fun _ => 6) (fun _ => 0) _ (.sample _ _ _ fun ρ => ?_)
      (.ret _ _ fun ρ => ?_) fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero 6)⟩)
    (.ret _ _ fun ρ => ?_) fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero 6)⟩
  · exact (Nat.add_le_add (exprExtra_pureifyExpr_zero ℓ (MP' := mpArgsOfBundle MP) E (Γ := [.unit])
      .unit (by simp [ExprOps]) (by simp [ExprOps]) ρ).le
      (sampX_le_six S ℓ MP w hWin qcs.qc _ _)).trans (Nat.le_of_eq (Nat.zero_add 6))
  · exact (exprExtra_pureifyExpr_zero ℓ E _ _ (by simp [ExprOps, emptyDrvStateAtomicE]) ρ).le
  · exact (exprExtra_pureifyExpr_zero ℓ E _ _ (by simp [ExprOps]) ρ).le

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (2), strong form**: finish extra cost `XF0 := fun _ => 0`, below `rc.fin.xMax`
everywhere. -/
theorem kindNatRC_xb_finish_all :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    ∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧ ∀ ρ, XF0 ρ ≤ rc.fin.xMax := by
  intro qDR qInst Rk E EC rc
  obtain ⟨-, -, hF⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart qDR qInst
  have h0 := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
    (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
    (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT) S
    (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
        (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
        (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
        (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono
      (fun _ hf => hf.elim) _ h0
  refine ⟨fun _ => 0, ?_, fun _ => Nat.zero_le _⟩
  change CompXB qcs.A E EC
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst).finish _
  rw [hF]
  change CompXB qcs.A E EC (lowerKindC S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
      (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
      (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
      (onlineClampedBudget b) qStart
      (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) _
  rw [lowerKindC_ret, lowerKindE_pure _ _ _ _ _ _ hpure]
  exact .ret _ _ fun ρ => (exprExtra_pureifyExpr_zero ℓ E _ hpure h0 ρ).le

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (2)**, in the exact `phases_sim` shape (any `InvN`, `Reach`). -/
theorem kindNatRC_xb_finish {α : Type}
    (InvN : ℕ → α →
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop)
    (Reach : ℕ →
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    ∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧
      ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax := by
  intro qDR qInst qTot Rk E EC rc
  obtain ⟨XF0, hXB, hle⟩ := kindNatRC_xb_finish_all S ℓ MP qep w n hWin b qStart qs twoOps qcs
  exact ⟨XF0, hXB, fun _ _ _ _ _ _ _ => hle _⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (3)**: `compReq ≤ room` for all three phases (definitional for `compNatRC`). -/
theorem kindNatRC_compReq_room :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    compReq E EC Rk.init ≤ rc.init.room ∧
      compReq E EC Rk.handle ≤ rc.step.room ∧
      compReq E EC Rk.finish ≤ rc.fin.room := by
  intro qDR qInst Rk E EC rc
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp only [rc, kindNatRC, Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compNatRC,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compInitPC,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compHandlePC,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compFinishPC,
      Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC,
      Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC] <;>
    exact le_rfl

end S_InitFinQueriesAndXB

/-- The `.roQuery` side condition `18 * ℓ + 2 ^ 28 ≤ sessionIOBound ℓ qep n`. -/
theorem eighteen_ell_add_28_le_sessionIOBound (ℓ qep n : ℕ) :
    18 * ℓ + 2 ^ 28 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

section S_InitFinDesSer

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
private theorem e2eFactors_mono_qTotal_local
    {b₁ b₂ : QueryBudget} (hb : b₁.q_total ≤ b₂.q_total) (qInst : ℕ) :
    e2ePerStepWeightedFactor S b₁ qStart qInst qep ℓ ≤
      e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ ∧
    2 ^ 13 * min qStart (min b₁.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b₁ ≤
      2 ^ 13 * min qStart (min b₂.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b₂ := by
  have hmin : ∀ N, min b₁.q_total N ≤ min b₂.q_total N := fun N =>
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hInst : min qStart (min b₁.q_total S.N_send_tot) ≤
      min qStart (min b₂.q_total S.N_send_tot) :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (hmin _)⟩
  have h1 := hmin S.N_id; have h2 := hmin S.N_spk_tot; have h3 := hmin S.N_opk_tot
  have h4 := hmin S.N_send_tot; have h5 := hmin S.N_recv_tot
  refine ⟨by dsimp only [e2ePerStepWeightedFactor]; omega,
    Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) hInst)
      (by dsimp only [e2eFreshScanInnerFactor]; omega)⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
private theorem kindRedHalted_step_and_tot1_le
    {TrackInv : ℕ → KemFailSessionTrack MP.sP.C.F CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sP.C MP.sP.K MP.sP.decT MP.sP.encT TrackInv) :
    let b_on := onlineClampedBudget b
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let R0 := kindRedHalted (mkKindSubprogramsHaltedClamped smStep b_on) b_on qStart qInst qep
    (qTot + 1) * R0.handle.cost ≤ c ∧ R0.totalCost (qTot + 1) ≤ 2 * c := by
  intro b_on qDR qInst qTot c R0
  have hEnd := mkKindSubprogramsHaltedClamped_endpointCost_le smStep b_on qStart qInst qep
  have hStep := mkKindSubprogramsHaltedClamped_stepCost_le smStep b_on qStart qInst qep
  have hHand := kindHandleHalted_cost_le (mkKindSubprogramsHaltedClamped smStep b_on)
    b_on qStart qInst qep
  have hLeaf := kindRedHalted_totalCost_le_leaf (mkKindSubprogramsHaltedClamped smStep b_on)
    b_on qStart qInst qep (qTot + 1)
  set W_on := e2ePerStepWeightedFactor S b_on qStart qInst qep ℓ
  set F_on := 2 ^ 13 * min qStart (min b_on.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b_on
  have hW1_on : 2 ^ 10 * W_on ≤ 2 ^ 10 * (qTot + 1) * W_on := by
    have : 1 * (2 ^ 10 * W_on) ≤ (qTot + 1) * (2 ^ 10 * W_on) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  have hStepMul_on : (qTot + 1) *
      haltedKindStepCost (mkKindSubprogramsHaltedClamped smStep b_on)
        b_on qStart qInst qep ≤ 2 ^ 10 * (qTot + 1) * W_on :=
    (Nat.mul_le_mul_left (qTot + 1) hStep).trans_eq (by ring)
  have hHandMul : (qTot + 1) * R0.handle.cost ≤
      (qTot + 1) * haltedKindStepCost (mkKindSubprogramsHaltedClamped smStep b_on)
        b_on qStart qInst qep :=
    Nat.mul_le_mul_left (qTot + 1) (by dsimp only [R0, kindRedHalted]; omega)
  have hSplit :
      (qTot + 1) * R0.handle.cost ≤ bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ ∧
      R0.totalCost (qTot + 1) ≤ 2 * bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
    have hcEq : bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ =
        2 ^ 11 * (qTot + 1) * W_on + F_on := rfl
    exact ⟨by linarith, by linarith⟩
  have hUnsplit :
      (qTot + 1) * R0.handle.cost ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ ∧
      R0.totalCost (qTot + 1) ≤ 2 * bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
    obtain ⟨hW, hF⟩ := e2eFactors_mono_qTotal_local S ℓ qep qStart
      (onlineClampedBudget_q_total_le b) qInst
    set W := e2ePerStepWeightedFactor S b qStart qInst qep ℓ
    set F := 2 ^ 13 * min qStart (min b.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b
    have hF' : F_on ≤ F := hF
    have hcEq : bhE2ECostBudget S b qStart qDR qInst qep ℓ = 2 ^ 10 * (qTot + 1) * W + F := rfl
    have hWmul : 2 ^ 10 * (qTot + 1) * W_on ≤ 2 ^ 10 * (qTot + 1) * W :=
      Nat.mul_le_mul_left _ hW
    exact ⟨by linarith, by linarith⟩
  have hcMin : c = min (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) := rfl
  rw [hcMin]
  exact ⟨Nat.le_min.mpr ⟨hUnsplit.1, hSplit.1⟩, by omega⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem rk_init_cost_le :
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost ≤ 60 := by
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  have hEq := congrArg Comp.cost hI
  rw [hEq]
  change (lowerKindC S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))).cost ≤ 60
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  simp only [Comp.cost, pureifyExpr, exprUnInl_cost, emptyDrvStateAtomicE, Expr.cost]
  have hsmp : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).smp.sCost
      _root_.ReductionDsl.UniformSamplerTag.bool = 1 := rfl
  rw [hsmp]
  dsimp only [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl, Expr.cost]
  norm_num

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem rk_and_orig_step_fin_costs_le :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    (qTot + 1) * R_orig.handle.cost ≤ c ∧
    (qTot + 1) * Rk.handle.cost ≤ 244 * c ∧
    Rk.finish.cost ≤ 244 * c ∧
    R_orig.finish.cost ≤ c := by
  intro qDR qInst qTot c R_orig Rk
  have h01 : (qTot + 1) * R_orig.handle.cost ≤ c ∧ R_orig.totalCost (qTot + 1) ≤ 2 * c :=
    kindRedHalted_step_and_tot1_le S ℓ MP qep b qStart qs _
  have hRkTot1 : Rk.totalCost (qTot + 1) ≤ 122 * (2 * c) := by
    change (CompGameDesSer.withCodecSat w _).totalCost (qTot + 1) ≤ 122 * (2 * c)
    rw [withCodecSat_totalCost]
    exact pureKindRedOf_totalCost_le S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) R_orig h01.2
  have hdsl1 : Rk.init.cost + (qTot + 1) * Rk.handle.cost + Rk.finish.cost ≤ 244 * c :=
    ((dsl_phase_cost_le_totalCost Rk (qTot + 1)).trans hRkTot1).trans_eq (by ring)
  have hUn : R_orig.init.cost + qTot * R_orig.handle.cost + R_orig.finish.cost ≤ c :=
    (dsl_phase_cost_le_totalCost R_orig qTot).trans
      (redsHalted_kindRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
        MP.sP.decT MP.sP.encT b qStart qs)
  exact ⟨h01.1, ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hdsl1,
    (Nat.le_add_left _ _).trans hdsl1, (Nat.le_add_left _ _).trans hUn⟩

private theorem kind_heap_ceiling_arith_lt
    (w nIO ℓ qTot c iCost hCost fCost origH origF : ℕ)
    (hw192 : w ≤ 192) (hn28 : 276824064 ≤ nIO) (hℓ28 : 18 * ℓ + 268435456 ≤ nIO)
    (hi : iCost ≤ 60) (horigH : (qTot + 1) * origH ≤ c)
    (hh : (qTot + 1) * hCost ≤ 244 * c) (hf : fCost ≤ 244 * c) (horigF : origF ≤ c) :
    let Δ := (w + 25) + (215 * nIO + w + 2200) + 35 * (iCost + hCost) +
      50000000 + (51000 * origH + 285 * (nIO + 1))
    let finBud := (w + 90) + (35 * fCost + (250 * origF + 50000000))
    let HB := nIO + 756000016
    let tSS := 64 * (18 * ℓ + 67108864) + 38000
    let mr := 65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    HB + (qTot + 2) * Δ + tSS < 2 * mr + nIO + 2 ∧
    HB + 2 * max ((qTot + 1) * Δ) finBud + 23 < 2 * mr + nIO + 2 := by
  intro Δ finBud HB tSS mr
  have hrest : (w + 25) + (215 * nIO + w + 2200) + 35 * iCost + 50000000 + 285 * (nIO + 1) ≤
      501 * (nIO + 1) := by linarith
  have hΔ_le : Δ ≤ 35 * hCost + 51000 * origH + 501 * (nIO + 1) := by
    dsimp only [Δ]; linarith
  have hq1_Δ : (qTot + 1) * Δ ≤ 59540 * c + 501 * ((qTot + 1) * (nIO + 1)) := by
    have hm := Nat.mul_le_mul_left (qTot + 1) hΔ_le
    have e1 : (qTot + 1) * (35 * hCost + 51000 * origH + 501 * (nIO + 1)) =
        35 * ((qTot + 1) * hCost) + 51000 * ((qTot + 1) * origH) +
          501 * ((qTot + 1) * (nIO + 1)) := by ring
    rw [e1] at hm; linarith
  have hq2_le : (qTot + 2) * Δ ≤ 2 * ((qTot + 1) * Δ) :=
    (Nat.mul_le_mul_right Δ (by linarith : qTot + 2 ≤ 2 * (qTot + 1))).trans_eq (by ring)
  have hfin_le : finBud ≤ 8790 * c + (nIO + 1) := by dsimp only [finBud]; linarith
  have hn1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hmax_le : max ((qTot + 1) * Δ) finBud ≤ 59540 * c + 501 * ((qTot + 1) * (nIO + 1)) :=
    max_le hq1_Δ (by linarith)
  have htSS_le : HB + tSS ≤ 69 * ((qTot + 1) * (nIO + 1)) := by dsimp only [HB, tSS]; linarith
  have hHB : HB ≤ 4 * ((qTot + 1) * (nIO + 1)) := by dsimp only [HB]; linarith
  dsimp only [mr]
  exact ⟨by linarith, by linarith⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Combined strict heap-address ceiling `< S_R` for `init`/`step` and `finish`. -/
theorem kind_heap_ceilings_lt_sR :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Δ := kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    Hmax (compNatHB nIO) Δ qTot + compNatTSS ℓ < S_R ∧
    compNatHB nIO + 2 * max ((qTot + 1) * Δ)
        (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF < S_R := by
  intro nIO qDR qInst qTot Rk rc Δ S_R
  have hn28 : 276824064 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
    change 2 ^ 28 + 2 ^ 23 ≤ nIO at h; omega
  have hℓ28 : 18 * ℓ + 268435456 ≤ nIO := by
    have h := eighteen_ell_add_28_le_sessionIOBound ℓ qep n
    have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    change 18 * ℓ + 2 ^ 28 ≤ nIO at h; omega
  have hi := rk_init_cost_le S ℓ MP qep w hWin b qStart qs
  obtain ⟨horigH, hh, hf, horigF⟩ := rk_and_orig_step_fin_costs_le S ℓ MP qep w hWin b qStart qs
  obtain ⟨h1, h2⟩ := kind_heap_ceiling_arith_lt w nIO ℓ qTot
    (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    Rk.init.cost Rk.handle.cost Rk.finish.cost
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed.handle.cost
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed.finish.cost
    hWin.2 hn28 hℓ28 hi horigH hh hf horigF
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have hmrEq : modelRAMTime S ℓ qep b qStart qs nIO =
      65536 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    dsimp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0, qTot, kindQTot, qDR]
  have hΔEq : Δ = (w + 25) + (215 * nIO + w + 2200) + 35 * (Rk.init.cost + Rk.handle.cost) +
      50000000 + (51000 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart qDR qInst).kindRed.handle.cost + 285 * (nIO + 1)) := rfl
  have hfinEq : rc.fin.xMax = 250 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
      MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.finish.cost + 50000000 := rfl
  have hmrLe : 2 * (65536 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024) + nIO + 2 ≤ S_R := by
    rw [← hmrEq]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) _) _
  refine ⟨?_, ?_⟩
  · change (nIO + 756000016) + (qTot + 2) * Δ + (64 * (18 * ℓ + 2 ^ 26) + 38000) < S_R
    rw [h26, hΔEq]; exact lt_of_lt_of_le h1 hmrLe
  · change (nIO + 756000016) + 2 * max ((qTot + 1) * Δ)
        ((w + 90) + (35 * Rk.finish.cost + rc.fin.xMax)) + 23 < S_R
    rw [hΔEq, hfinEq]; exact lt_of_lt_of_le h2 hmrLe

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `NatWidthOK` for the `step` phase at `Δ := kindΔ`, `qFuel := kindQTot`, `tS := compNatTSS ℓ`. -/
theorem kindNatWidthOK_step
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
      (kindQTot b qStart qs) (compNatTSS ℓ) := by
  obtain ⟨-, hFitsSR, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  exact ⟨hwPos hWin,
    fits_mono (kind_heap_ceilings_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).1.le hFitsSR⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `NatWidthOK` for the `init` phase at `Δ := kindΔ`, `qFuel := kindQTot`, `tS := compNatTSI`. -/
theorem kindNatWidthOK_init
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
      (kindQTot b qStart qs) compNatTSI := by
  obtain ⟨hw0, hFitsStep⟩ := kindNatWidthOK_step S ℓ MP qep w n hWin b qStart qs twoOps qcs hW
  exact ⟨hw0, fits_mono (Nat.add_le_add_left (by dsimp only [compNatTSI, compNatTSS]; omega) _)
    hFitsStep⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem kind_init_fin_body_lengths
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    (∀ offs dst o, (compileComp w E EC Rk.init offs dst o).length = compLen E EC Rk.init) ∧
    (∀ offs dst o, (compileComp w E EC Rk.finish offs dst o).length = compLen E EC Rk.finish) := by
  intro qDR qInst Rk E EC
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt)
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hOps := haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w
    (sessionIOBound ℓ qep n) hWin b qStart qs hW
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    qDR qInst
  have hGen := gen_of_concreteOn_ops E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    qcs.qc e2eActiveTag Rk hExtOn hSampOK qcs.qc_ok hOps hU le_rfl hwB
  obtain ⟨XI, hXI, -⟩ := kindNatRC_xb_init S ℓ MP qep w n hWin b qStart qs twoOps qcs
  obtain ⟨XF0, hXF0, -⟩ := kindNatRC_xb_finish_all S ℓ MP qep w n hWin b qStart qs twoOps qcs
  exact ⟨(hGen.init hXI).1, (hGen.finish hXF0).1⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **H8a (`KindInitDesSerOK`)**: `phases_sim` init `DesSerOK` conjunct at `rc := kindNatRC`. -/
theorem kindInit_desSerOK
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold KindInitDesSerOK kindInvN
  dsimp only
  rw [sEnc_eq_aEnc ℓ Pt]
  have hLay := (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW
    twoOps qcs).1
  have hlBI := (kind_init_fin_body_lengths S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).1
  exact compInit_dsInit
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (hwPos hWin) RAMMacros.none
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
    (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs) kindXI
    (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init)
    (35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost +
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).init.xMax)
    (compNatTDI w) compNatTSI _ (hlBI _ _ _)
    (kindWire S ℓ Pt).cIn (kindWire S ℓ Pt).cAIn rfl rfl
    (kindNatWidthOK_init S ℓ MP qep w n hWin b qStart qs twoOps qcs hW)
    hLay (kindΔ_init_le S ℓ MP qep w n hWin b qStart qs twoOps qcs) le_rfl le_rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **H8b (`KindFinDesSerOKG`)**: `phases_sim` finish `DesSerOKG` conjunct at `rc := kindNatRC`. -/
theorem kindFin_desSerOKG
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold KindFinDesSerOKG
  dsimp only
  intro m snap s bOut hm hinv _hR
  unfold kindInvN at hinv
  rw [sEnc_eq_aEnc ℓ Pt] at hinv ⊢
  obtain ⟨hFitsIO, hFitsSR, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hLay := (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW
    twoOps qcs).2.2
  have hlBF := (kind_init_fin_body_lengths S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).2
  have hlen1 : ((nativeWire false).encode bOut).length ≤ sessionIOBound ℓ qep n :=
    (by cases bOut <;> decide : ((nativeWire false).encode bOut).length ≤ 1).trans
      ((by decide : 1 ≤ 512).trans (five12_le_sessionIOBound ℓ qep n))
  exact compFinish_dsFin_flex
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (hwPos hWin) RAMMacros.none qcs.A
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
    (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs)
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).fin.xMax
    (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish)
    (35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish.cost +
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).fin.xMax)
    (compNatTDF w) compNatTSF _ (hlBF _ _ _)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish
    hm (fits_mono (kind_heap_ceilings_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).2.le hFitsSR)
    hLay (by dsimp only [compNatTDF]; omega) le_rfl hinv
    (compNat_inOK (hwPos hWin) hFitsIO hlen1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- `hQki` for `kindHandleShpNF` at P6's `Qh`. -/
theorem hQki_e2eTargetGameCodecSat (nIO : ℕ) :
    ∀ kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote,
      (∃ t : (BhG S ℓ).Domain,
        (BitCodec.encode t).length ≤ nIO ∧
        (e2eTargetGameCodecSat S ℓ Pt w).qenc t = Sum.inl (Sum.inl kq)) →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤ nIO := by
  rintro kq ⟨(kq₀ | ctl₀) | ⟨idx₀, sq₀⟩, htLen, htEq⟩
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec,
      _root_.ReductionDsl.e2eGameCodec] at htEq
    injection htEq with h1; injection h1 with h2; subst h2
    rw [Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc]
    change (false :: false :: BitCodec.encode kq₀).length ≤ nIO at htLen
    simp only [List.length_cons] at htLen; omega
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec,
      _root_.ReductionDsl.e2eGameCodec] at htEq
    injection htEq with h1; cases h1
  · dsimp only [e2eTargetGameCodecSat] at htEq; cases htEq

end S_InitFinDesSer

section S_HandleBridge

variable {Pt : Type} [BitCodec Pt]

/-- `Rk.handle` is the lowered source handle. -/
theorem haltedPureKindRedSat_handle_eq (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle =
      lowerKindC S ℓ MP w (hwPos hWin)
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).kindRed.handle :=
  (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.1

/-- **Bridge (NF)**: a `KSuppNF` triple on the source `kindRed` handle gives the
`gsupp`/`wireEval` form on `Rk.handle`. -/
theorem haltedPureKindRedSat_handle_gsupp_of_KSuppNF (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget)
    (qStart qDR qInst : ℕ) {A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {P : Env _ → Prop} {R : Env _ → _ → Prop}
    (h : KSuppNF S ℓ MP w (hwPos hWin) A P
      (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).kindRed.handle R) :
    ∀ ρ, P ρ → ∀ v ∈ gsupp (compKindIface S ℓ Pt MP w (hwPos hWin)) A
      (wireEval (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle ρ), R ρ v :=
  h

end S_HandleBridge

section S_StepShpFinal

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **`KindStepShp` from `KindStepSem` and `kindQTot ≤ 2 ^ 144`.** -/
theorem kindStepShp_of_parts (hq : kindQTot b qStart qs ≤ 2 ^ 144)
    (hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs) :
    KindStepShp S ℓ MP qep w n hWin b qStart qs := by
  intro m Γ'
  rw [p6SmStep_stepC_eq]
  let nIO := sessionIOBound ℓ qep n
  let qTot := kindQTot b qStart qs
  let qI := Finset.sup (Finset.range qStart) qs
  let k := qTot - (m + 1)
  have hk : k + 1 ≤ 2 ^ 144 := by omega
  let P : Env (HaltedKindStepWalk.stepCtx S ℓ Pt Γ') → Prop := fun ρ =>
    m < qTot ∧
      HaltedKindSimExpr.KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
      HaltedKindP6Obligations.kindQh S ℓ qep w n (.inr (ρ.get .zero))
  have hPre : ∀ ρ, P ρ →
      CompRegimeKindShp.StepShpPre S ℓ Pt k
        (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd
          (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl ρ)) := fun ρ hP => by
    rcases ρ with _ | ⟨x, _ | ⟨s, ρ'⟩⟩
    obtain ⟨hS, hRs⟩ := (kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1
    exact stepShpPre_of_reach hS hRs
  have hIn := armShpIn_of_stepArmPre (MP := mpArgsOfBundle MP) (onlineClampedBudget b) qStart k P hPre
  have hImp : KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)) P
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
        (stOps ℓ (mpArgsOfBundle MP)) (ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qI qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => CompRegimeKindDrSem.KindReachSem S ℓ b qStart qTot m y.2 →
        Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) := by
    refine stepGenC_KSuppNF_of_arms (onlineClampedBudget b) qStart qI qep P _ _
      (fun _ y => ArmShpPost ℓ k y) ?_
      (trackE_shp_step hWin (onlineClampedBudget b) qStart k P hPre) ?_ ?_ ?_ ?_
    · intro ans po top ρ hP ht hp hi _
      exact inlRetE_sat (MP := mpArgsOfBundle MP) _ _ _ _ _
        (Nat.sub_le_sub_left (Nat.le_succ m) _) ans po top ρ
        ((kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1).1 ht hp hi
    · exact trArmShp (hWin := hWin) k qI (min qep (qI + 4)) le_rfl hk _ _ _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with
          | .cons _ (.cons sh (.cons act ρ')), ⟨h4, _⟩ =>
            simpa only [envHd_cons, envTl_cons, Expr.eval, Expr.v1, Expr.v2, Env.get] using
              hIn (.cons sh (.cons act ρ')) h4)
    · exact chArmShp (hWin := hWin) k qI (min qep (qI + 4)) le_rfl hk _ _ _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with
          | .cons _ (.cons _ (.cons sh (.cons act ρ'))), ⟨⟨h4, _⟩, _⟩ =>
            simpa only [envHd_cons, envTl_cons, Expr.eval, Expr.v2, Expr.v3, Env.get] using
              hIn (.cons sh (.cons act ρ')) h4)
    · exact recvTailShp_full (hWin := hWin) k qI (min qep (qI + 4)) le_rfl hk _ _ _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with
          | .cons _ (.cons _ (.cons sh (.cons act ρ'))), ⟨⟨h4, _⟩, _⟩ =>
            simpa only [envHd_cons, envTl_cons, Expr.eval, Expr.v2, Expr.v3, Env.get] using
              hIn (.cons sh (.cons act ρ')) h4)
    · intro y ρ4 hpre hpost hsem
      obtain ⟨⟨⟨⟨hP, htop⟩, hpo⟩, hinr⟩, _⟩ := hpre
      have hkEq : qTot - m = k + 1 := by have := hP.1; omega
      rw [hkEq]
      exact finRetE_shp (MP := mpArgsOfBundle MP) _ _ _ _ b qStart _ m hkEq y ρ4
        (by rw [htop]; exact ((kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1).1)
        hpo hinr hpost hsem
  have hSem' := (hSem m Γ').conseq
    (fun _ (hP : P _) => ⟨hP.1, ((kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1).2, hP.2.2⟩)
    (fun _ _ _ h => h)
  exact (hImp.and hSem').conseq (fun _ h => h) (fun _ _ _ h => h.1 h.2)

end S_StepShpFinal

section S_NatRCCaps

/-- The phase-code size cap used for `kindNatRC` (`≤ 2 ^ 20`). -/
@[expose] def kindNatCP : ℕ := 16000

theorem kindNatCP_le : kindNatCP ≤ 2 ^ 20 := by decide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`rc_caps` + `rc_dst` at `rc := kindNatRC`, `cP := kindNatCP`**. -/
theorem kindNatRC_caps_dst
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (PCCaps (2 ^ 193) kindNatCP rc.init ∧
      PCCaps (2 ^ 193) kindNatCP rc.step ∧
      PCCaps (2 ^ 193) kindNatCP rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) :=
  compNatRC_pccaps_193 S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps qcs _ _ _ _ _ _ _ _
    _

end S_NatRCCaps

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
