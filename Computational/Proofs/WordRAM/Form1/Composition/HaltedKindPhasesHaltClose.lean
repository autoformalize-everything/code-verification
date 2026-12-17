/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import (statements mention KindPhasesHaltInit / KindPhasesHaltStep / KindPhasesHaltFin)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import (statements mention compTwoOpsInst)
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt -- proof-setup: allow-public-import (statements mention GenOKCFHT / ExtOKCHaltOn)
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp
import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.WireTransport
import ProofLib.Solvers

/-!
# `#66` Gap H9 Closers: `KindPhasesHaltInit`, `KindPhasesHaltFin`, & `okAtL_onHT` (`HaltedKindPhasesHaltClose`)

Untrusted, proofs only (`std3` axioms only, `0` option raises).
Provides `< kindSR` / `NatWidthOK` re-exports from `AutoCompHaltedKindP6Base`, the branch-dynamic
halt-touched compiler `concreteCompileComp_okAtL_onHT`, unconditional `shortAnsNonemptyAt_compKind_any`,
and unified zero-query closers for `KindPhasesHaltInit` and `KindPhasesHaltFin`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  ramRunPhase)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty atomicE2EOps
  atomicPureOps atomicSig bits e2eKeyIndTargetIface)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs kindWire modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (emptyDrvStateAtomicE finishKindClampedE
  initKindC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq
  shortAnsAt_singleOracleSigma_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast bits_pos codeBin
  codeCaseOpt codeCaseSum codeIte codeLet codeTern codeUn compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Slots gsupp numRegs regFp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (ExprOK.arm caseOptArm caseSumArm
  fits_ite iteHead iteHead_facts iteHead_length payloadCopy_length sumHead_length vacuous)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (consTail)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appendLTail appendLTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (addOp andOp binFin boxFin
  copyFin_length divKOp eqOp fits_one ltOp modKOp mulKOp notOp pre_fits projFin r2 r3 subOp unFin)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tgetTail tgetTail_length
  tsetTail tsetTail_length)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched ExprOKT ExprTouched
  ExtOKOnT InlineTbl.OKT framePre_win_lt_hp)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (compInitPC_touched_where)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompOKGHT_caseOpt CompOKGHT_caseSum
  CompOKGHT_ite concreteCompMapCfmCode_okHT genCFHT_bind)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn compileComp_okOnHT
  compileExpr_okOnT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT_ret ExtOKCHaltOn GenOKCFHT)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp (ExprOKT_caseOpt
  ExprOKT_caseSum ExprOKT_letE caseGen_exprTouched iteHead_instrsTouchedBelow iteHead_isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables (ExprOKT_add
  ExprOKT_and ExprOKT_appendL ExprOKT_cons ExprOKT_divK ExprOKT_eqN ExprOKT_fst ExprOKT_inl
  ExprOKT_inr ExprOKT_len ExprOKT_lt ExprOKT_modK ExprOKT_mulK ExprOKT_not ExprOKT_pair
  ExprOKT_snd ExprOKT_some ExprOKT_sub ExprOKT_take ExprOKT_tconst ExprOKT_tget ExprOKT_tset)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (Rk_finish_queries_wtW_le
  Rk_init_queries_wtW_le kindNatRC_compReq_room kindNatRC_xb_finish_all kindNatRC_xb_init
  kind_heap_ceilings_lt_sR)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (concreteCompileComp_canonAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost exprCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  mpArgsOfBundle ramPhaseHaltsAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred
  compTwoOpsInst gsupp_eq_activeAnsPred wireEval_allWireQueriesIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (cFinK cInitK kindF0
  kindF1 kindNatRC kindXF kindXI wFinK wInitK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (GenOKCClean
  concreteCompileComp_cleanOn_on phase_clean_wCost ramPhaseHaltsAt_of_clean_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindFitsFin KindFitsInit KindInitDesSerOK KindPhasesHaltFin KindPhasesHaltInit KindReachInitOK
  kindQBufOK kindSR)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (Rk_finish_queries_wtC_le
  Rk_init_queries_wtC_le wtC wtInl wtInl_head wtInl_toQ_le_wtC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  ramMPrimCountAt_of_wCost wCost_mono wCost_simulateQ_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindQTot
  kindReach kindΔ kindΔ_init_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (rk_finish_queries_wtIO_zero
  rk_init_queries_wtIO_zero wtIO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (haltedPureKindRedSat_phases_eq_lowerKindC
  lowerKindC_bind lowerKindC_ret lowerKindC_sample_pure lowerKindE_pure queries_wtIOScaled_le
  wtConst wtIOScaled)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (compKindWireWt
  compKindWireWt_toQ ramPhaseMPrimWordsAt_of_split_wCost_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatTDF compNatTDI compNatTSF compNatTSI compNatTSS compNat_inOK compNat_layoutOK_kind
  compNat_sR_fits_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose (compFinishPC_touched_where_flex
  compFullEMF_twoOps_extOKOnT_cap_aEnc compKindWireShortAns compilePhase_compOKGHT_of_genOKCHT
  extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ramPhaseHaltsStepAt_mono_post touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF
  compFullEMF_extOKOn_cap compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true
  ramPhaseHaltsAt_of_phaseOK_wireIso shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunWithin_transport)

local instance instCompKindDomCodecH9 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

local instance instCompKindPairCodecH9 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

private theorem hw_35 {w : ℕ} (hWin : RAMWordWindow w) : 23 * w + 30 ≤ 128 * 35 := by
  have := hWin.2; bound_solve

/-! ## §1. `< kindSR` & `NatWidthOK` Re-exports -/

section KindSRBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Unconditional `< kindSR` bound for `handle` (`compHandlePC`)**. -/
theorem kindNatRC_hmax_step_lt_sR :
    Hmax (compNatHB (sessionIOBound ℓ qep n))
        (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindQTot b qStart qs) +
      compNatTSS ℓ <
      kindSR S ℓ qep n b qStart qs :=
  (kind_heap_ceilings_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Unconditional `NatWidthOK` for `step` at `kindΔ`** from `hWin` + `hW`. -/
theorem kindNatWidthOK_step
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindQTot b qStart qs) (compNatTSS ℓ) :=
  AutoCompHaltedKindP6Base.kindNatWidthOK_step S ℓ MP qep w n hWin b qStart qs twoOps qcs hW

end KindSRBounds

/-! ## §2. Branch-Dynamic Halt-Touched Compiler (`concreteCompileComp_okAtL_onHT`) -/

section BranchDynamicTouched

variable {S₀ : Sig} {O : Ops S₀} {w : ℕ} {M : RAMMacros}
  {enc : (b : S₀.Base) → S₀.den b → List Bool} {B : ℕ} {Γ : List (Ty S₀)} {t ta tb u v : Ty S₀}

/-- Bundled `ExprOKT` generator contract at an arbitrary environment-indexed time bound `F`. -/
private def GenOKFT (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (g : Gen) (len req : ℕ) (F : Env Γ → ℕ) (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) → ExprOKT w M enc p o len e offs dst room time

local notation "GFT" => GenOKFT (O := O) w M enc
local notation "EOKT" => ExprOKT (O := O) w M enc

private theorem gen_unFT (e : Expr O Γ t) (a : Expr O Γ ta) {ga : Gen} {la ra : ℕ}
    {Fa F : Env Γ → ℕ} (fin : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (k tk : ℕ)
    (hA : GFT ga la ra Fa a) (hcost : ∀ ρ, Fa ρ + tk ≤ F ρ)
    (hok : ∀ p offs dst room o tA, 2 ≤ room → EOKT p o la a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + la) (fin offs dst (o + la)) →
      EOKT p o (la + k) e offs dst room (fun ρ => tA ρ + tk))
    (hlen : ∀ offs dst o, (fin offs dst o).length = k := by intro _ _ _; rfl) :
    GFT (codeUn ga la fin) (la + k) (max 2 (ra + 1)) F e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  exact ⟨fun offs dst o => by simp [codeUn, hlA, hlen], fun ρ => tA ρ + tk,
    fun ρ => by have := hbA ρ; have := hcost ρ; dsimp only at *; bound_solve,
    fun p offs dst room o hr hblk => by
      simp only [codeUn] at hblk
      exact hok p offs dst room o tA (by bound_solve)
        (okA p offs (dst + 1) (room - 1) o (by bound_solve) hblk.left)
        (blockAt_cast (o + la) hblk.right (by rw [hlA]))⟩

private theorem gen_binFT (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    {ga gb : Gen} {la lb ra rb : ℕ} {Fa Fb F : Env Γ → ℕ}
    (fin : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (k tk : ℕ)
    (hA : GFT ga la ra Fa a) (hB : GFT gb lb rb Fb b)
    (hcost : ∀ ρ, Fa ρ + Fb ρ + tk ≤ F ρ)
    (hok : ∀ p offs dst room o tA tB, 3 ≤ room →
      EOKT p o la a offs (dst + 1) (room - 1) tA →
      EOKT p (o + la) lb b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      EOKT p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk))
    (hlen : ∀ offs dst o, (fin offs dst o).length = k := by intro _ _ _; rfl) :
    GFT (codeBin ga gb la lb fin) (la + lb + k) (max 3 (max (ra + 1) (rb + 2))) F e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  exact ⟨fun offs dst o => by simp [codeBin, hlA, hlB, hlen]; bound_solve,
    fun ρ => tA ρ + tB ρ + tk,
    fun ρ => by have := hbA ρ; have := hbB ρ; have := hcost ρ; dsimp only at *; bound_solve,
    fun p offs dst room o hr hblk => by
      simp only [codeBin] at hblk
      exact hok p offs dst room o tA tB (by bound_solve)
        (okA p offs (dst + 1) (room - 1) o (by bound_solve) hblk.left.left)
        (okB p offs (dst + 2) (room - 2) (o + la) (by bound_solve)
          (blockAt_cast (o + la) hblk.left.right (by rw [hlA])))
        (blockAt_cast (o + la + lb) hblk.right (by simp only [List.length_append, hlA, hlB]; bound_solve))⟩

private theorem ba_split {p : RAMProgram numRegs} {o o' la : ℕ} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (a ++ b)) (ha : a.length = la) (ho : o + la = o' := by bound_solve) :
    BlockAt p o a ∧ BlockAt p o' b :=
  ⟨h.left, blockAt_cast o' h.right (by rw [ha, ho])⟩

private theorem ba_cons {p : RAMProgram numRegs} {o o' : ℕ} {i : RAMInstr numRegs}
    {b : List (RAMInstr numRegs)} (h : BlockAt p o (i :: b)) (ho : o + 1 = o' := by bound_solve) :
    p[o]? = some i ∧ BlockAt p o' b :=
  ⟨by simpa using h 0 (Nat.zero_lt_succ _),
   fun k hk => by simpa [← ho, Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk)⟩

private theorem blockAt_codeIte {p : RAMProgram numRegs} {offs : Slots} {dst o lc la lb : ℕ}
    {gc ga gb : Gen} (hlC : ∀ offs dst o, (gc offs dst o).length = lc)
    (hlB : ∀ offs dst o, (gb offs dst o).length = lb)
    (hblk : BlockAt p o (codeIte gc ga gb lc la lb offs dst o)) :
    BlockAt p o (gc offs (dst + 1) o) ∧ BlockAt p (o + lc) (iteHead dst) ∧
    p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)) ∧
    BlockAt p (o + (lc + 4) + 1) (gb offs dst (o + (lc + 4) + 1)) ∧
    p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))) ∧
    BlockAt p (o + (lc + 4) + lb + 2) (ga offs dst (o + (lc + 4) + lb + 2)) := by
  simp only [codeIte, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨h1, hblk⟩ := ba_split hblk (hlC _ _ _) (o' := o + lc)
  obtain ⟨h2, hblk⟩ := ba_split hblk (iteHead_length dst) (o' := o + (lc + 4))
  obtain ⟨h3, hblk⟩ := ba_cons hblk (o' := o + (lc + 4) + 1)
  obtain ⟨h4, hblk⟩ := ba_split hblk (hlB _ _ _) (o' := o + (lc + 4) + 1 + lb)
  obtain ⟨h5, h6⟩ := ba_cons hblk (o' := o + (lc + 4) + lb + 2)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem blockAt_codeCaseOpt {p : RAMProgram numRegs} {offs : Slots} {dst o le ln ls : ℕ}
    {ge gn gs : Gen} (hlE : ∀ offs dst o, (ge offs dst o).length = le)
    (hlN : ∀ offs dst o, (gn offs dst o).length = ln)
    (hlS : ∀ offs dst o, (gs offs dst o).length = ls)
    (hblk : BlockAt p o (codeCaseOpt ge gn gs le ln ls offs dst o)) :
    BlockAt p o (ge offs (dst + 1) o) ∧ BlockAt p (o + le) (iteHead dst) ∧
    p[o + (le + 4)]? = some (.branch (.lt r3 r2) (o + (le + 4) + ln + 2)) ∧
    BlockAt p (o + (le + 4) + 1) (gn offs dst (o + (le + 4) + 1)) ∧
    p[o + (le + 4) + 1 + ln]? = some (.jump (o + (le + 4) + (ln + 2 + (9 + ls + 6)))) ∧
    BlockAt p (o + (le + 4) + ln + 2) (Compile.Templates.Branch.payloadCopy dst 0 2) ∧
    BlockAt p (o + (le + 4) + ln + 2 + 9)
      (gs ((dst + 2) :: offs) (dst + 3) (o + (le + 4) + ln + 2 + 9)) ∧
    BlockAt p (o + (le + 4) + ln + 2 + 9 + ls) (Compile.Templates.Scalar.copyFin (dst + 3) dst) := by
  simp only [codeCaseOpt, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨h1, hblk⟩ := ba_split hblk (hlE _ _ _) (o' := o + le)
  obtain ⟨h2, hblk⟩ := ba_split hblk (iteHead_length dst) (o' := o + (le + 4))
  obtain ⟨h3, hblk⟩ := ba_cons hblk (o' := o + (le + 4) + 1)
  obtain ⟨h4, hblk⟩ := ba_split hblk (hlN _ _ _) (o' := o + (le + 4) + 1 + ln)
  obtain ⟨h5, hblk⟩ := ba_cons hblk (o' := o + (le + 4) + ln + 2)
  obtain ⟨h6, hblk⟩ := ba_split hblk (payloadCopy_length dst 0 2) (o' := o + (le + 4) + ln + 2 + 9)
  obtain ⟨h7, h8⟩ := ba_split hblk (hlS _ _ _) (o' := o + (le + 4) + ln + 2 + 9 + ls)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem blockAt_codeCaseSum {p : RAMProgram numRegs} {offs : Slots} {dst o le ll lr : ℕ}
    {ge gl gr : Gen} (hlE : ∀ offs dst o, (ge offs dst o).length = le)
    (hlL : ∀ offs dst o, (gl offs dst o).length = ll)
    (hlR : ∀ offs dst o, (gr offs dst o).length = lr)
    (hblk : BlockAt p o (codeCaseSum ge gl gr le ll lr offs dst o)) :
    BlockAt p o (ge offs (dst + 1) o) ∧
    BlockAt p (o + le) (Compile.Templates.Branch.sumHead dst) ∧
    p[o + (le + 7)]? = some (.branch (.lt r3 r2) (o + (le + 7) + (9 + ll + 6) + 2)) ∧
    BlockAt p (o + (le + 7) + 1) (Compile.Templates.Branch.payloadCopy dst 1 2) ∧
    BlockAt p (o + (le + 7) + 1 + 9)
      (gl ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + 1 + 9)) ∧
    BlockAt p (o + (le + 7) + 1 + 9 + ll) (Compile.Templates.Scalar.copyFin (dst + 3) dst) ∧
    p[o + (le + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (le + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))) ∧
    BlockAt p (o + (le + 7) + (9 + ll + 6) + 2) (Compile.Templates.Branch.payloadCopy dst 1 2) ∧
    BlockAt p (o + (le + 7) + (9 + ll + 6) + 2 + 9)
      (gr ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9)) ∧
    BlockAt p (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr)
      (Compile.Templates.Scalar.copyFin (dst + 3) dst) := by
  simp only [codeCaseSum, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨h1, hblk⟩ := ba_split hblk (hlE _ _ _) (o' := o + le)
  obtain ⟨h2, hblk⟩ := ba_split hblk (sumHead_length dst) (o' := o + (le + 7))
  obtain ⟨h3, hblk⟩ := ba_cons hblk (o' := o + (le + 7) + 1)
  obtain ⟨h4, hblk⟩ := ba_split hblk (payloadCopy_length dst 1 2) (o' := o + (le + 7) + 1 + 9)
  obtain ⟨h5, hblk⟩ := ba_split hblk (hlL _ _ _) (o' := o + (le + 7) + 1 + 9 + ll)
  obtain ⟨h6, hblk⟩ := ba_split hblk (copyFin_length (dst + 3) dst) (o' := o + (le + 7) + 1 + (9 + ll + 6))
  obtain ⟨h7, hblk⟩ := ba_cons hblk (o' := o + (le + 7) + (9 + ll + 6) + 2)
  obtain ⟨h8, hblk⟩ := ba_split hblk (payloadCopy_length dst 1 2) (o' := o + (le + 7) + (9 + ll + 6) + 2 + 9)
  obtain ⟨h9, h10⟩ := ba_split hblk (hlR _ _ _) (o' := o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem ExprOKT_ite_at {p : RAMProgram numRegs} (x : Expr O Γ .bool) (a b : Expr O Γ t)
    (offs : Slots) (dst room o lc la lb : ℕ) (tC tA tB : Env Γ → ℕ) (hroom : 2 ≤ room)
    (hC : EOKT p o lc x offs (dst + 1) (room - 1) tC) (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : EOKT p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : EOKT p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    EOKT p o (lc + 4 + (lb + 2 + la)) (Expr.ite x a b) offs dst room
      (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) := by
  refine ⟨HaltedCompBounds.ExprOK_ite_at x a b offs dst room o lc la lb tC tA tB hroom
      hC.1 hhead hbr hB.1 hj hA.1, ?_⟩
  have hG := caseGen_exprTouched (Expr.ite x a b) x (iteHead dst)
    (fun mem fp => mem (fp + (dst + 1))) offs dst room o lc 4 lb la tC
    (fun ρ => if x.eval ρ then tA ρ else tB ρ) hroom (fun _ h => (fits_ite h).1) hC.1 hC.2 hhead
    (iteHead_length dst) (iteHead_isSimpleAll dst)
    (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
    (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
    (fun c => (iteHead_facts dst c).2.2.2.1)
    (fun _ _ c hF _ => let hpf := pre_fits hF
      Compile.Templates.Branch.iteHead_safe dst _ (hpf.1 1 (by bound_solve)).1
        (hpf.1 1 (by bound_solve)).2 (by have := fits_one hF; unfold Fits at this ⊢; bound_solve))
    (fun _ _ c hF _ => iteHead_instrsTouchedBelow dst
      (by have := framePre_win_lt_hp hF (j := 1) (by bound_solve); bound_solve))
    hbr ?_ hj ?_
  · exact ExprTouched.mono_time hG (fun _ => by bound_solve)
  · intro ρ hb ι spec _ _
    rcases hv : x.eval ρ with _ | _
    · obtain ⟨g, hg⟩ := ExprOK.arm hB.1 ρ hb (spec := spec)
      have hf : Compile.Interface.exprFitsW w enc (Expr.ite x a b) ρ →
          Compile.Interface.exprFitsW w enc b ρ := fun h => by simpa [hv] using (fits_ite h).2
      exact ⟨g, hg.mono (fun _ h => ⟨h.1, h.2.1, hf h.2.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩) le_rfl,
        (hB.2 ρ hb (spec := spec)).mono (fun _ _ h => ⟨h.1, hf h.2.1⟩) (fun _ _ _ => le_rfl)⟩
    · refine ⟨id, vacuous fun c h => ?_, BlockTouched.vacuous fun c _ h => ?_⟩ <;>
        (have := h.2.2.1; change c.data.mem (c.data.regs regFp + (dst + 1)) = 1 at this;
         have := h.2.2.2.1; have := h.2.2.2.2; bound_solve)
  · intro ρ hb ι spec _ _
    rcases hv : x.eval ρ with _ | _
    · refine ⟨id, vacuous fun c h => ?_, BlockTouched.vacuous fun c _ h => ?_⟩ <;>
        (have := h.2.2.1; change c.data.mem (c.data.regs regFp + (dst + 1)) = 0 at this;
         have := h.2.2.2.1; have := h.2.2.2.2; bound_solve)
    · obtain ⟨g, hg⟩ := ExprOK.arm hA.1 ρ hb (spec := spec)
      have hf : Compile.Interface.exprFitsW w enc (Expr.ite x a b) ρ →
          Compile.Interface.exprFitsW w enc a ρ := fun h => by simpa [hv] using (fits_ite h).2
      exact ⟨g, hg.mono (fun _ h => ⟨h.1, h.2.1, hf h.2.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩) le_rfl,
        (hA.2 ρ hb (spec := spec)).mono (fun _ _ h => ⟨h.1, hf h.2.1⟩) (fun _ _ _ => le_rfl)⟩

private theorem caseOptArm_le (e : Expr O Γ (.opt t)) {tN Fn : Env Γ → ℕ}
    {tS Fs : Env (t :: Γ) → ℕ} (hbN : ∀ ρ, tN ρ ≤ Fn ρ) (hbS : ∀ ρ, tS ρ ≤ Fs ρ) (ρ : Env Γ) :
    caseOptArm e tN tS ρ ≤ Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
  unfold caseOptArm; cases e.eval ρ with
  | none => have := hbN ρ; simp only [Option.elim]; bound_solve
  | some v => have := hbS (.cons v ρ); simp only [Option.elim]; bound_solve

private theorem caseSumArm_le (e : Expr O Γ (.sum t u)) {tL Fl : Env (t :: Γ) → ℕ}
    {tR Fr : Env (u :: Γ) → ℕ} (hbL : ∀ ρ, tL ρ ≤ Fl ρ) (hbR : ∀ ρ, tR ρ ≤ Fr ρ) (ρ : Env Γ) :
    caseSumArm e tL tR ρ ≤ Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
  unfold caseSumArm; cases e.eval ρ with
  | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; bound_solve
  | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; bound_solve

private theorem gen_bin1 (E : ExtCode O) (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    (fin : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (k : ℕ) (hkB : k ≤ B)
    (hA : GFT (compileExpr w E a) (exprLen E a) (exprReq E a)
      (fun ρ => B * exprCostAtL a ρ + exprExtra E a ρ) a)
    (hB : GFT (compileExpr w E b) (exprLen E b) (exprReq E b)
      (fun ρ => B * exprCostAtL b ρ + exprExtra E b ρ) b)
    (hok : ∀ p offs dst room o tA tB, 3 ≤ room →
      EOKT p o (exprLen E a) a offs (dst + 1) (room - 1) tA →
      EOKT p (o + exprLen E a) (exprLen E b) b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + exprLen E a + exprLen E b) (fin offs dst (o + exprLen E a + exprLen E b)) →
      EOKT p o (exprLen E a + exprLen E b + k) e offs dst room (fun ρ => tA ρ + tB ρ + k))
    (hlen : ∀ offs dst o, (fin offs dst o).length = k := by intro _ _ _; rfl)
    (hc : ∀ ρ, exprCostAtL e ρ = exprCostAtL a ρ + exprCostAtL b ρ + 1 := by intro _; rfl)
    (hx : ∀ ρ, exprExtra E e ρ = exprExtra E a ρ + exprExtra E b ρ := by intro _; rfl) :
    GFT (codeBin (compileExpr w E a) (compileExpr w E b) (exprLen E a) (exprLen E b) fin)
      (exprLen E a + exprLen E b + k) (max 3 (max (exprReq E a + 1) (exprReq E b + 2)))
      (fun ρ => B * exprCostAtL e ρ + exprExtra E e ρ) e :=
  gen_binFT e a b fin k k hA hB
    (fun ρ => by rw [hc ρ, hx ρ, Nat.mul_add, Nat.mul_add, Nat.mul_one]; bound_solve) hok hlen

private theorem gen_un1 (E : ExtCode O) (e : Expr O Γ t) (a : Expr O Γ ta)
    (fin : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (k c : ℕ) (hkB : k ≤ B * c)
    (hA : GFT (compileExpr w E a) (exprLen E a) (exprReq E a)
      (fun ρ => B * exprCostAtL a ρ + exprExtra E a ρ) a)
    (hok : ∀ p offs dst room o tA, 2 ≤ room →
      EOKT p o (exprLen E a) a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + exprLen E a) (fin offs dst (o + exprLen E a)) →
      EOKT p o (exprLen E a + k) e offs dst room (fun ρ => tA ρ + k))
    (hlen : ∀ offs dst o, (fin offs dst o).length = k := by intro _ _ _; rfl)
    (hc : ∀ ρ, exprCostAtL e ρ = exprCostAtL a ρ + c := by intro _; rfl)
    (hx : ∀ ρ, exprExtra E e ρ = exprExtra E a ρ := by intro _; rfl) :
    GFT (codeUn (compileExpr w E a) (exprLen E a) fin) (exprLen E a + k)
      (max 2 (exprReq E a + 1)) (fun ρ => B * exprCostAtL e ρ + exprExtra E e ρ) e :=
  gen_unFT e a fin k k hA
    (fun ρ => by rw [hc ρ, hx ρ, Nat.mul_add]; bound_solve) hok hlen

private theorem compileExpr_okAtLT {Uo : O.Op → Prop} (E : ExtCode O) (hE : ExtOKOnT Uo w M enc B E)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), ExprOps Uo e →
      GFT (compileExpr w E e) (exprLen E e) (exprReq E e)
        (fun ρ => B * exprCostAtL e ρ + exprExtra E e ρ) e
  | _, _, .var _, h | _, _, .unit, h | _, _, .bool _, h | _, _, .nat _, h | _, _, .none, h
  | _, _, .nil, h | _, _, .op _ _, h | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h
  | _, _, .mapB _ _ _, h | _, _, .foldrB _ _ _ _, h => compileExpr_okOnT E hE hB hw _ h
  | _, _, .add a b, h => gen_bin1 E _ a b (fun _ d _ => binFin (addOp w) d) 10 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_add _ _ _ _ _ _ _ _ _ _)
  | _, _, .sub a b, h => gen_bin1 E _ a b (fun _ d _ => binFin (subOp w) d) 10 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_sub _ _ _ _ _ _ _ _ _ _)
  | _, _, .lt a b, h => gen_bin1 E _ a b (fun _ d _ => binFin (ltOp w) d) 11 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_lt _ _ _ _ _ _ _ _ _ _)
  | _, _, .eqN a b, h => gen_bin1 E _ a b (fun _ d _ => binFin (eqOp w) d) 15 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_eqN _ _ _ _ _ _ _ _ _ _)
  | _, _, .and a b, h => gen_bin1 E _ a b (fun _ d _ => binFin (andOp w) d) 10 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_and _ _ _ _ _ _ _ _ _ _)
  | _, _, .pair a b, h => gen_bin1 E _ a b (fun _ d _ => boxFin (.slot (d + 1)) (.slot (d + 2)) d)
      18 (by bound_solve) (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_pair _ _ _ _ _ _ _ _ _ _)
  | _, _, .cons x l, h => gen_bin1 E _ x l (fun _ d _ => consTail d) 28 hB
      (compileExpr_okAtLT E hE hB hw x h.1) (compileExpr_okAtLT E hE hB hw l h.2)
      (fun _ _ _ _ _ _ _ => ExprOKT_cons)
  | _, _, .tget m i, h => gen_binFT _ m i (fun _ d o => tgetTail w d o) 26 (9 * w + 18)
      (compileExpr_okAtLT E hE hB hw m h.1) (compileExpr_okAtLT E hE hB hw i h.2)
      (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add]; bound_solve)
      (fun _ _ _ _ _ _ _ => ExprOKT_tget) (fun _ => tgetTail_length w)
  | _, _, .appendL K a b, h => gen_binFT _ a b (fun _ d o => appendLTail K d o) 37 (10 * K + 28)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ => by have := Nat.mul_le_mul_right K hB; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; bound_solve)
      (fun _ _ _ _ _ _ _ => ExprOKT_appendL) (fun _ => appendLTail_length K)
  | _, _, .mulK k a, h => gen_un1 E _ a (fun _ d _ => unFin (mulKOp w k) d) 8 (bits k)
      (by have := Nat.mul_le_mul_left B (bits_pos k); bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_mulK _ _ _ _ _ _ _ _)
  | _, _, .divK k a, h => gen_un1 E _ a (fun _ d _ => unFin (divKOp w k) d) 8 (bits k)
      (by have := Nat.mul_le_mul_left B (bits_pos k); bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_divK _ _ _ _ _ _ _ _)
  | _, _, .modK k a, h => gen_un1 E _ a (fun _ d _ => unFin (modKOp w k) d) 8 (bits k)
      (by have := Nat.mul_le_mul_left B (bits_pos k); bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_modK _ _ _ _ _ _ _ _)
  | _, _, .not a, h => gen_un1 E _ a (fun _ d _ => unFin (notOp w) d) 8 1 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_not _ _ _ _ _ _ _)
  | _, _, .fst a, h => gen_un1 E _ a (fun _ d _ => projFin 0 d) 9 1 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_fst _ _ _ _ _ _ _)
  | _, _, .snd a, h => gen_un1 E _ a (fun _ d _ => projFin 1 d) 9 1 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_snd _ _ _ _ _ _ _)
  | _, _, .inl a, h => gen_un1 E _ a (fun _ d _ => boxFin (.const 0) (.slot (d + 1)) d) 16 1
      (by bound_solve) (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_inl _ _ _ _ _ _ _)
  | _, _, .inr a, h => gen_un1 E _ a (fun _ d _ => boxFin (.const 1) (.slot (d + 1)) d) 16 1
      (by bound_solve) (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_inr _ _ _ _ _ _ _)
  | _, _, .some a, h => gen_un1 E _ a (fun _ d _ => boxFin (.slot (d + 1)) (.const 0) d) 16 1
      (by bound_solve) (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_some _ _ _ _ _ _ _)
  | _, _, .tconst a, h => gen_un1 E _ a (fun _ d _ => tconstTail d) 13 1 (by bound_solve)
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ _ _ _ => ExprOKT_tconst)
  | _, _, .len l, h => by
      obtain ⟨hlL, tL, hbL, okL⟩ := compileExpr_okAtLT E hE hB hw l h
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, List.length_append, hlL]; rfl,
        fun ρ => tL ρ + 5,
        fun ρ => by have := hbL ρ; dsimp only at this; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; bound_solve,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          exact ExprOKT_len (by bound_solve) (okL p offs dst room o (by bound_solve) hblk.left)
            (blockAt_cast (o + exprLen E l) hblk.right (by rw [hlL]))⟩
  | _, _, .take n l, h => by
      obtain ⟨hlN, tN, hbN, okN⟩ := compileExpr_okAtLT E hE hB hw n h.1
      obtain ⟨hlL, tL, hbL, okL⟩ := compileExpr_okAtLT E hE hB hw l h.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, List.length_append, hlN, hlL]; rfl,
        fun ρ => tN ρ + tL ρ + 19,
        fun ρ => by have := hbN ρ; have := hbL ρ; dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; bound_solve,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          exact ExprOKT_take (by bound_solve) (okN p offs dst room o (by bound_solve) hblk.left.left)
            (okL p offs (dst + 1) (room - 1) (o + exprLen E n) (by bound_solve)
              (blockAt_cast (o + exprLen E n) hblk.left.right (by rw [hlN])))
            (blockAt_cast (o + exprLen E n + exprLen E l) hblk.right
              (by simp only [List.length_append, hlN, hlL]; bound_solve))⟩
  | _, _, .tset m i a, h => by
      obtain ⟨hlM, tM, hbM, okM⟩ := compileExpr_okAtLT E hE hB hw m h.1
      obtain ⟨hlI, tI, hbI, okI⟩ := compileExpr_okAtLT E hE hB hw i h.2.1
      obtain ⟨hlA, tA, hbA, okA⟩ := compileExpr_okAtLT E hE hB hw a h.2.2
      exact ⟨fun _ _ _ => by simp [compileExpr, exprLen, codeTern, hlM, hlI, hlA, tsetTail_length]; bound_solve,
        fun ρ => tM ρ + tI ρ + tA ρ + (23 * w + 30),
        fun ρ => by have := hbM ρ; have := hbI ρ; have := hbA ρ; dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add]; bound_solve,
        fun p offs dst room o hr hblk => by
          simp only [compileExpr, codeTern] at hblk; dsimp only [exprReq] at hr
          exact ExprOKT_tset (by bound_solve)
            (okM p offs (dst + 1) (room - 1) o (by bound_solve) hblk.left.left.left)
            (okI p offs (dst + 2) (room - 2) (o + exprLen E m) (by bound_solve)
              (blockAt_cast (o + exprLen E m) hblk.left.left.right (by rw [hlM])))
            (okA p offs (dst + 3) (room - 3) (o + exprLen E m + exprLen E i) (by bound_solve)
              (blockAt_cast (o + exprLen E m + exprLen E i) hblk.left.right (by simp only [List.length_append, hlM, hlI]; bound_solve)))
            (blockAt_cast (o + exprLen E m + exprLen E i + exprLen E a) hblk.right
              (by simp only [List.length_append, hlM, hlI, hlA]; bound_solve))⟩
  | _, _, .letE x b, h => by
      obtain ⟨hlX, tX, hbX, okX⟩ := compileExpr_okAtLT E hE hB hw x h.1
      obtain ⟨hlB, tB, hbB, okB⟩ := compileExpr_okAtLT E hE hB hw b h.2
      exact ⟨fun _ _ _ => by simp [compileExpr, exprLen, codeLet, hlX, hlB, copyFin_length]; bound_solve,
        fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6,
        fun ρ => by have := hbX ρ; have := hbB (.cons (x.eval ρ) ρ); dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; bound_solve,
        fun p offs dst room o hr hblk => by
          simp only [compileExpr, codeLet] at hblk; dsimp only [exprReq] at hr
          exact ExprOKT_letE x b offs dst room o (exprLen E x) (exprLen E b) tX tB (by bound_solve)
            (okX p offs (dst + 1) (room - 1) o (by bound_solve) hblk.left.left)
            (okB p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + exprLen E x) (by bound_solve)
              (blockAt_cast (o + exprLen E x) hblk.left.right (by rw [hlX])))
            (blockAt_cast (o + exprLen E x + exprLen E b) hblk.right
              (by simp only [List.length_append, hlX, hlB]; bound_solve))⟩
  | _, _, .ite c a b, h => by
      obtain ⟨hlC, tC, hbC, okC⟩ := compileExpr_okAtLT E hE hB hw c h.1
      obtain ⟨hlA, tA, hbA, okA⟩ := compileExpr_okAtLT E hE hB hw a h.2.1
      obtain ⟨hlB, tB, hbB, okB⟩ := compileExpr_okAtLT E hE hB hw b h.2.2
      exact ⟨fun _ _ _ => by simp [compileExpr, exprLen, codeIte, hlC, hlA, hlB, iteHead_length]; bound_solve,
        fun ρ => tC ρ + (if c.eval ρ then tA ρ else tB ρ) + 6,
        fun ρ => by
          have := hbC ρ; have := hbA ρ; have := hbB ρ
          have := le_max_left (exprExtra E a ρ) (exprExtra E b ρ)
          have := le_max_right (exprExtra E a ρ) (exprExtra E b ρ)
          dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]
          split_ifs <;> bound_solve,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          obtain ⟨hC', hH, hbr, hB', hj, hA'⟩ := blockAt_codeIte hlC hlB hblk
          exact ExprOKT_ite_at c a b offs dst room o (exprLen E c) (exprLen E a) (exprLen E b) tC tA tB
            (by bound_solve) (okC p offs (dst + 1) (room - 1) o (by bound_solve) hC') hH hbr
            (okB p offs dst room _ (by bound_solve) hB') hj (okA p offs dst room _ (by bound_solve) hA')⟩
  | _, _, .caseOpt e n s, h => by
      obtain ⟨hlE, tE, hbE, okE⟩ := compileExpr_okAtLT E hE hB hw e h.1
      obtain ⟨hlN, tN, hbN, okN⟩ := compileExpr_okAtLT E hE hB hw n h.2.1
      obtain ⟨hlS, tS, hbS, okS⟩ := compileExpr_okAtLT E hE hB hw s h.2.2
      exact ⟨fun _ _ _ => by simp [compileExpr, exprLen, codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; bound_solve,
        fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
        fun ρ => by
          have := hbE ρ; have := caseOptArm_le e hbN hbS ρ
          dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]
          rcases he : e.eval ρ with _ | v <;> simp only [he, Option.elim] at * <;> bound_solve,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          obtain ⟨hE', hH, hbr, hN', hj, hpc, hS', hfin⟩ := blockAt_codeCaseOpt hlE hlN hlS hblk
          exact ExprOKT_caseOpt e n s offs dst room o (exprLen E e) (exprLen E n) (exprLen E s) tE tN tS
            (by bound_solve) (okE p offs (dst + 1) (room - 1) o (by bound_solve) hE') hH hbr
            (okN p offs dst room _ (by bound_solve) hN') hj hpc
            (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by bound_solve) hS') hfin⟩
  | _, _, .caseSum e l r, h => by
      obtain ⟨hlE, tE, hbE, okE⟩ := compileExpr_okAtLT E hE hB hw e h.1
      obtain ⟨hlL, tL, hbL, okL⟩ := compileExpr_okAtLT E hE hB hw l h.2.1
      obtain ⟨hlR, tR, hbR, okR⟩ := compileExpr_okAtLT E hE hB hw r h.2.2
      exact ⟨fun _ _ _ => by simp [compileExpr, exprLen, codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; bound_solve,
        fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
        fun ρ => by
          have := hbE ρ; have := caseSumArm_le e hbL hbR ρ
          dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]
          rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at * <;> bound_solve,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          obtain ⟨hE', hH, hbr, hpcL, hL', hfinL, hj, hpcR, hR', hfinR⟩ := blockAt_codeCaseSum hlE hlL hlR hblk
          exact ExprOKT_caseSum e l r offs dst room o (exprLen E e) (exprLen E l) (exprLen E r) tE tL tR
            (by bound_solve) (okE p offs (dst + 1) (room - 1) o (by bound_solve) hE') hH hbr hpcL
            (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by bound_solve) hL') hfinL hj hpcR
            (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by bound_solve) hR') hfinR⟩

section CompAtLT

variable {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop) {A : AnsPred I}

private theorem genCFHT_ite_at (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : ℕ} {Fb Fc Fd : Env Γ → ℕ}
    (hBc : GFT gb lb rb Fb b) (hC : GenOKCFHT P w M enc A gc lc rc Fc c)
    (hD : GenOKCFHT P w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCFHT P w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Fb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  exact ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; bound_solve,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> bound_solve,
    fun p offs dst room o hr hblk => by
      obtain ⟨hB', hH, hbr, hD', hj, hC'⟩ := blockAt_codeIte hlB hlD hblk
      exact CompOKGHT_ite P b c d offs dst room o lb lc ld tB tC tD (by bound_solve)
        (okB p offs (dst + 1) (room - 1) o (by bound_solve) hB') hH hbr
        (okD p offs dst room _ (by bound_solve) hD') hj (okC p offs dst room _ (by bound_solve) hC')⟩

private theorem genCFHT_caseOpt_at (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs : Gen} {le ln ls re rn rs : ℕ} {Fe Fn : Env Γ → ℕ} {Fs : Env (t :: Γ) → ℕ}
    (hE : GFT ge le re Fe e) (hN : GenOKCFHT P w M enc A gn ln rn Fn n)
    (hS : GenOKCFHT P w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCFHT P w M enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Fe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B) (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  exact ⟨fun offs dst o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; bound_solve,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
    fun ρ => by have := hbE ρ; have := caseOptArm_le e hbN hbS ρ; dsimp only; bound_solve,
    fun p offs dst room o hr hblk => by
      obtain ⟨hE', hH, hbr, hN', hj, hpc, hS', hfin⟩ := blockAt_codeCaseOpt hlE hlN hlS hblk
      exact CompOKGHT_caseOpt P e n s offs dst room o le ln ls tE tN tS (by bound_solve)
        (okE p offs (dst + 1) (room - 1) o (by bound_solve) hE') hH hbr
        (okN p offs dst room _ (by bound_solve) hN') hj hpc
        (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by bound_solve) hS') hfin⟩

private theorem genCFHT_caseSum_at (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v)
    (r : Comp O I (u :: Γ) v) {ge gl gr : Gen} {le ll lr re rl rr : ℕ} {Fe : Env Γ → ℕ}
    {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ}
    (hE : GFT ge le re Fe e) (hL : GenOKCFHT P w M enc A gl ll rl Fl l)
    (hR : GenOKCFHT P w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCFHT P w M enc A (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Fe ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  exact ⟨fun offs dst o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; bound_solve,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
    fun ρ => by have := hbE ρ; have := caseSumArm_le e hbL hbR ρ; dsimp only; bound_solve,
    fun p offs dst room o hr hblk => by
      obtain ⟨hE', hH, hbr, hpcL, hL', hfinL, hj, hpcR, hR', hfinR⟩ := blockAt_codeCaseSum hlE hlL hlR hblk
      exact CompOKGHT_caseSum P e l r offs dst room o le ll lr tE tL tR (by bound_solve)
        (okE p offs (dst + 1) (room - 1) o (by bound_solve) hE') hH hbr hpcL
        (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by bound_solve) hL') hfinL hj hpcR
        (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by bound_solve) hR') hfinR⟩

private theorem asmCompileComp_okAtL_onHT {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hE : ExtOKOnT Uo w M enc B E) (hEC : ExtOKCHaltOn P Uq w M enc A B E (asmExtCodeC sc qc mc))
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCFHT P w M enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S₀)} {t' : Ty S₀} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okAtLT (M := M) (enc := enc) E hE hB hw e he
  have hStatic := fun {Γ' : List (Ty S₀)} {t' : Ty S₀} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (asmExtCodeC sc qc mc) cm' X') (ho : CompOps Uo cm') (hq : QueriesIn Uq cm') =>
    (compileComp_okOnHT P E (asmExtCodeC sc qc mc) hE hEC hB hw hx ho hq).mono fun _ => le_rfl
  revert hO hQ
  induction hX with
  | ret e X h =>
      intro hO _; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
      exact ⟨hl, time, fun ρ => by have := hb ρ; have := h ρ; simp only [compCostAtL, Nat.mul_add, Nat.mul_one] at *; bound_solve,
        fun p offs dst room o hr hblk => CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
  | bind c k Xc _ X _ _ h ihc ihk =>
      intro hO hQ
      refine (genCFHT_bind P c k (fun ρ => B * (match c.pureEval? ρ with | some x => compCostAtL k (.cons x ρ) | none => k.cost) +
        (X ρ - Xc ρ)) (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) fun ρ x hx => ?_).mono fun ρ => ?_
      · have h2 := (h ρ).2 x hx
        rcases hp : c.pureEval? ρ with _ | x0
        · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; bound_solve
        · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx; subst hxx; dsimp only; bound_solve
      · have h1 := (h ρ).1
        rcases hp : c.pureEval? ρ with _ | x0 <;> simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> bound_solve
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hO hQ
      exact (genCFHT_ite_at (B := B) P b c d (hExpr b hO.1) (ihc hO.2.1 hQ.1) (ihd hO.2.2 hQ.2)
        (by bound_solve)).mono fun ρ => by
          have h1 := h ρ; dsimp only [compCostAtL]
          split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> bound_solve
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hO hQ
      exact (genCFHT_caseOpt_at (B := B) P e n s (hExpr e hO.1) (ihn hO.2.1 hQ.1) (ihs hO.2.2 hQ.2)
        (by bound_solve)).mono fun ρ => by
          have h1 := h ρ; dsimp only [compCostAtL]
          rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
            simp only [Nat.mul_add, Nat.mul_one] <;> bound_solve
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hO hQ
      exact (genCFHT_caseSum_at (B := B) P e l r (hExpr e hO.1) (ihl hO.2.1 hQ.1) (ihr hO.2.2 hQ.2)
        (by bound_solve)).mono fun ρ => by
          have h1 := h ρ; dsimp only [compCostAtL]
          rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
            simp only [Nat.mul_add, Nat.mul_one] <;> bound_solve
  | sample s e X h => exact hStatic (.sample s e X h)
  | query g e X h => exact hStatic (.query g e X h)
  | iter n e body Xb Y X hb hY h _ => exact hStatic (.iter n e body Xb Y X hb hY h)
  | findM K l p Xp X hp h _ => exact hStatic (.findM K l p Xp X hp h)
  | anyM K l p Xp X hp h _ => exact hStatic (.anyM K l p Xp X hp h)
  | mapM K l f Xf X hf h _ => exact hStatic (.mapM K l f Xf X hf h)
  | consumeFirstM K l p mk Xp X hp h _ => exact hStatic (.consumeFirstM K l p mk Xp X hp h)
  | foldM K l z f Xf Y X hf hY h _ => exact hStatic (.foldM K l z f Xf Y X hf hY h)

/-- **`concreteExtCodeC sc qc` specialization of `asmCompileComp_okAtL_onHT`** (`35 ≤ B`). -/
theorem concreteCompileComp_okAtL_onHT {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOnT Uo w M enc B E) (hEC : ExtOKCHaltOn P Uq w M enc A B E (concreteExtCodeC sc qc))
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCFHT P w M enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm :=
  asmCompileComp_okAtL_onHT P E sc qc concreteCompMapCfmCode hE hEC (by bound_solve) hw hX hO hQ

end CompAtLT
end BranchDynamicTouched

/-! ## §3. Unified Zero-Query Closers (`KindPhasesHaltInit`, `KindPhasesHaltFin`) -/

section InitAndFin

/-- Unconditional `ShortAnsNonemptyAt` on `MPrimGA ℓ Pt + keyIndSpec S`. -/
theorem shortAnsNonemptyAt_compKind_any {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) := by
  have hPt := (ptWidth_eq_and_le hPtW).2.2
  have hSess := @Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.sessPrimImpl_shortAnsAt
    ℓ Pt _ _ _ _ hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
  have hSessNE : ShortAnsNonemptyAt (_root_.SessionPrim.sessPrimSpec ℓ Pt)
      (CryptoVerification.E2E.Abstract.sessPrimAnsBudget ℓ) := fun sq => by
    obtain ⟨a, ha⟩ := OracleComp.support_nonempty
      (@_root_.SessionPrim.sessPrimImpl ℓ Pt _ _ _ MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam sq)
    exact ⟨a, hSess sq a ha⟩
  have hMp : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) :=
    Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum
      Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_primSpec hSessNE
  have hKi : ShortAnsNonemptyAt (keyIndSpec S) (fun _ : KeyIndQuery S => 2 ^ 20) := fun kq => by
    refine ⟨.noneResp, ?_⟩
    change ShortAnsAt (keyIndSpec S) (fun _ : KeyIndQuery S => 2 ^ 20) kq .noneResp
    rw [shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode SignalPqxdh.KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2; rw [encode_nat_len_eq]; simp [MainSecurity.natToBits]
    bound_solve
  exact Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum hMp hKi

section ZeroQHelpers
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
  {Γ : List (Ty S₀)} {t : Ty S₀}

private structure NoQueriesW (cm : Comp O I Γ t) : Prop where
  run : QueriesIn (fun _ => False) cm

private structure CompOpsW (P : O.Op → Prop) (cm : Comp O I Γ t) : Prop where
  run : CompOps P cm

private theorem gsupp_eq_of_noQueries (A₁ A₂ : AnsPred I) (cm : Comp O I Γ t) (ρ : Env Γ)
    (h0 : QueriesIn (fun _ => False) cm) :
    gsupp I A₁ (wireEval cm ρ) = gsupp I A₂ (wireEval cm ρ) := by
  have hoa := wireEval_allWireQueriesIn cm ρ h0
  have hact : activeAnsPred (fun _ : I.Tag => False) A₁ =
      activeAnsPred (fun _ : I.Tag => False) A₂ := by funext g x y; simp [activeAnsPred]
  rw [gsupp_eq_activeAnsPred A₁ (wireEval cm ρ) hoa,
    gsupp_eq_activeAnsPred A₂ (wireEval cm ρ) hoa, hact]

private def NoQueriesSimple : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .bind c k => NoQueriesSimple c ∧ NoQueriesSimple k
  | _, _, _ => False

private theorem noQueriesSimple_imp_queriesIn :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t),
      NoQueriesSimple cm → QueriesIn (fun _ => False) cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .bind c k, h => ⟨noQueriesSimple_imp_queriesIn c h.1, noQueriesSimple_imp_queriesIn k h.2⟩
  | _, _, .query _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h
  | _, _, .caseSum _ _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h
  | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h
  | _, _, .foldM _ _ _ _, h => h.elim

private theorem compFitsW_of_noQueries {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (A₁ A₂ : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      NoQueriesSimple cm → compFitsW w enc A₁ cm ρ → compFitsW w enc A₂ cm ρ
  | _, _, .ret _, _, _, hf | _, _, .sample _ _, _, _, hf => hf
  | _, _, .bind c k, ρ, h0, hf =>
      ⟨compFitsW_of_noQueries A₁ A₂ c ρ h0.1 hf.1, fun x hx =>
        let hfx := hf.2 x (by rwa [gsupp_eq_of_noQueries A₁ A₂ c ρ (noQueriesSimple_imp_queriesIn c h0.1)])
        ⟨hfx.1, compFitsW_of_noQueries A₁ A₂ k (.cons x ρ) h0.2 hfx.2⟩⟩
  | _, _, .query _ _, _, h0, _ | _, _, .ite _ _ _, _, h0, _ | _, _, .caseOpt _ _ _, _, h0, _
  | _, _, .caseSum _ _ _, _, h0, _ | _, _, .iter _ _ _, _, h0, _ | _, _, .findM _ _ _, _, h0, _
  | _, _, .anyM _ _ _, _, h0, _ | _, _, .mapM _ _ _, _, h0, _ | _, _, .consumeFirstM _ _ _ _, _, h0, _
  | _, _, .foldM _ _ _ _, _, h0, _ => h0.elim

private theorem compXB_of_noQueriesSimple {E : ExtCode O} {EC : ExtCodeC O I} (A₁ A₂ : AnsPred I)
    {cm : Comp O I Γ t} {X : Env Γ → ℕ} (h0 : NoQueriesSimple cm) (hxb : CompXB A₁ E EC cm X) :
    CompXB A₂ E EC cm X := by
  induction hxb with
  | ret e X h => exact .ret e X h
  | sample s e X h => exact .sample s e X h
  | bind c k Xc Xk X _ _ h ihc ihk =>
      exact .bind c k Xc Xk X (ihc h0.1) (ihk h0.2) fun ρ => ⟨(h ρ).1, fun x hx =>
        (h ρ).2 x (by rwa [gsupp_eq_of_noQueries A₁ A₂ c ρ (noQueriesSimple_imp_queriesIn c h0.1)])⟩
  | _ => exact h0.elim

private theorem compFitsW_cast_enc {w : ℕ} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool}
    (heq : enc₁ = enc₂) {A : AnsPred I} {cm : Comp O I Γ t} {ρ : Env Γ}
    (h : compFitsW w enc₁ A cm ρ) : compFitsW w enc₂ A cm ρ := heq ▸ h

private theorem queriesIn_false_imp_zero (cm : Comp O I Γ t)
    (h : QueriesIn (fun _ => False) cm) : cm.queries (fun _ => 1) (fun _ => 0) = 0 := by
  induction cm <;> simp_all [QueriesIn, Comp.queries]

private theorem desSerOK_toG [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel) :
    DesSerOKG I w M enc A pc p lB tB snap bs cm ρ m Rel := by
  rcases h with ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
    fun t' ht' v c' hpc hfd _ => h7 t' ht' v c' hpc hfd⟩

private theorem compOpsW_of_and3 {P : O.Op → Prop} {A B : Prop} {cm : Comp O I Γ t}
    (h : A ∧ B ∧ CompOps P cm) : CompOpsW P cm := ⟨h.2.2⟩

end ZeroQHelpers

private theorem noQueriesW_of_lowerKindC_ret_noOps {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP' : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP' w hw) Γ t}
    {c_orig : Comp (atomicE2EOps ℓ MP'.P MP'.sp.C MP'.sp.K MP'.sp.decT MP'.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {e : Expr (atomicE2EOps ℓ MP'.P MP'.sp.C MP'.sp.K MP'.sp.decT MP'.sp.encT) Γ t}
    (hc : c = HaltedKindSimBase.lowerKindC S ℓ MP' w hw c_orig)
    (horig : c_orig = .ret e) (h0 : ExprOps (fun _ => False) e) : NoQueriesW c := by
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) _ h0
  have heq : c = .ret (HaltedKindSimBase.pureifyExpr e hpure) := by
    rw [hc, horig, lowerKindC_ret, lowerKindE_pure S ℓ MP' w hw e hpure]
  exact ⟨heq ▸ trivial⟩

section PerInstanceIF

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

local notation "nIO0" => sessionIOBound ℓ qep n
local notation "qDR0" => ∑ i ∈ Finset.range qStart, qs i
local notation "qInst0" => Finset.sup (Finset.range qStart) qs
local notation "qTot0" => kindQTot b qStart qs
local notation "J0" => compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
local notation "eW0" => compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
local notation "SR0" => kindSR S ℓ qep n b qStart qs
local notation "W0" => MPrimGA ℓ Pt + keyIndSpec S
local notation "ans0" => ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
local notation "QCS0" => CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) nIO0
local notation "WOK0" => RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO0 +
  modelRAMTimeByKind S ℓ qep b qStart qs nIO0)) nIO0
local notation "EM" t:arg => compFullEMF ℓ Pt w (extraTblOfTwoOps t)
local notation "EC" q:arg => concreteExtCodeC (O := atomicPureOps ℓ Pt)
  (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) (CompKindQueryCodecSpec.qc q)
local notation "sE0" => @sEnc (atomicSig ℓ Pt) _
local notation "RK0" => haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR0 qInst0

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem mkZeroQ_extOKCHaltOn (twoOps : TwoUncoveredInlineOps ℓ Pt w) (qcs : QCS0)
    {A : AnsPred J0} :
    ExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) A 35 (EM twoOps) (EC qcs) := by
  refine asmExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (fun _ => False) (E := EM twoOps) (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    qcs.qc concreteCompMapCfmCode (by decide) ?_ (fun _ h => h.elim)
    (concreteCompMapCfmCode_okHT _ le_rfl)
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) _ _ hWin.1 rfl

private theorem zeroQuery_phaseHalt_core (twoOps : TwoUncoveredInlineOps ℓ Pt w) (qcs : QCS0)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {β : Type}
    (cm : Comp (atomicPureOps ℓ Pt) J0 Γ t) (pc : PhaseCode)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop) (fuel cCap wCap : ℕ) (X : Env Γ → ℕ)
    (hNoQ : QueriesIn (fun _ => False) cm)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) cm)
    (hXB : CompXB qcs.A (EM twoOps) (EC qcs) cm X)
    (hRoom : compReq (EM twoOps) (EC qcs) cm ≤ pc.room) (hXle : X ρ ≤ pc.xMax)
    (hFuel : pc.tPre + (35 * cm.cost + pc.xMax) + pc.tSuf + 1 ≤ fuel)
    (hDS : DesSerOKG J0 w RAMMacros.none sE0 qcs.A pc (compilePhase w (EM twoOps) (EC qcs) pc cm)
      (compLen (EM twoOps) (EC qcs) cm) (35 * cm.cost + pc.xMax) snap bs cm ρ m Rel)
    (hFits : compFitsW w sE0 qcs.A cm ρ)
    (hTchChal : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W0 ans0)
        (ramRunPhase (spec := W0) w RAMMacros.none (compilePhase w (EM twoOps) (EC qcs) pc cm)
          fuel snap bs) → ∀ a ∈ c_end.touched, a < SR0)
    (hHaltsAt : GenOKCClean (ShortAnsAt (wireSpec J0) (ans0 ∘ (eW0).toQ)) w RAMMacros.none sE0 qcs.A 35
        (compileComp w (EM twoOps) (EC qcs) cm) (compLen (EM twoOps) (EC qcs) cm)
        (compReq (EM twoOps) (EC qcs) cm) X cm →
      RAMPhaseHaltsAt W0 w RAMMacros.none (compilePhase w (EM twoOps) (EC qcs) pc cm)
        fuel fuel SR0 ans0 post snap bs)
    (hCnt : cm.queries wtC (fun _ => 0) ≤ cCap)
    (hWConst : cm.queries wtConst (fun _ => 0) ≤ wCap)
    (hWIO : cm.queries (wtIO (S := S)) (fun _ => 0) ≤ 0) :
    let P := compilePhase w (EM twoOps) (EC qcs) pc cm
    RAMPhaseHaltsStepAt W0 w P fuel fuel SR0 ans0 (fun t => ∀ a ∈ t, a < SR0) post snap bs ∧
    RAMPhaseCanonQueriesWhere W0 w (kindQBufOK S) P fuel ans0 snap bs ∧
    RAMPhaseMPrimCountAt W0 w P fuel cCap ans0 snap bs ∧
    RAMPhaseMPrimWordsAt W0 w P fuel wCap ans0 snap bs := by
  intro P
  have hE_ok := compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J0)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hgClean := concreteCompileComp_cleanOn_on (ShortAnsAt (wireSpec J0) (ans0 ∘ (eW0).toQ))
    (EM twoOps) (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    hE_ok hsc_ok (fun _ h => h.elim) (by decide) (hw_35 hWin) hXB hOps hNoQ
  have htB : 35 * cm.cost + X ρ ≤ 35 * cm.cost + pc.xMax := Nat.add_le_add_left hXle _
  have hGenCan := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt (wireSpec J0) (ans0 ∘ (eW0).toQ)) (Q := fun _ _ => False) (qBufOK := fun _ _ => False)
    (EM twoOps) (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    hE_ok hsc_ok (fun _ h => h.elim) (by decide) (hw_35 hWin) hXB hOps hNoQ
  have hCanFalse : RAMPhaseCanonQueriesWhere W0 w (fun _ _ => False) P fuel ans0 snap bs :=
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW0 ans0 w sE0 qcs.A (fun _ _ => False)
      (fun _ _ => False) pc cm hGenCan hRoom (35 * cm.cost + pc.xMax) fuel snap bs ρ
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost cm ρ)) hXle)
      m Rel hFits (wireQDom_of_queriesIn J0 cm ρ hNoQ) hDS
  have hCleanWC (wt : (J0).Tag → ℕ) {Bwt : ℕ} (hBwt : cm.queries wt (fun _ => 0) ≤ Bwt) :
      WCost (ShortAnsAt (wireSpec J0) (ans0 ∘ (eW0).toQ)) (fun q => wt q.1)
        (ramRunPhase (spec := wireSpec J0) w RAMMacros.none P fuel snap bs) Bwt :=
    wCost_mono (phase_clean_wCost (ShortAnsAt (wireSpec J0) (ans0 ∘ (eW0).toQ)) hgClean pc hRoom
      fuel snap bs ρ htB hFuel hDS hFits
      (wireEval_queriesWithin qcs.A (fun _ _ => True) wt (fun _ => 0) cm ρ
        (compQFit_true qcs.A cm ρ))) hBwt
  refine ⟨ramPhaseHaltsStepAt_mono_post W0 (fun _ _ h => h.1)
      (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W0 (hwPos hWin)
        (shortAnsNonemptyAt_compKind_any S ℓ MP hPtW) le_rfl (hHaltsAt hgClean) hTchChal),
    ramPhaseCanonQueriesWhere_mono W0 (fun _ _ h => h.elim) hCanFalse, ?_, ?_⟩
  · intro c₀ hload
    have h2 := wCost_simulateQ_wireIso eW0 (fun q a ha => (shortAnsAt_wireIso_iff eW0 ans0 q a).1 ha)
      (fun q => wtInl_toQ_le_wtC q.1 q.2) _ cCap (by simpa [ramRunPhase, hload] using hCleanWC wtC hCnt)
    rw [← ramRunWithin_transport eW0] at h2
    exact ramMPrimCountAt_of_wCost ans0 wtInl wtInl_head w P fuel fuel cCap c₀ h2
  · let wtW := compKindWireWt S (mpArgsOfBundle MP) (hwPos hWin) wtConst (wtIOScaled nIO0)
    rw [← Nat.add_zero wCap]
    exact ramPhaseMPrimWordsAt_of_split_wCost_wireIso eW0 ans0 wtW w P fuel snap bs
      wtConst (wtIOScaled nIO0) (fun g x => by
        show compKindWireWt S (mpArgsOfBundle MP) (hwPos hWin) wtConst (wtIOScaled nIO0)
          ((compKindBij S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ g x) ≤
          wtConst g + wtIOScaled nIO0 g
        rw [compKindWireWt_toQ])
      (ramPhaseCanonQueriesWhere_mono W0 (fun _ _ h => h.elim) hCanFalse)
      wCap 0 (hCleanWC wtConst hWConst)
      (hCleanWC (wtIOScaled nIO0) ((queries_wtIOScaled_le cm nIO0 0 hWIO).trans (Nat.mul_zero _).le))

private theorem kindPhasesHaltInit_gen (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w sE0 35 (extraTblOfTwoOps twoOps)) (qcs : QCS0)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) J0 (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool .bool) (rc : RedCode)
    (f0 f1 Δ cInit wInit : ℕ) (Reach : ℕ → Rk.σ.denote → Prop)
    (hInitPC : rc.init = CompGameDesSer.compInitPC ℓ w Pt (hwPos hWin) (compNatFB nIO0) (compNatHB nIO0)
      (compReq (EM twoOps) (EC qcs) Rk.init) kindXI (compLen (EM twoOps) (EC qcs) Rk.init)
      (compNatTDI w) compNatTSI)
    (hxI : rc.init.xMax = kindXI) (hRoom : compReq (EM twoOps) (EC qcs) Rk.init ≤ rc.init.room)
    (hNoQS : NoQueriesSimple Rk.init)
    (hOpsI : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk.init)
    (hXB_init : ∃ XI, CompXB qcs.A (EM twoOps) (EC qcs) Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax)
    (hLayI : LayoutOK (compNatFB nIO0) (compNatHB nIO0) 3 (compReq (EM twoOps) (EC qcs) Rk.init))
    (hNatWI : NatWidthOK w (compNatHB nIO0) Δ qTot0 compNatTSI)
    (hB_init : Hmax (compNatHB nIO0) Δ qTot0 + compNatTSI ≤ SR0)
    (hΔI : compNatTDI w + (35 * Rk.init.cost + kindXI) ≤ Δ)
    (hCntI : Rk.init.queries wtC (fun _ => 0) ≤ cInit)
    (hWConstI : Rk.init.queries wtConst (fun _ => 0) ≤ wInit)
    (hWIOI : Rk.init.queries (wtIO (S := S)) (fun _ => 0) ≤ 0) :
    let ws := kindWire S ℓ Pt
    let R_base := withKindFuels (compileRedB 35 w (EM twoOps) (EC qcs) Rk rc) [f0, f1]
    let InvSim := InvN w sE0 (compNatHB nIO0) Δ qTot0 Rk.σ
    (∀ v ∈ gsupp J0 qcs.A (wireEval Rk.init (.cons () .nil)), Reach qTot0 v.2) →
    compFitsW w sE0 qcs.A Rk.init (.cons () .nil) →
    DesSerOK J0 w RAMMacros.none sE0 rc.init (compilePhase w (EM twoOps) (EC qcs) rc.init Rk.init)
      (compLen (EM twoOps) (EC qcs) Rk.init) (35 * Rk.init.cost + rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvSim qTot0 p.2 q.2) →
    RAMPhaseHaltsStepAt W0 w R_base.initP R_base.tInit R_base.tInit SR0 ans0
      (fun t => ∀ a ∈ t, a < SR0) (fun _ snap₀ => ∃ s₀, InvSim qTot0 snap₀ s₀ ∧ Reach qTot0 s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W0 w (kindQBufOK S) R_base.initP R_base.tInit ans0
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt W0 w R_base.initP R_base.tInit cInit ans0
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W0 w R_base.initP R_base.tInit wInit ans0
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro ws R_base InvSim hReachI hFitsI hDSI
  have hNoQ := noQueriesSimple_imp_queriesIn Rk.init hNoQS
  obtain ⟨XI, hXBI, hXI_le⟩ := hXB_init
  have hET := compFullEMF_twoOps_extOKOnT_cap_aEnc ℓ Pt hWin.1 (by decide) RAMMacros.none twoOps hTwoOKT
  obtain ⟨hlBI, timeI, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT rc.init
    (compileComp_okOnHT (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (EM twoOps) (EC qcs) hET (mkZeroQ_extOKCHaltOn S ℓ MP qep w n hWin twoOps qcs)
      (by decide) (hw_35 hWin) hXBI hOpsI hNoQ) hRoom
  have hTchWire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J0) (ans0 ∘ (eW0).toQ))
        (ramRunPhase (spec := wireSpec J0) w RAMMacros.none R_base.initP R_base.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ())) → ∀ a ∈ c_end.touched, a < SR0 := fun ho => by
    change some (_, _) ∈ supportWhere _ (ramRunPhase (spec := wireSpec J0) w RAMMacros.none
      (compilePhase w (EM twoOps) (EC qcs) rc.init Rk.init) R_base.tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode ())) at ho
    unfold compilePhase at ho hokI
    have htime' : timeI (.cons () .nil) ≤ 35 * Rk.init.cost + kindXI := by
      rw [← hxI]; exact (htimeI _).trans (Nat.add_le_add_left hXI_le _)
    rw [hInitPC] at ho hokI hlBI
    exact compInitPC_touched_where (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (hwPos hWin) RAMMacros.none qcs.A (compNatFB nIO0) (compNatHB nIO0) 3
      (compReq (EM twoOps) (EC qcs) Rk.init) Δ qTot0 kindXI (compLen (EM twoOps) (EC qcs) Rk.init)
      (35 * Rk.init.cost + kindXI) (compNatTDI w) compNatTSI hB_init _ hlBI Rk.init hNatWI hLayI
      hΔI le_rfl le_rfl (BitCodec.encode ()) rfl htime' (sEnc_eq_aEnc ℓ Pt ▸ hFitsI) hokI R_base.tInit ho
  let ATrue : AnsPred J0 := fun _ _ _ => True
  have hPhaseI : Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none sE0 ATrue
      R_base.initP R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init
      (.cons () .nil) id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvSim qTot0 p.2 q.2) := by
    have hFitsA := compFitsW_cast_enc (sEnc_eq_aEnc ℓ Pt)
      (compFitsW_of_noQueries qcs.A ATrue Rk.init (.cons () .nil) hNoQS hFitsI)
    have hDSA : DesSerOK J0 w RAMMacros.none (aEnc ℓ Pt) rc.init
        (compilePhase w (EM twoOps) (EC qcs) rc.init Rk.init) (compLen (EM twoOps) (EC qcs) Rk.init)
        (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (BitCodec.encode ())
        (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN w (aEnc ℓ Pt) (compNatHB nIO0) Δ qTot0 Rk.σ qTot0 p.2 q.2) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hDSI
    rw [sEnc_eq_aEnc ℓ Pt]
    exact phaseOK_of_genOKC (compileComp_okOnHT
      (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) (EM twoOps) (EC qcs) hET
      (mkZeroQ_extOKCHaltOn S ℓ MP qep w n hWin twoOps qcs) (by decide) (hw_35 hWin)
      (compXB_of_noQueriesSimple qcs.A ATrue hNoQS hXBI) hOpsI hNoQ).toGenOKC
      rc.init hRoom _ _ _ hXI_le _ _ hDSA hFitsA
  exact zeroQuery_phaseHalt_core S ℓ MP qep w n hWin b qStart qs twoOps qcs hPtW Rk.init rc.init
    (RAMSnapshot.empty numRegs) (BitCodec.encode ()) (.cons () .nil) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvSim qTot0 p.2 q.2)
    (fun _ snap₀ => ∃ s₀, InvSim qTot0 snap₀ s₀ ∧ Reach qTot0 s₀)
    R_base.tInit cInit wInit XI hNoQ hOpsI hXBI hRoom hXI_le le_rfl (desSerOK_toG hDSI) hFitsI
    (fun hmem => touched_wireIso eW0 ans0 (fun {out} {c_end} => hTchWire) hmem)
    (fun _ => ramPhaseHaltsAt_of_phaseOK_wireIso eW0 w RAMMacros.none sE0 ATrue R_base.initP
      R_base.tInit R_base.tInit SR0 ans0 (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init
      (.cons () .nil) id _ _ hPhaseI (fun _ _ _ _ => trivial)
      ((queriesIn_false_imp_zero Rk.init hNoQ).symm ▸ Nat.zero_le _)
      (fun _ ho _ _ hsome => by subst hsome; exact hTchWire ho)
      (fun _ snap₀ v _ hv ⟨_, hInv⟩ => ⟨v.2, hInv, hReachI v (by
        rw [gsupp_eq_of_noQueries qcs.A ATrue Rk.init (.cons () .nil) hNoQ]
        exact Computational.Proofs.WordRAM.Form1.PhaseOKGHalts.supportWhere_subset_gsupp
          ATrue _ (fun _ _ _ _ => trivial) _ hv)⟩))
    hCntI hWConstI hWIOI

private theorem kindPhasesHaltFin_gen (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w sE0 35 (extraTblOfTwoOps twoOps)) (qcs : QCS0)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hW : WOK0)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) J0 (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool .bool) (rc : RedCode) (xF f0 f1 Δ cFin wFin : ℕ)
    (InvSim : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop) (Reach : ℕ → Rk.σ.denote → Prop)
    (hInvEq : InvSim = InvN w sE0 (compNatHB nIO0) Δ qTot0 Rk.σ) (hxF : rc.fin.xMax = xF)
    (hFinPC : rc.fin = CompGameDesSer.compFinishPC ℓ w Pt (hwPos hWin) (compNatFB nIO0)
      (compReq (EM twoOps) (EC qcs) Rk.finish) xF (compLen (EM twoOps) (EC qcs) Rk.finish)
      (compNatTDF w) compNatTSF 3)
    (hRoom : compReq (EM twoOps) (EC qcs) Rk.finish ≤ rc.fin.room)
    (hNoQ_box : NoQueriesW Rk.finish)
    (hOpsF_box : CompOpsW (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk.finish)
    (hXB_fin : ∃ XF0, CompXB qcs.A (EM twoOps) (EC qcs) Rk.finish XF0 ∧ ∀ ρ, XF0 ρ ≤ rc.fin.xMax)
    (hLayF : LayoutOK (compNatFB nIO0) (compNatHB nIO0) 3 (compReq (EM twoOps) (EC qcs) Rk.finish))
    (hB_fin : compNatHB nIO0 + 2 * max ((qTot0 + 1) * Δ)
      (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF ≤ SR0)
    (hCntF : Rk.finish.queries wtC (fun _ => 0) ≤ cFin)
    (hWConstF : Rk.finish.queries wtConst (fun _ => 0) ≤ wFin)
    (hWIOF : Rk.finish.queries (wtIO (S := S)) (fun _ => 0) ≤ 0) :
    let ws := kindWire S ℓ Pt
    let R_base := withKindFuels (compileRedB 35 w (EM twoOps) (EC qcs) Rk rc) [f0, f1]
    (∀ m snap s bOut, m ≤ qTot0 → InvSim m snap s → Reach m s →
      compFitsW w sE0 qcs.A Rk.finish (.cons s (.cons bOut .nil))) →
    (∀ m snap s bOut, m ≤ qTot0 → InvSim m snap s → Reach m s →
      DesSerOKG J0 w RAMMacros.none sE0 qcs.A rc.fin
        (compilePhase w (EM twoOps) (EC qcs) rc.fin Rk.finish) (compLen (EM twoOps) (EC qcs) Rk.finish)
        (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
        (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o)) →
    ∀ m snap s (b_out : Bool), m ≤ qTot0 → InvSim m snap s → Reach m s →
      (∀ a ∈ snap.touched, a < SR0) →
      RAMPhaseHaltsStepAt W0 w R_base.finishP R_base.tFin R_base.tFin SR0 ans0
        (fun t => ∀ a ∈ t, a < SR0) (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W0 w (kindQBufOK S) R_base.finishP R_base.tFin ans0 snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W0 w R_base.finishP R_base.tFin cFin ans0 snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W0 w R_base.finishP R_base.tFin wFin ans0 snap (BitCodec.encode b_out) := by
  dsimp only; intro hFitsF hDSF m snap s b_out hm hInv hReach hMem
  let R_base := withKindFuels (compileRedB 35 w (EM twoOps) (EC qcs) Rk rc) [f0, f1]
  let ρF : Env [Rk.σ, .bool] := .cons s (.cons b_out .nil)
  obtain ⟨XF0, hXBF, hXF_le⟩ := hXB_fin
  have hfits_here := hFitsF m snap s b_out hm hInv hReach
  have hds_here := hDSF m snap s b_out hm hInv hReach
  have hET := compFullEMF_twoOps_extOKOnT_cap_aEnc ℓ Pt hWin.1 (by decide) RAMMacros.none twoOps hTwoOKT
  obtain ⟨hlBF, timeF, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT rc.fin
    (compileComp_okOnHT (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (EM twoOps) (EC qcs) hET (mkZeroQ_extOKCHaltOn S ℓ MP qep w n hWin twoOps qcs)
      (by decide) (hw_35 hWin) hXBF hOpsF_box.run hNoQ_box.run) hRoom
  obtain ⟨hFitsIO, hFitsSR, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hlen1 : (BitCodec.encode b_out).length ≤ nIO0 :=
    le_trans (by cases b_out <;> decide : (BitCodec.encode b_out).length ≤ 1)
      (le_trans (by decide : 1 ≤ 512) (HaltedCompBounds.five12_le_sessionIOBound ℓ qep n))
  have hInvA : InvN w (aEnc ℓ Pt) (compNatHB nIO0) Δ qTot0 Rk.σ m snap s := by
    rw [← sEnc_eq_aEnc ℓ Pt, ← hInvEq]; exact hInv
  have hTchChal : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W0 ans0)
        (ramRunPhase (spec := W0) w RAMMacros.none R_base.finishP R_base.tFin snap (BitCodec.encode b_out)) →
      ∀ a ∈ c_end.touched, a < SR0 := fun hmem =>
    touched_wireIso eW0 ans0 (fun {out} {c_end} hmemW => by
      change some (out, c_end) ∈ supportWhere _ (ramRunPhase (spec := wireSpec J0) w RAMMacros.none
        (compilePhase w (EM twoOps) (EC qcs) rc.fin Rk.finish) R_base.tFin snap (BitCodec.encode b_out)) at hmemW
      unfold compilePhase at hmemW hokF
      have hB_fin' : compNatHB nIO0 + 2 * max ((qTot0 + 1) * Δ)
          (compNatTDF w + (35 * Rk.finish.cost + xF)) + compNatTSF ≤ SR0 := by rw [← hxF]; exact hB_fin
      have htime' : timeF ρF ≤ 35 * Rk.finish.cost + xF := by
        rw [← hxF]; exact (htimeF ρF).trans (Nat.add_le_add_left (hXF_le ρF) _)
      rw [hFinPC] at hmemW hokF hlBF
      exact compFinishPC_touched_where_flex (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
        (hwPos hWin) RAMMacros.none qcs.A (compNatFB nIO0) (compNatHB nIO0) 3
        (compReq (EM twoOps) (EC qcs) Rk.finish) Δ qTot0 xF (compLen (EM twoOps) (EC qcs) Rk.finish)
        (35 * Rk.finish.cost + xF) (compNatTDF w) compNatTSF hB_fin' _ hlBF Rk.finish hm
        (fits_mono hB_fin' hFitsSR) hLayF (by unfold compNatTDF; bound_solve) le_rfl snap hMem hInvA
        (BitCodec.encode b_out) rfl (compNat_inOK (hwPos hWin) hFitsIO hlen1) htime'
        (sEnc_eq_aEnc ℓ Pt ▸ hfits_here) hokF R_base.tFin hmemW) hmem
  exact zeroQuery_phaseHalt_core S ℓ MP qep w n hWin b qStart qs twoOps qcs hPtW Rk.finish rc.fin
    snap (BitCodec.encode b_out) ρF id (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o)
    (fun _ _ => True) R_base.tFin cFin wFin XF0 hNoQ_box.run hOpsF_box.run hXBF hRoom (hXF_le ρF)
    le_rfl hds_here hfits_here hTchChal
    (fun hgF_clean => ramPhaseHaltsAt_mono le_rfl le_rfl (fun _ _ _ => trivial)
      (ramPhaseHaltsAt_of_clean_wireIso eW0 ans0 (fun _ _ h => h) hgF_clean rc.fin hRoom
        R_base.tFin SR0 snap (BitCodec.encode b_out) ρF (Nat.add_le_add_left (hXF_le ρF) _) le_rfl
        hds_here hfits_here hTchChal (post := fun _ _ => True) fun _ _ _ _ _ => trivial))
    hCntF hWConstF hWIOF

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem rk_init_noQueries : NoQueriesSimple (RK0).init := by
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart qDR0 qInst0
  rw [hI]
  change NoQueriesSimple (HaltedKindSimBase.lowerKindC S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil)))))
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  exact ⟨⟨trivial, trivial⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem rk_finish_noQueriesW : NoQueriesW (RK0).finish :=
  noQueriesW_of_lowerKindC_ret_noOps S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR0 qInst0).2.2
    rfl (finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
      (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
      (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT) S
      (onlineClampedBudget b) qStart)

section
attribute [local irreducible] wireEval gsupp

/-- **`KindPhasesHaltInit` (`H9a`)** at `twoOps := compTwoOpsInst` and **arbitrary `qcs`**. -/
theorem kindPhasesHaltInit (qcs : QCS0)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hW : WOK0) :
    KindReachInitOK S ℓ MP qep w n hWin b qStart qs qcs →
    KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs →
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs →
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs :=
  kindPhasesHaltInit_gen S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35) qcs hPtW RK0
    (kindNatRC S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (kindF0 S ℓ MP qep w n hWin b qStart qs) (kindF1 ℓ qep n b)
    (kindΔ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (cInitK S ℓ MP qep b qStart qs) (wInitK S ℓ MP qep b qStart qs)
    (kindReach S ℓ MP qep w n hWin b qStart qs) rfl rfl
    (kindNatRC_compReq_room S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs).1
    (rk_init_noQueries S ℓ MP qep w hWin b qStart qs)
    (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w nIO0 hWin b qStart qs hW).1
    (kindNatRC_xb_init S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW (compTwoOpsInst ℓ Pt w hWin) qcs).1
    (AutoCompHaltedKindP6Base.kindNatWidthOK_init S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs hW)
    ((Nat.add_le_add_left (by unfold compNatTSI compNatTSS; bound_solve) _).trans
      (kind_heap_ceilings_lt_sR S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs).1.le)
    (kindΔ_init_le S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (Rk_init_queries_wtC_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR0 qInst0)
    (Rk_init_queries_wtW_le S ℓ qep w hWin b qStart (MP' := mpArgsOfBundle MP) (qDR := qDR0)
      (qInst := qInst0) wtConst 21800)
    (rk_init_queries_wtIO_zero S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR0 qInst0).le

end

/-- **`KindPhasesHaltFin` (`H9c`)** at `twoOps := compTwoOpsInst` and **arbitrary `qcs`**. -/
theorem kindPhasesHaltFin (qcs : QCS0)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hW : WOK0) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs →
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs →
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs :=
  kindPhasesHaltFin_gen S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35) qcs hPtW hW RK0
    (kindNatRC S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (kindXF (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR0 qInst0).kindRed.finish.cost)
    (kindF0 S ℓ MP qep w n hWin b qStart qs) (kindF1 ℓ qep n b)
    (kindΔ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (cFinK S ℓ MP qep b qStart qs) (wFinK S ℓ MP qep b qStart qs)
    (kindInvN S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (kindReach S ℓ MP qep w n hWin b qStart qs) rfl rfl rfl
    (kindNatRC_compReq_room S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs).2.2
    (rk_finish_noQueriesW S ℓ MP qep w hWin b qStart qs)
    (compOpsW_of_and3 (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w nIO0 hWin b qStart qs hW))
    (kindNatRC_xb_finish_all S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs)
    (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW (compTwoOpsInst ℓ Pt w hWin) qcs).2.2
    (kind_heap_ceilings_lt_sR S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs).2.le
    (Rk_finish_queries_wtC_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR0 qInst0)
    (Rk_finish_queries_wtW_le S ℓ qep w hWin b qStart (MP' := mpArgsOfBundle MP) (qDR := qDR0)
      (qInst := qInst0) wtConst 21800)
    (rk_finish_queries_wtIO_zero S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR0 qInst0).le

end PerInstanceIF
end InitAndFin

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
