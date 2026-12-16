/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Cost / fuel / extra-cost fields of `HaltedKindRedCodeResidualWide` (`HaltedKindCostInst`, ADV, #66)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst

open scoped BigOperators
open _root_.MainSecurity (BitCodec GameWireCodec LawfulBitCodec RAMWordWindow stepFuel)
open _root_.ReductionDsl (bits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (bhE2ECostBudgetMin bhE2ECostBudgetByKindN)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB (redsHalted_kindRed_handle_cost_ge)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (compNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle
  redsHalted_kindRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compKindAnsPred_active_finite
  compXB_exactX_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat
  haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (cStepKC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatRC_phaseOverhead_bounds compNatTDF compNatTDI compNatTDS compNatTSF compNatTSI compNatTSS
  two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (TwoUncoveredInlineOps
  extraTblOfTwoOps CompKindQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)

@[expose] def qDRof (qStart : ℕ) (qs : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range qStart, qs i
@[expose] def qInstOf (qStart : ℕ) (qs : ℕ → ℕ) : ℕ := Finset.sup (Finset.range qStart) qs

/-! ## §1. `cw_caps_le` with maximal admissible choices -/

section CwCaps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
  (qs : ℕ → ℕ)

abbrev rOrigB :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
    b qStart (qDRof qStart qs) (qInstOf qStart qs)).kindRed

@[expose] def cInitK : ℕ := (rOrigB S ℓ MP qep b qStart qs).init.cost
@[expose] def cFinK : ℕ := (rOrigB S ℓ MP qep b qStart qs).finish.cost
@[expose] def cStepKK : Fin 2 → ℕ :=
  cStepKC S ℓ (mpArgsOfBundle MP) qep b qStart (qDRof qStart qs) (qInstOf qStart qs)
@[expose] def wInitK : ℕ := 21800 * cInitK S ℓ MP qep b qStart qs
@[expose] def wFinK : ℕ := 21800 * cFinK S ℓ MP qep b qStart qs
@[expose] def wStepKK (k : Fin 2) : ℕ :=
  21800 * cStepKK S ℓ MP qep b qStart qs k + 16 * (sessionIOBound ℓ qep n + 1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem cStepKK_zero :
    cStepKK S ℓ MP qep b qStart qs 0 = (rOrigB S ℓ MP qep b qStart qs).handle.cost := by
  simp [cStepKK, cStepKC]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem cStepKK_one :
    cStepKK S ℓ MP qep b qStart qs 1 =
      min (rOrigB S ℓ MP qep b qStart qs).handle.cost
        (2 * bits (onlineClampedBudget b).q_total + 1610) := by
  simp [cStepKK, cStepKC]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem cw_caps_le_inst :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_on := onlineClampedBudget b
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    cInitK S ℓ MP qep b qStart qs ≤ R_orig.init.cost ∧
    cFinK S ℓ MP qep b qStart qs ≤ R_orig.finish.cost ∧
    cStepKK S ℓ MP qep b qStart qs 0 ≤ R_orig.handle.cost ∧
    cStepKK S ℓ MP qep b qStart qs 1 ≤ min R_orig.handle.cost (2 * bits b_on.q_total + 1610) ∧
    wInitK S ℓ MP qep b qStart qs ≤ 21800 * R_orig.init.cost ∧
    wFinK S ℓ MP qep b qStart qs ≤ 21800 * R_orig.finish.cost ∧
    wStepKK S ℓ MP qep n b qStart qs 0 ≤ 21800 * R_orig.handle.cost + 16 * (nIO + 1) ∧
    wStepKK S ℓ MP qep n b qStart qs 1 ≤
      21800 * min R_orig.handle.cost (2 * bits b_on.q_total + 1610) + 16 * (nIO + 1) := by
  intro nIO qDR qInst b_on R_orig
  have h0 := cStepKK_zero S ℓ MP qep b qStart qs
  have h1 := cStepKK_one S ℓ MP qep b qStart qs
  exact ⟨le_rfl, le_rfl, h0.le, h1.le, le_rfl, le_rfl,
    by simp only [wStepKK, h0]; exact le_rfl, by simp only [wStepKK, h1]; exact le_rfl⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem handle_words_le_wStepKK (k : Fin 2) (rIO : ℕ)
    (hIO : rIO ≤ 16 * (sessionIOBound ℓ qep n + 1)) :
    21800 * cStepKC S ℓ (mpArgsOfBundle MP) qep b qStart (qDRof qStart qs) (qInstOf qStart qs) k +
      rIO ≤ wStepKK S ℓ MP qep n b qStart qs k := by
  unfold wStepKK cStepKK; omega

end CwCaps

/-! ## §2. Fuel & `xb_step` helpers -/

theorem le_stepFuel_two {ιG : Type} {G : OracleSpec ιG} (w' tStep f0 f1 x : ℕ)
    (game : GameWireCodec G) (t : G.Domain) (hT : x ≤ tStep)
    (hK : x ≤ [f0, f1].getD (game.kind t) tStep) :
    x ≤ stepFuel w' tStep [f0, f1] game t := by
  simp only [stepFuel]; exact le_min hT (hK.trans (Nat.le_add_right _ _))

section XbStep

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem xb_step_exactX (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | A g x y }.Finite)
    (E : ExtCode (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (EC : ExtCodeC (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    CompXB A E EC Rk.handle (exactX A E EC Rk.handle) :=
  compXB_exactX_on A E EC hA _
    (haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart _ _).handle

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem active_finite_of_le_compKindAnsPred (hLaw : LawfulBitCodec Pt) (cap : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hle : ∀ g x y, A g x y → compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) cap g x y) :
    ∀ g, e2eActiveTag g → ∀ x, { y | A g x y }.Finite := fun g hg x =>
  (compKindAnsPred_active_finite (cap := cap) hLaw (mpArgsOfBundle MP) (hwPos hWin) g hg x).subset
    fun y hy => hle g x y hy

end XbStep

/-! ## §3. The Wide residual at `kindNatRC` -/

@[expose] def kindXI : ℕ := 50000000
@[expose] def kindXS (cHandleOrig nIO : ℕ) : ℕ := 51000 * cHandleOrig + 285 * (nIO + 1)
@[expose] def kindXF (cFinishOrig : ℕ) : ℕ := 250 * cFinishOrig + 50000000

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

@[expose] def kindNatRC : RedCode :=
  compNatRC (hwFour hWin) (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) kindXI
    (kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost
      (sessionIOBound ℓ qep n))
    (kindXF (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.finish.cost)
    (compNatTDI w) compNatTSI (compNatTDS w (sessionIOBound ℓ qep n)) (compNatTSS ℓ) (compNatTDF w)
    compNatTSF

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem kindNatRC_overheads :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    phaseOverhead rc.init + phaseOverhead rc.fin ≤ 250 * R_orig.finish.cost + 100000592 ∧
    phaseOverhead rc.step ≤ 60500 * R_orig.handle.cost + 532 * (nIO + 1) := by
  intro nIO qDR qInst R_orig rc
  have hH := redsHalted_kindRed_handle_cost_ge (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qDR qInst
  obtain ⟨h1, h2⟩ := compNatRC_phaseOverhead_bounds (hwFour hWin) hWin.2
    (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst) qep n kindXI
    (kindXS R_orig.handle.cost nIO) (kindXF R_orig.finish.cost)
  dsimp only [nIO, qDR, qInst, R_orig, rc] at *
  exact ⟨h1.trans (by unfold kindXI kindXF; omega), h2.trans (by unfold kindXS; omega)⟩

@[expose] def kindF0 : ℕ :=
  35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle.cost +
    60500 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost +
    533 * (sessionIOBound ℓ qep n + 1)

@[expose] def kindF1 : ℕ :=
  35 * (122 * (2 * bits (onlineClampedBudget b).q_total + 1610)) +
    60500 * (2 * bits (onlineClampedBudget b).q_total + 1610) + 450 * (sessionIOBound ℓ qep n + 1)

@[expose] def kindXFw : ℕ :=
  2 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * (sessionIOBound ℓ qep n + 1))

@[expose] def kindXa : ℕ := 533 * (sessionIOBound ℓ qep n + 1)
@[expose] def kindXb : ℕ := 450 * (sessionIOBound ℓ qep n + 1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kind_params_kindNatRC :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    35 * 122 + 60500 + 250 ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.fin ≤
        250 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + kindXFw ℓ qep n b qStart qs ∧
      kindF0 S ℓ MP qep w n hWin b qStart qs ≤ 35 * Rk.handle.cost + 60500 * R_orig.handle.cost +
        kindXa ℓ qep n ∧
      kindF1 ℓ qep n b ≤ 35 * (122 * (2 * bits b_on.q_total + 1610)) +
        60500 * (2 * bits b_on.q_total + 1610) + kindXb ℓ qep n ∧
      kindXFw ℓ qep n b qStart qs ≤ 2 * ((qTot + 1) * (nIO + 1)) + 0 ∧
      kindXa ℓ qep n ≤ 533 * (nIO + 1) ∧
      kindXb ℓ qep n ≤ 450 * (nIO + 1) ∧
      2 + 533 + 450 + 36 ≤ 1024 ∧
      0 ≤ 1024 := by
  intro nIO qDR qInst qTot b_on Rk R_orig rc
  refine ⟨by norm_num, ?_, le_rfl, le_rfl, by unfold kindXFw; exact Nat.le_add_right _ _,
    le_rfl, le_rfl, by norm_num, by norm_num⟩
  have hO := (kindNatRC_overheads S ℓ MP qep w n hWin b qStart qs twoOps qcs).1
  have hK := (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qs).2
  have h28 := two_pow_28_le_sessionIOBound ℓ qep n
  have hQ : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [nIO, qDR, qInst, qTot, rc] at *
  unfold kindXFw; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem over_unif_kindNatRC :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (35 * 122 + 60750 ≤ 65536 ∧ 535 ≤ 1024 ∧ 0 ≤ 1024) ∧
      phaseOverhead rc.init + qTot * phaseOverhead rc.step + phaseOverhead rc.fin ≤
        60750 * c + 535 * ((qTot + 1) * (nIO + 1)) + 0 := by
  intro nIO qDR qInst qTot c rc
  refine ⟨by norm_num, ?_⟩
  obtain ⟨hIF, hS⟩ := kindNatRC_overheads S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hc := (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qs).1
  have h28 : 100000592 ≤ nIO + 1 := by
    have := two_pow_28_le_sessionIOBound ℓ qep n; change 2 ^ 28 + 2 ^ 23 ≤ nIO at this; omega
  dsimp only [nIO, qDR, qInst, qTot, c, rc] at *
  have hqs := Nat.mul_le_mul_left (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) hS
  have e1 : (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) *
      (60500 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost +
        532 * (sessionIOBound ℓ qep n + 1)) =
      60500 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) *
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
          b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost) +
      532 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) * (sessionIOBound ℓ qep n + 1)) := by ring
  have e2 : (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * (sessionIOBound ℓ qep n + 1) =
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) * (sessionIOBound ℓ qep n + 1) +
        (sessionIOBound ℓ qep n + 1) := by ring
  rw [e1] at hqs; rw [e2]; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem phaseFuel_step_le_kindF0 :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    phaseFuel 35 rc.step Rk.handle ≤ kindF0 S ℓ MP qep w n hWin b qStart qs := by
  intro qDR qInst Rk rc
  have hS := (kindNatRC_overheads S ℓ MP qep w n hWin b qStart qs twoOps qcs).2
  dsimp only [qDR, qInst, Rk, rc] at *
  unfold phaseOverhead at hS; unfold phaseFuel kindF0; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem xb_step_kindNatRC
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | qcs.A g x y }.Finite) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    CompXB qcs.A E EC Rk.handle (exactX qcs.A E EC Rk.handle) :=
  xb_step_exactX S ℓ MP qep w hWin b qStart qs qcs.A hA _ _

end Wide

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
