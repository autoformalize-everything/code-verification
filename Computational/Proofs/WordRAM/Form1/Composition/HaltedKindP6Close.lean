/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import (statements mention KindP6Obligations)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base -- proof-setup: allow-public-import (statements mention compKindQueryCodecSpec17)
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem

/-!
# #66 P6 Assembly Skeleton (`HaltedKindP6Close`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, no option raises).
Assembles `HaltedKindRedCodeResidualWide` at `rc := kindNatRC` from the landed providers
plus `HaltedKindP6Obligations.KindP6Obligations`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK RAMWordWindow
  stepFuel)
open _root_.ReductionDsl (Env atomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (BhG kindWire modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (kindNatCP
  kindNatCP_le kindNatRC_caps_dst kindNatRC_compReq_room kindNatRC_xb_finish kindNatRC_xb_init)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post (kindStepDS_closed)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit (kindPhasesHaltStep_of_p6Fields_closed
  kindReachStepOK_of_hA17)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (active_finite_of_le_compKindAnsPred
  cFinK cInitK cStepKK cw_caps_le_inst kindF0 kindF1 kindNatRC kindXFw kindXa kindXb
  kind_params_kindNatRC over_unif_kindNatRC wFinK wInitK wStepKK xb_step_kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindFitsFin KindInitDesSerOK KindP6Obligations KindPhasesHaltFin KindPhasesHaltInit
  KindPhasesHaltStep KindStepDesSerOKG KindStepFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose (kindPhasesHaltFin
  kindPhasesHaltInit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS
  kindFS_le_stepFuel kindInvN kindQTot kindReach kindReach_init)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindQTot_lt144
  kindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)

section Helpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- `XS` field value, with the field's exact type. -/
@[expose] noncomputable def kindXS :
    Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
    (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ :=
  exactX qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle

omit [DecidableEq Pt] [SampleableType Pt] in
/-- `reach_ok` field at the P6 instance. -/
theorem p6_reach_ok (hS : SetupFits32 S) (hq144 : kindQTot b qStart qs ≤ 2 ^ 144)
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hAR : KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)), kindReach S ℓ MP qep w n hWin b qStart qs qTot v.2) ∧
    (∀ m s, m < qTot → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
        kindReach S ℓ MP qep w n hWin b qStart qs m v.2) :=
  ⟨kindReach_init S ℓ MP qep w n hWin b qStart qs qcs,
   kindReachStepOK_of_hA17 S ℓ MP qep w n hWin b qStart qs qcs hS hq144 hA17 hAR⟩

/-- Inductive wrapper stopping `forallTelescopeReducing` from unfolding `Rk.finish` in headers. -/
private structure KindFitsFinW : Prop where
  run : KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem kindFitsFinW_of_obl :
    KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs →
      KindFitsFinW S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  KindFitsFinW.mk ∘ KindP6Obligations.fitsFin

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `phases_sim` field at the P6 instance. -/
theorem p6_phases_sim (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hStepDS : KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs; let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w; let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    let fS := kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let XS := kindXS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let f0 := kindF0 S ℓ MP qep w n hWin b qStart qs; let f1 := kindF1 ℓ qep n b
    (∃ XI, CompXB qcs.A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
    (∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧
      ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s → XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
    (compReq E EC Rk.init ≤ rc.init.room ∧ compReq E EC Rk.handle ≤ rc.step.room ∧ compReq E EC Rk.finish ≤ rc.fin.room) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.init (.cons () .nil) ∧
      (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs) ∧
    (∀ t, Q_in t → fS t ≤ stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game t) ∧
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rk.init)
      (compLen E EC Rk.init) (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
      (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
    (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
      rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) + XS (.cons s (.cons (Cd.qenc t) .nil))) +
          rc.step.tSuf + 1 ≤ fS t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.step
          (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
          (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) + XS (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
          (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) Rk t (InvN m))) ∧
    (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish) (35 * Rk.finish.cost + rc.fin.xMax)
        snap (ws.cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o)) := by
  cases kindFitsFinW_of_obl S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl
  dsimp only
  refine ⟨kindNatRC_xb_init S ℓ MP qep w n hWin b qStart qs twoOps qcs,
    kindNatRC_xb_finish S ℓ MP qep w n hWin b qStart qs twoOps qcs
      (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindReach S ℓ MP qep w n hWin b qStart qs),
    kindNatRC_compReq_room S ℓ MP qep w n hWin b qStart qs twoOps qcs,
    ⟨hObl.fitsInit, fun m t snap s ht hm hI hR => hObl.fitsStep m t snap s ht hm hI hR, by assumption⟩,
    fun t _ => kindFS_le_stepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs t,
    by have h := hObl.initDS; dsimp only [KindInitDesSerOK, kindQTot] at h; exact h,
    by have h1 := hObl.stepFuel; have h2 := hStepDS
       dsimp only [KindStepFuel, KindStepDesSerOKG, kindQTot] at h1 h2; dsimp only [kindXS]
       exact fun m t snap s ht hm hI hR => ⟨h1 m t snap s ht hm hI hR, h2 m t snap s ht hm hI hR⟩,
    by have h := hObl.finDS; dsimp only [KindFinDesSerOKG, kindQTot] at h; exact h⟩

end Helpers

/-- **P6 `hq144`**: `qTot < 2 ^ 144` from the outer `hWin`, `hW` only. -/
theorem p6_qTot_lt144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i < 2 ^ 144 :=
  kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW

section Spec17Close
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

local notation "Q17" hLaw:arg hPtW:arg => compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
local notation "WOK" => RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
  modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)

/-- H9a at Spec17 / `compTwoOpsInst`. -/
theorem p6_haltInit17 (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : WOK) (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) (Q17 hLaw hPtW)) :
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) (Q17 hLaw hPtW) :=
  kindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs (Q17 hLaw hPtW) hPtW hW
    (kindReach_init S ℓ MP qep w n hWin b qStart qs (Q17 hLaw hPtW)) hObl.fitsInit hObl.initDS

/-- H9c at Spec17 / `compTwoOpsInst`. -/
theorem p6_haltFin17 (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : WOK) (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) (Q17 hLaw hPtW)) :
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) (Q17 hLaw hPtW) := by
  cases kindFitsFinW_of_obl S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) (Q17 hLaw hPtW) hObl
  exact kindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs (Q17 hLaw hPtW) hPtW hW (by assumption) hObl.finDS

private theorem p6_phases_halt17 (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S) (hW : WOK)
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW))
    (hTwo : twoOps = compTwoOpsInst ℓ Pt w hWin) :
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW) ∧
    KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW) ∧
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW) := by
  subst hTwo
  exact ⟨p6_haltInit17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW hObl,
    kindPhasesHaltStep_of_p6Fields_closed S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hObl.fitsStep hObl.stepFuel,
    p6_haltFin17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW hObl⟩

section
attribute [local irreducible] wireEval gsupp

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem p6_reach_ok_spec (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hS : SetupFits32 S) (hW : WOK) :
    HaltedCompNativeChain.KindReachSpec S ℓ MP w (sessionIOBound ℓ qep n)
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) (hwPos hWin)
      (HaltedCompNativeChain.kindRedSat S ℓ MP qep w hWin b qStart qs) (Q17 hLaw hPtW).A
      (kindReach S ℓ MP qep w n hWin b qStart qs) := by
  have h := p6_reach_ok S ℓ MP qep w n hWin b qStart qs (Q17 hLaw hPtW) hS
    (p6_qTot_lt144 S ℓ qep w n b qStart qs hWin hW).le rfl
    (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW
      (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)))
  exact ⟨h.1, h.2⟩

/-- **P6 residual at Spec17** at the canonical `twoOps`. -/
noncomputable def haltedKindResidualWide17_of_obligations (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S) (hW : WOK)
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW))
    (hTwo : twoOps = compTwoOpsInst ℓ Pt w hWin := by rfl) :
    HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW) := by
  let qcs := Q17 hLaw hPtW
  have hA := active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ fun _ _ _ h => h
  have hStepDS := kindStepDS_closed S ℓ MP qep w n hWin b qStart qs twoOps hLaw hPtW hW
    (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)) hObl.stepFuel
  exact
    { rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
      cP := kindNatCP, cP_le := kindNatCP_le
      rc_caps := (kindNatRC_caps_dst S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).1
      rc_dst := (kindNatRC_caps_dst S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).2
      f0 := kindF0 S ℓ MP qep w n hWin b qStart qs, f1 := kindF1 ℓ qep n b
      B_orig := 60500, cXF := 250, cX_unif := 60750, cW_unif := 535, c0_unif := 0
      XF := kindXFw ℓ qep n b qStart qs, Xa := kindXa ℓ qep n, Xb := kindXb ℓ qep n
      kF := 2, kF0 := 0, kA := 533, kB := 450
      over_unif := over_unif_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
      kind_params := kind_params_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
      cInit := cInitK S ℓ MP qep b qStart qs, wInit := wInitK S ℓ MP qep b qStart qs
      cFin := cFinK S ℓ MP qep b qStart qs, wFin := wFinK S ℓ MP qep b qStart qs
      cStepK := cStepKK S ℓ MP qep b qStart qs, wStepK := wStepKK S ℓ MP qep n b qStart qs
      cw_caps_le := cw_caps_le_inst S ℓ MP qep n b qStart qs
      InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
      Reach := kindReach S ℓ MP qep w n hWin b qStart qs
      fS := kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
      XS := kindXS S ℓ MP qep w n hWin b qStart qs twoOps qcs
      xb_step := xb_step_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs hA
      reach_ok := p6_reach_ok_spec S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW
      phases_sim := p6_phases_sim S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl hStepDS
      phases_halt := p6_phases_halt17 S ℓ MP qep w n hWin b qStart qs twoOps hLaw hPtW hS hW hObl hTwo }

end

/-- The `rc` field of `haltedKindResidualWide17_of_obligations` is `kindNatRC`. -/
theorem haltedKindResidualWide17_of_obligations_rc (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S) (hW : WOK)
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW))
    (hTwo : twoOps = compTwoOpsInst ℓ Pt w hWin := by rfl) :
    (haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps hLaw hPtW hS hW hObl hTwo).rc =
      kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps (Q17 hLaw hPtW) := by
  unfold haltedKindResidualWide17_of_obligations; rfl

end Spec17Close

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
