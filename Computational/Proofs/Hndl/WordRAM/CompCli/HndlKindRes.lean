/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import HaltedKindRedCodeResidualWide, compTwoOpsInst appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst -- proof-setup: allow-public-import kindNatRC appears in public hndlKindRes17_rc signature
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import KindP6Obligations appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst -- proof-setup: allow-public-import kindInvN, kindReach appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import compKindQueryCodecSpec17 appears in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem

/-!
# HNDL Stage-2 Kind Residual Assembly (`HndlKindRes`)

Assembles `hndlKindRes17 : HaltedKindRedCodeResidualWide` from the public P6 providers of
`HaltedKindP6Close`, exposing `hndlKindRes17_rc`, `hndlKindRes17_InvN`, and `hndlKindRes17_Reach`
as exact `rfl` equalities (without unfolding all 40 residual fields in downstream files).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes

open scoped BigOperators
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (kindNatCP
  kindNatCP_le kindNatRC_caps_dst)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post (kindStepDS_closed)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit
  (kindPhasesHaltStep_of_p6Fields_closed)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindReachSpec kindRedSat
  mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
  (HaltedKindRedCodeResidualWide compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (active_finite_of_le_compKindAnsPred
  cFinK cInitK cStepKK cw_caps_le_inst kindF0 kindF1 kindNatRC kindXFw
  kindXa kindXb kind_params_kindNatRC over_unif_kindNatRC wFinK wInitK wStepKK xb_step_kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close (kindXS p6_haltFin17
  p6_haltInit17 p6_phases_sim p6_qTot_lt144 p6_reach_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindP6Obligations
  KindPhasesHaltFin KindPhasesHaltInit KindPhasesHaltStep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)

section
attribute [local irreducible] wireEval gsupp

private theorem hndl_reach_ok_spec {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindReachSpec S ℓ MP w (sessionIOBound ℓ qep n)
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) (hwPos hWin)
      (kindRedSat S ℓ MP qep w hWin b qStart qs)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).A
      (kindReach S ℓ MP qep w n hWin b qStart qs) := by
  have h := p6_reach_ok S ℓ MP qep w n hWin b qStart qs
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hS
    (p6_qTot_lt144 S ℓ qep w n b qStart qs hWin hW).le rfl
    (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW
      (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)))
  exact ⟨h.1, h.2⟩

private theorem hndl_phases_halt17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) ∧
    KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) ∧
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  ⟨p6_haltInit17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW hObl,
   kindPhasesHaltStep_of_p6Fields_closed S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW
     hObl.fitsStep hObl.stepFuel,
   p6_haltFin17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW hObl⟩

/-- Spec-17 wide residual assembled from the public P6 providers with `rc := kindNatRC`,
`InvN := kindInvN`, and `Reach := kindReach`. -/
noncomputable def hndlKindRes17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hA := active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ fun _ _ _ h => h
  have hStepDS := kindStepDS_closed S ℓ MP qep w n hWin b qStart qs twoOps hLaw hPtW hW
    (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)) hObl.stepFuel
  exact
    { rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
      cP := kindNatCP
      cP_le := kindNatCP_le
      rc_caps := (kindNatRC_caps_dst S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).1
      rc_dst := (kindNatRC_caps_dst S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).2
      f0 := kindF0 S ℓ MP qep w n hWin b qStart qs
      f1 := kindF1 ℓ qep n b
      B_orig := 60500
      cXF := 250
      cX_unif := 60750
      cW_unif := 535
      c0_unif := 0
      XF := kindXFw ℓ qep n b qStart qs
      Xa := kindXa ℓ qep n
      Xb := kindXb ℓ qep n
      kF := 2
      kF0 := 0
      kA := 533
      kB := 450
      over_unif := over_unif_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
      kind_params := kind_params_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
      cInit := cInitK S ℓ MP qep b qStart qs
      wInit := wInitK S ℓ MP qep b qStart qs
      cFin := cFinK S ℓ MP qep b qStart qs
      wFin := wFinK S ℓ MP qep b qStart qs
      cStepK := cStepKK S ℓ MP qep b qStart qs
      wStepK := wStepKK S ℓ MP qep n b qStart qs
      cw_caps_le := cw_caps_le_inst S ℓ MP qep n b qStart qs
      InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
      Reach := kindReach S ℓ MP qep w n hWin b qStart qs
      fS := kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
      XS := kindXS S ℓ MP qep w n hWin b qStart qs twoOps qcs
      xb_step := xb_step_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs hA
      reach_ok := hndl_reach_ok_spec S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW
      phases_sim := p6_phases_sim S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl hStepDS
      phases_halt := hndl_phases_halt17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hObl }

end

theorem hndlKindRes17_rc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    (hndlKindRes17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hObl).rc =
      kindNatRC S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  unfold hndlKindRes17; rfl

theorem hndlKindRes17_InvN {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    (hndlKindRes17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hObl).InvN =
      kindInvN S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  unfold hndlKindRes17; rfl

theorem hndlKindRes17_Reach {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    (hndlKindRes17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hObl).Reach =
      kindReach S ℓ MP qep w n hWin b qStart qs := by
  unfold hndlKindRes17; rfl

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes
