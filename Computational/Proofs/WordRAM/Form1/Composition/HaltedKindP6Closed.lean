/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindP6Obligations`, `compTwoOpsInst`, `compKindQueryCodecSpec17` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Fuel
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base

/-!
# `#66 COMP-ADVK-1` Closed Obligations (`HaltedKindP6Closed`)

Untrusted, proofs only (`std3` axioms only, `0` option raises, `0` `ramWireMax`).

Assembles all 6 fields of `HaltedKindP6Obligations.KindP6Obligations` at `compTwoOpsInst` and
`compKindQueryCodecSpec17` (`KindFitsInit`, `KindFitsStep`, `KindFitsFin`, `KindStepFuel`,
`KindInitDesSerOK`, `KindFinDesSerOKG`), exporting `kindP6Obligations_spec17`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindFitsFin KindFitsInit KindFitsStep KindInitDesSerOK KindP6Obligations KindStepFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Fuel (kindFitsFin
  kindFitsInit_spec17 kindFitsStep_spec17_true kindStepFuel_spec17_true)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (kindFin_desSerOKG
  kindInit_desSerOK)

/-- Abstract-`Prop` constructor wrapper for `KindP6Obligations`: placing `(h1 : P1) .. (h6 : P6)`
before the `Eq` witnesses `(e1 : P1 = _) .. (e6 : P6 = _)` infers `P_i` directly from each field's
synthesized type without running `forallTelescopeReducing` on `KindFits*` / `Kind*DesSerOK*`. -/
private theorem mkOblGen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    {P1 P2 P3 P4 P5 P6 : Prop}
    (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) (h5 : P5) (h6 : P6)
    (e1 : P1 = KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs)
    (e2 : P2 = KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e3 : P3 = KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e4 : P4 = KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e5 : P5 = KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e6 : P6 = KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  @KindP6Obligations.mk Pt _ S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (e1 ▸ h1) (e2 ▸ h2) (e3 ▸ h3) (e4 ▸ h4) (e5 ▸ h5) (e6 ▸ h6)

private theorem fitsInit_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    KindFitsInit S ℓ MP qep w n hWin b qStart qs
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFitsInit_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW

private theorem fitsStep_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    KindFitsStep S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFitsStep_spec17_true Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW _ hS hW hℓ

private theorem fitsFin_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFitsFin Pt _ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hW

private theorem stepFuel_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    KindStepFuel S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindStepFuel_spec17_true Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ

private theorem initDS_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindInit_desSerOK Pt _ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hW

private theorem finDS_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFin_desSerOKG Pt _ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hW

/-- **Closed `KindP6Obligations` at `Spec17`**: all 6 fields (`KindFitsInit`, `KindFitsStep`,
`KindFitsFin`, `KindStepFuel`, `KindInitDesSerOK`, `KindFinDesSerOKG`) discharged at
`compTwoOpsInst` and `compKindQueryCodecSpec17`. -/
theorem kindP6Obligations_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @mkOblGen Pt _ S ℓ MP qep w n hWin b qStart qs
    (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)
    _ _ _ _ _ _
    (@fitsInit_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW)
    (@fitsStep_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ)
    (@fitsFin_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW)
    (@stepFuel_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ)
    (@initDS_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW)
    (@finDS_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW)
    rfl rfl rfl rfl rfl rfl

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
