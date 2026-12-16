/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import

/-!
# `InvN` / `Reach` / `fS` of `HaltedKindRedCodeResidualWide` (`HaltedKindReachInst`, ADV, #66 P2)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst

open scoped BigOperators
open _root_.MainSecurity (BitCodec RAMSnapshot RAMWordWindow stepFuel)
open _root_.ReductionDsl (atomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (BhG kindWire)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB compNatTDI
  compNatTDS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (TwoUncoveredInlineOps
  CompKindQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (kindReach_init_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC kindF0 kindF1)

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

@[expose] def kindQTot : ℕ := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i

@[expose] def kindReach (m : ℕ)
    (s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote) : Prop :=
  KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) m s ∧
    KindGsInv S ℓ s

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindReach_iff (m : ℕ)
    (s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote) :
    kindReach S ℓ MP qep w n hWin b qStart qs m s ↔
      KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) m s ∧
        KindGsInv S ℓ s := Iff.rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindReach_base {m : ℕ}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (h : kindReach S ℓ MP qep w n hWin b qStart qs m s) :
    KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) m s := h.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindReach_gsInv {m : ℕ}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (h : kindReach S ℓ MP qep w n hWin b qStart qs m s) :
    KindGsInv S ℓ s := h.2

section
attribute [local irreducible] wireEval gsupp

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindReach_init :
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)),
      kindReach S ℓ MP qep w n hWin b qStart qs (kindQTot b qStart qs) v.2 := by
  intro J Rk v hv
  have h0 := kindReach_init_holds S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b
    qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
    (kindQTot b qStart qs) qcs.A v (by with_reducible exact hv)
  refine ⟨h0, fun d hd => ?_⟩
  have hlen : List.length v.2.1.2.2.2.1 ≤
      min (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1)
        (kindQTot b qStart qs - kindQTot b qStart qs) := h0.2.1.2.2.2.1.1
  have hnil : v.2.1.2.2.2.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil] at hd
  exact absurd hd List.not_mem_nil

end

@[expose] def kindΔ : ℕ :=
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  compNatTDI w + compNatTDS w (sessionIOBound ℓ qep n) + 35 * (Rk.init.cost + Rk.handle.cost) +
    rc.init.xMax + rc.step.xMax

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindΔ_init_le :
    compNatTDI w + (35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost +
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).init.xMax) ≤
      kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold kindΔ; dsimp only; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindΔ_step_le {c x : ℕ}
    (hc : c ≤ (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle.cost)
    (hx : x ≤ (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.xMax) :
    compNatTDS w (sessionIOBound ℓ qep n) + (35 * c + x) ≤
      kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold kindΔ; dsimp only; omega

@[expose] def kindInvN : ℕ → RAMSnapshot numRegs →
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop :=
  Computational.Proofs.WordRAM.Compile.Phase.InvN w (@sEnc (atomicSig ℓ Pt) _)
    (compNatHB (sessionIOBound ℓ qep n)) (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ

@[expose] def kindFS (t : (BhG S ℓ).Domain) : ℕ :=
  stepFuel w
    (phaseFuel 35 (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
    [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (kindWire S ℓ Pt).game t

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindFS_le_stepFuel (t : (BhG S ℓ).Domain) :
    kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t ≤
      stepFuel w
        (phaseFuel 35 (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step
          (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
            (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
        [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (kindWire S ℓ Pt).game t :=
  le_rfl

end Wide

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
