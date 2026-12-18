/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.HeadlineHndlClean
public import Computational.Specifications.Session.HeadlineClean
public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.PqxdhHndl
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineKeygenAbstract
import Computational.Proofs.SpecLemmas.Complexity.AdversaryClassLemmas
import Computational.Proofs.SpecLemmas.Complexity.MachineLemmas
import Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas

/-!
# Kernel-Checked `old ↔ new` Headline Equivalences (23 `↔` Theorems, `std3`-Only)

**Checked by Lean.** Certifies that every promoted modular headline statement in
`Computational/Specifications/*/HeadlineClean.lean` and
`Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean` (plus the post-quantum HNDL
companions) is logically equivalent (`↔`, using only `[propext, Classical.choice, Quot.sound]`,
zero `sorry`) to the pre-switchover monolithic `HeadlineAbstract` / `HeadlineKeygenAbstract`
statement quarantined in `Computational/Proofs/IntermediateSpecs/LegacyHeadlines/`.

This module backs the modular headline interface in `comparator/ComparatorChallenge/` (`comparator/README.md`):
neither humans nor `comparator` need trust by inspection that modularization preserved theorem
strength.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Computational.Proofs.SpecLemmas.Complexity.AdversaryClassLemmas
  (wordRAMGameRealizesBudget_single_eq wordRAMGameRealizes_single_uniform_eq)
open Computational.Proofs.SpecLemmas.Complexity.MachineLemmas
  (forall_admissibleBudget_wireMax_iff)
open Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas (iff_and iff_and_split)

namespace SignalPqxdh.Security.Abstract

open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Hndl SignalPqxdh.Security SignalPqxdh.NativeCodecs

/-! ## 3. Kernel-checked `old ↔ new` equivalence theorems (`std3`-only) -/

/-- Exact logical equivalence between clean `PqxdhKeyIndSecureAt` and legacy
`PqxdhKeyIndAbstractδAt` (zero weakening, zero drift). -/
theorem pqxdhKeyIndSecureAt_iff_abstract (D_red : ℕ) (S : Setup) :
    PqxdhKeyIndSecureAt D_red S ↔ PqxdhKeyIndAbstractδAt D_red S := by
  unfold PqxdhKeyIndSecureAt PqxdhKeyIndAbstractδAt
  dsimp only [PqxdhScenario.keyIndRoAdvantage, PqxdhScenario.keyIndInSecBound,
    pqxdhKeyIndOverhead, AdmissibleBudget.ioBits, AdmissibleBudget.Realizes,
    AdmissibleBudget.toGameBudget]
  constructor
  · intro h hSetup P hWF hSpqr δ hKem b
    have h' := (forall_admissibleBudget_wireMax_iff (pqxdhKeyIndMachineReq S b)
      (fun w n T_A D_A =>
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          WordRAMGameRealizes (keyIndSpec S)
              ⟨(pqxdhKeyIndMachineReq S b).bankCap, w, n, n, T_A, b.q_total, D_A⟩ A.1.run →
            KeyInd1KeyRoAdvantage S P A.1 ≤
              pqxdhKeyIndInSecBoundδ S P b δ w
                (pqxdhTimeH S b b.q_ro T_A ((pqxdhKeyIndMachineReq S b).ioBound n))
                (pqxdhDescH D_red D_A))).mp (h ⟨P, δ, hSetup, hWF, hSpqr, hKem⟩ b)
    intro w n T_A D_A hWin hMin hMax hWidth hFits A hRAM
    have hFits' : Fits w (1 * D_A + 0) := by rw [Nat.one_mul, Nat.add_zero]; exact hFits
    have hRAM' : WordRAMGameRealizes (keyIndSpec S)
        ⟨(pqxdhKeyIndMachineReq S b).bankCap, w, n, n, T_A, b.q_total, D_A⟩ A.1.run := by
      dsimp only [pqxdhKeyIndMachineReq]
      rw [wordRAMGameRealizes_single_uniform_eq]
      exact hRAM
    exact h' w n T_A D_A hWin hMin hMax hWidth hFits' A hRAM'
  · intro h sc b
    refine (forall_admissibleBudget_wireMax_iff (pqxdhKeyIndMachineReq S b)
      (fun w n T_A D_A =>
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          WordRAMGameRealizes (keyIndSpec S)
              ⟨(pqxdhKeyIndMachineReq S b).bankCap, w, n, n, T_A, b.q_total, D_A⟩ A.1.run →
            KeyInd1KeyRoAdvantage S sc.P A.1 ≤
              pqxdhKeyIndInSecBoundδ S sc.P b sc.δ_kem w
                (pqxdhTimeH S b b.q_ro T_A ((pqxdhKeyIndMachineReq S b).ioBound n))
                (pqxdhDescH D_red D_A))).mpr ?_
    intro w n T_A D_A hWin hMin hMax hWidth hFits A hRAM
    dsimp only [pqxdhKeyIndMachineReq] at hMin hWidth hFits hRAM ⊢
    rw [Nat.one_mul, Nat.add_zero] at hFits
    rw [wordRAMGameRealizes_single_uniform_eq] at hRAM
    exact h sc.hSetup sc.P sc.hWF sc.hSpqr sc.δ_kem sc.hKem b w n T_A D_A
      hWin hMin hMax hWidth hFits A hRAM

/-- Exact logical equivalence at `PqxdhAdvice.default.keyInd = keyIndAdviceBudget = 2 ^ 27`. -/
theorem pqxdhKeyIndSecure_iff_abstract (S : Setup) :
    PqxdhKeyIndSecure S ↔ PqxdhKeyIndAbstractδ S :=
  pqxdhKeyIndSecureAt_iff_abstract keyIndAdviceBudget S

private theorem ioBits_eq_ioBound {req : MachineReq} (res : AdmissibleBudget req) :
    res.ioBits = req.ioBound res.n := rfl

private theorem pqxdhAuthMachineReq_ioBound (S : Setup) (b : QueryBudget) :
    (pqxdhAuthMachineReq S b).ioBound = fun n => max (n + 2 ^ 18) (2 ^ 20) := rfl

private theorem pqxdhAuth_hIO (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) :
    res.ioBits = max (res.n + 2 ^ 18) (2 ^ 20) := by
  rw [ioBits_eq_ioBound, pqxdhAuthMachineReq_ioBound]

private theorem pqxdhAuth_body_eq (D_red : ℕ) (S : Setup) (sc : PqxdhScenario S)
    (b : QueryBudget) (res : AdmissibleBudget (pqxdhAuthMachineReq S b))
    (A : AuthAdversary S) :
    (let ov := pqxdhAuthOverhead D_red S b res
     sc.auth1KeyAdvantage A ≤ sc.auth1KeyInSecBound b res ov) =
    (let nIO := max (res.n + 2 ^ 18) (2 ^ 20)
     let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) res.steps nIO
     let D_H := pqxdhDescH D_red res.advice
     Auth1KeyAdvantage S sc.P A ≤
       pqxdhAuthAdvantageBoundδ S b.q_roRoot sc.δ_kem
         (InSecGapSig sc.P res.w T_H D_H (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b)
           (gdhPrimQueryBudget S b))
         (InSecKemShCr sc.P res.w (2 * T_H) D_H (primQueryBudget S b))
         (InSecGapDh sc.P res.w T_H D_H (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv)
           (gdhPrimQueryBudget S b))
         (InSecPrfCk sc.P res.w T_H D_H (primQueryBudget S b))
         (InSecPrfMsgKeys sc.P res.w T_H D_H (S.N_recv_tot + 1) (primQueryBudget S b))
         (InSecAeadCpa sc.P res.w res.n (2 * T_H) D_H (primQueryBudget S b))
         (InSecPrfHmac sc.P res.w T_H D_H (S.N_recv_tot + 1) (primQueryBudget S b))) := by
  have hSteps : (pqxdhAuthOverhead D_red S b res).primSteps =
      pqxdhTimeH S b (b.q_ro + b.q_roRoot) res.steps (max (res.n + 2 ^ 18) (2 ^ 20)) :=
    congrArg (pqxdhTimeH S b (b.q_ro + b.q_roRoot) res.steps) (pqxdhAuth_hIO S b res)
  have hAdv : (pqxdhAuthOverhead D_red S b res).primAdvice = pqxdhDescH D_red res.advice := rfl
  change (sc.auth1KeyAdvantage A ≤ sc.auth1KeyInSecBound b res (pqxdhAuthOverhead D_red S b res)) = _
  rw [PqxdhScenario.auth1KeyAdvantage, PqxdhScenario.auth1KeyInSecBound, hSteps, hAdv]

/-- Exact logical equivalence between clean `PqxdhAuth1KeySecureAt` and legacy
`PqxdhAuth1KeyAbstractδAt` (zero weakening, zero drift). -/
theorem pqxdhAuth1KeySecureAt_iff_abstract (D_red : ℕ) (S : Setup) :
    PqxdhAuth1KeySecureAt D_red S ↔ PqxdhAuth1KeyAbstractδAt D_red S := by
  unfold PqxdhAuth1KeySecureAt PqxdhAuth1KeyAbstractδAt
  constructor
  · intro h hSetup P hWF hSpqr δ hKem b w n T_A D_A nIO hWin hMin hMax hWidth hFits A hRAM
    have hFits' : Fits w (1 * D_A + 0) := by rw [Nat.one_mul, Nat.add_zero]; exact hFits
    let sc : PqxdhScenario S := ⟨P, δ, hSetup, hWF, hSpqr, hKem⟩
    let res : AdmissibleBudget (pqxdhAuthMachineReq S b) :=
      ⟨w, n, T_A, D_A, hWin, hMin, hWidth, hFits'⟩
    have hRAM' : res.Realizes (authSpec S) res.n b.q_total A.1.run := by
      dsimp only [AdmissibleBudget.Realizes, AdmissibleBudget.toGameBudget, res, pqxdhAuthMachineReq]
      rw [wordRAMGameRealizes_single_uniform_eq]
      exact hRAM
    exact (pqxdhAuth_body_eq D_red S sc b res A.1).mp (h sc b res hMax A hRAM')
  · intro h sc b res hMax A hRAM
    have hFits : Fits res.w res.advice := by
      have h' := res.hAdviceFits
      dsimp only [pqxdhAuthMachineReq] at h'
      rwa [Nat.one_mul, Nat.add_zero] at h'
    have hRAM' : GameAdvRAMWithin (authSpec S) res.w res.n res.steps b.q_total res.advice A.1.run := by
      dsimp only [AdmissibleBudget.Realizes, AdmissibleBudget.toGameBudget, pqxdhAuthMachineReq] at hRAM
      rwa [wordRAMGameRealizes_single_uniform_eq] at hRAM
    exact (pqxdhAuth_body_eq D_red S sc b res A.1).mpr
      (h sc.hSetup sc.P sc.hWF sc.hSpqr sc.δ_kem sc.hKem b res.w res.n res.steps res.advice
        res.hWindow res.hWireMin hMax res.hWidthOK hFits A hRAM')

/-- Exact logical equivalence at `PqxdhAdvice.default.auth = authAdviceBudget = 2 ^ 30`. -/
theorem pqxdhAuth1KeySecure_iff_abstract (S : Setup) :
    PqxdhAuth1KeySecure S ↔ PqxdhAuth1KeyAbstractδ S :=
  pqxdhAuth1KeySecureAt_iff_abstract authAdviceBudget S

private def dummySetup : Setup := ⟨0, 0, 0, 0, 0, 0⟩

private def dummyPrimitives : Primitives where
  x25519 := fun _ _ => []
  x25519Base := fun _ => []
  isCanonical := fun _ => false
  sigPkGen := fun _ => []
  sigSign := fun _ _ _ => []
  sigVerify := fun _ _ _ => false
  sha512 := fun _ => []
  scalarMul := fun _ _ => []
  scalarAdd := fun _ _ => []
  scalarFromBytesModOrder := fun _ => []
  scalarFromWide := fun _ => []
  montToEd := fun _ _ => none
  isTorsionFree := fun _ => false
  edNeg := fun p => p
  doubleScalarMulBasepoint := fun _ _ _ => VerifiedLibraries.Common.edZero
  compress := fun _ => []
  kemKeyGen := fun _ => ([], [])
  kemEncaps := fun _ _ => none
  kemDecaps := fun _ _ => none
  hkdfDerive96 := fun _ => ⟨[], [], []⟩
  rootCreateChain := fun _ _ => ([], [])
  chainKdfSeed := fun _ => []
  chainKdfNext := fun _ => []
  spqrInitSend := fun _ _ => none
  spqrInitRecv := fun _ _ => none
  deriveMsgKeys := fun _ _ => ⟨[], [], []⟩
  aeadEnc := fun _ _ _ => []
  aeadDec := fun _ _ _ => none
  pow8 := fun _ => []
  isValidDhTriple := fun _ _ _ => false
  sha256Compress := fun _ _ => []
  sha512Compress := fun _ _ => []
  aesEncBlock := fun _ _ => []
  aesDecBlock := fun _ _ => []

/-- Exact logical equivalence between clean `PqxdhCorrectAndSecureAt` and legacy
`PqxdhCorrectAndSecureAbstractδAt`. -/
theorem pqxdhCorrectAndSecureAt_iff_abstract (advice : PqxdhAdvice) :
    PqxdhCorrectAndSecureAt advice ↔ PqxdhCorrectAndSecureAbstractδAt advice.keyInd advice.auth := by
  constructor
  · rintro ⟨hCorr, hSec⟩ P S
    refine ⟨hCorr P, ?_, ?_⟩
    · exact (pqxdhKeyIndSecureAt_iff_abstract advice.keyInd S).mp (hSec S).1
    · exact (pqxdhAuth1KeySecureAt_iff_abstract advice.auth S).mp (hSec S).2
  · intro h
    refine ⟨fun P => (h P dummySetup).1, fun S => ⟨?_, ?_⟩⟩
    · exact (pqxdhKeyIndSecureAt_iff_abstract advice.keyInd S).mpr (h dummyPrimitives S).2.1
    · exact (pqxdhAuth1KeySecureAt_iff_abstract advice.auth S).mpr (h dummyPrimitives S).2.2

/-- Exact logical equivalence between clean `PqxdhCorrectAndSecure` and legacy
`PqxdhCorrectAndSecureAbstractδ` at `PqxdhAdvice.default = (2 ^ 27, 2 ^ 30)`. -/
theorem pqxdhCorrectAndSecure_iff_abstract :
    PqxdhCorrectAndSecure ↔ PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAt_iff_abstract PqxdhAdvice.default


/-! ## 3. Kernel-checked `old ↔ new` equivalence theorems (`std3`-only) -/

/-- Exact logical equivalence between clean `PqxdhHndlKeyIndSecureAt` and legacy
`PqxdhHndlKeyIndAbstractδAt`. -/
theorem pqxdhHndlKeyIndSecureAt_iff_abstract (D_red : ℕ) (S : Setup) :
    PqxdhHndlKeyIndSecureAt D_red S ↔ PqxdhHndlKeyIndAbstractδAt D_red S := by
  unfold PqxdhHndlKeyIndSecureAt PqxdhHndlKeyIndAbstractδAt
  dsimp only [PqxdhScenario.hndlKeyIndAdvantage, PqxdhScenario.hndlKeyIndBound,
    pqxdhHndlOverhead, AdmissibleBudget.ioBits, AdmissibleBudget.RealizesBudget]
  constructor
  · intro h hSetup P hWF hSpqr δ hKem b
    have h' := (forall_admissibleBudget_wireMax_iff (pqxdhHndlMachineReq S b)
      (fun w n T_A D_A =>
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          WordRAMGameRealizesBudget (keyIndSpec S)
              (pqxdhHndlMachineReq S b).bankCap w n (hndlKeyIndAnsBudget S b n)
              T_A b.q_total D_A A.1.run →
            KeyInd1KeyHndl S P A.1 ≤
              pqxdhHndlKeyIndBoundδ S P b δ w
                (pqxdhTimeH S b b.q_ro T_A ((pqxdhHndlMachineReq S b).ioBound n))
                (pqxdhDescH D_red D_A))).mp (h ⟨P, δ, hSetup, hWF, hSpqr, hKem⟩ b)
    intro w n T_A D_A hWin hMin hMax hWidth hFits A hRAM
    have hFits' : Fits w (1 * D_A + 0) := by rw [Nat.one_mul, Nat.add_zero]; exact hFits
    have hRAM' : WordRAMGameRealizesBudget (keyIndSpec S)
        (pqxdhHndlMachineReq S b).bankCap w n (hndlKeyIndAnsBudget S b n)
        T_A b.q_total D_A A.1.run := by
      dsimp only [pqxdhHndlMachineReq]
      rw [wordRAMGameRealizesBudget_single_eq]
      exact hRAM
    exact h' w n T_A D_A hWin hMin hMax hWidth hFits' A hRAM'
  · intro h sc b
    refine (forall_admissibleBudget_wireMax_iff (pqxdhHndlMachineReq S b)
      (fun w n T_A D_A =>
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          WordRAMGameRealizesBudget (keyIndSpec S)
              (pqxdhHndlMachineReq S b).bankCap w n (hndlKeyIndAnsBudget S b n)
              T_A b.q_total D_A A.1.run →
            KeyInd1KeyHndl S sc.P A.1 ≤
              pqxdhHndlKeyIndBoundδ S sc.P b sc.δ_kem w
                (pqxdhTimeH S b b.q_ro T_A ((pqxdhHndlMachineReq S b).ioBound n))
                (pqxdhDescH D_red D_A))).mpr ?_
    intro w n T_A D_A hWin hMin hMax hWidth hFits A hRAM
    dsimp only [pqxdhHndlMachineReq] at hMin hWidth hFits hRAM ⊢
    rw [Nat.one_mul, Nat.add_zero] at hFits
    rw [wordRAMGameRealizesBudget_single_eq] at hRAM
    exact h sc.hSetup sc.P sc.hWF sc.hSpqr sc.δ_kem sc.hKem b w n T_A D_A
      hWin hMin hMax hWidth hFits A hRAM

/-- Exact logical equivalence for `PqxdhHndlKeyIndSecure` at `PqxdhAdvice.default.keyInd`. -/
theorem pqxdhHndlKeyIndSecure_iff_abstract (S : Setup) :
    PqxdhHndlKeyIndSecure S ↔ PqxdhHndlKeyIndAbstractδ S :=
  pqxdhHndlKeyIndSecureAt_iff_abstract keyIndAdviceBudget S

/-- Exact logical equivalence between clean `PqxdhHybridKeyIndSecureAt` and legacy
`PqxdhHybridKeyIndAbstractδAt`. -/
theorem pqxdhHybridKeyIndSecureAt_iff_abstract (D_red : ℕ) (S : Setup) :
    PqxdhHybridKeyIndSecureAt D_red S ↔ PqxdhHybridKeyIndAbstractδAt D_red S := by
  unfold PqxdhHybridKeyIndSecureAt PqxdhHybridKeyIndAbstractδAt
  dsimp only [PqxdhScenario.hybridKeyIndAdvantage, PqxdhScenario.hybridClassicalBound,
    PqxdhScenario.hndlKeyIndBound, PqxdhScenario.hybridRoSound, pqxdhHndlOverhead,
    AdmissibleBudget.ioBits, AdmissibleBudget.RealizesBudget]
  constructor
  · intro h hSetup P hWF hSpqr δ hKem b
    have h' := (forall_admissibleBudget_wireMax_iff (pqxdhHndlMachineReq S b)
      (fun w n T_A D_A =>
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          WordRAMGameRealizesBudget (keyIndSpec S)
              (pqxdhHndlMachineReq S b).bankCap w n (hndlKeyIndAnsBudget S b n)
              T_A b.q_total D_A A.1.run →
            let T_H := pqxdhTimeH S b b.q_ro T_A ((pqxdhHndlMachineReq S b).ioBound n)
            let D_H := pqxdhDescH D_red D_A
            HybridMinSecurity
              (KeyInd1KeyHybrid S P A.1)
              (pqxdhKeyIndInSecBoundδ S P b δ w T_H D_H)
              (pqxdhHndlKeyIndBoundδ S P b δ w T_H D_H)
              (KeyIndHybridRoSoundAt S P w n T_A D_A b))).mp
      (h ⟨P, δ, hSetup, hWF, hSpqr, hKem⟩ b)
    intro w n T_A D_A hWin hMin hMax hWidth hFits A hRAM
    have hFits' : Fits w (1 * D_A + 0) := by rw [Nat.one_mul, Nat.add_zero]; exact hFits
    have hRAM' : WordRAMGameRealizesBudget (keyIndSpec S)
        (pqxdhHndlMachineReq S b).bankCap w n (hndlKeyIndAnsBudget S b n)
        T_A b.q_total D_A A.1.run := by
      dsimp only [pqxdhHndlMachineReq]
      rw [wordRAMGameRealizesBudget_single_eq]
      exact hRAM
    have hHyb := h' w n T_A D_A hWin hMin hMax hWidth hFits' A hRAM'
    exact ⟨hHyb.standardModelHndl, hHyb.underHybridRo⟩
  · intro h sc b
    refine (forall_admissibleBudget_wireMax_iff (pqxdhHndlMachineReq S b)
      (fun w n T_A D_A =>
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          WordRAMGameRealizesBudget (keyIndSpec S)
              (pqxdhHndlMachineReq S b).bankCap w n (hndlKeyIndAnsBudget S b n)
              T_A b.q_total D_A A.1.run →
            let T_H := pqxdhTimeH S b b.q_ro T_A ((pqxdhHndlMachineReq S b).ioBound n)
            let D_H := pqxdhDescH D_red D_A
            HybridMinSecurity
              (KeyInd1KeyHybrid S sc.P A.1)
              (pqxdhKeyIndInSecBoundδ S sc.P b sc.δ_kem w T_H D_H)
              (pqxdhHndlKeyIndBoundδ S sc.P b sc.δ_kem w T_H D_H)
              (KeyIndHybridRoSoundAt S sc.P w n T_A D_A b))).mpr ?_
    intro w n T_A D_A hWin hMin hMax hWidth hFits A hRAM
    dsimp only [pqxdhHndlMachineReq] at hMin hWidth hFits hRAM ⊢
    rw [Nat.one_mul, Nat.add_zero] at hFits
    rw [wordRAMGameRealizesBudget_single_eq] at hRAM
    have hAnd :=
      h sc.hSetup sc.P sc.hWF sc.hSpqr sc.δ_kem sc.hKem b w n T_A D_A
        hWin hMin hMax hWidth hFits A hRAM
    exact ⟨hAnd.1, hAnd.2⟩

/-- Exact logical equivalence for `PqxdhHybridKeyIndSecure` at `PqxdhAdvice.default.keyInd`. -/
theorem pqxdhHybridKeyIndSecure_iff_abstract (S : Setup) :
    PqxdhHybridKeyIndSecure S ↔ PqxdhHybridKeyIndAbstractδ S :=
  pqxdhHybridKeyIndSecureAt_iff_abstract keyIndAdviceBudget S


end SignalPqxdh.Security.Abstract

namespace CryptoVerification.E2E.Abstract

open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract SignalPqxdh.NativeCodecs
open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.E2E
open CryptoVerification.SignalSession (CliRun Inputs CliReachesSampleNttStuck
  CliReachesSampleNttStuckKeygen CliPqxdhElfCorrect realPEParams realPEParamsWithKeygen)

/-! ## 3. Kernel-checked `old ↔ new` equivalence theorems (`std3`-only) -/

/-- Exact logical equivalence between clean `SessionSecureAt` and legacy `SessionSecureAbstractAt`
(zero weakening, zero drift). -/
theorem sessionSecureAt_iff_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : SessionAdvice) (ℓ : ℕ) :
    SessionSecureAt (Pt := Pt) advice ℓ ↔ SessionSecureAbstractAt (Pt := Pt) advice.session ℓ := by
  unfold SessionSecureAt SessionSecureAbstractAt
  dsimp only [SessionScenario.spqrKemFailTerm]
  constructor
  · intro h hLawful ⟨k, hk, hEncLen⟩ C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK hSpqr
      qep q hq32 w n T_A D_A hWin hMin hWidth hFits A hQ hCoins hRAM
    have hFits' : Fits w (1 * D_A + 0) := by rw [Nat.one_mul, Nat.add_zero]; exact hFits
    let sc : SessionScenario Pt ℓ :=
      ⟨⟨hLawful, k, hk, hEncLen⟩, C, K, qep, decT, encT, Dh, encPt, δ_dh, δ_spqr, idA, idB, s,
        hOK, hSpqr⟩
    let qp : SessionQueryProfile := ⟨q, hq32⟩
    let res : AdmissibleBudget (sc.machineReq qp) :=
      ⟨w, n, T_A, D_A, hWin, hMin, hWidth, hFits'⟩
    exact h sc qp res A hQ hCoins hRAM
  · intro h sc qp res A hQ hCoins hRAM
    have hFits : Fits res.w res.advice := by
      have h' := res.hAdviceFits
      dsimp only [SessionScenario.machineReq] at h'
      rwa [Nat.one_mul, Nat.add_zero] at h'
    exact h sc.ptCodec.hLawful ⟨sc.ptCodec.width, sc.ptCodec.hWidthLe, sc.ptCodec.hEncodeLen⟩
      sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT sc.idA sc.idB sc.s sc.δ_dh sc.δ_spqr
      sc.hGroupKem sc.hSpqrKem
      sc.qep qp.q qp.hCounterFits32 res.w res.n res.steps res.advice
      res.hWindow res.hWireMin res.hWidthOK hFits A hQ hCoins hRAM

/-- Exact logical equivalence between clean `SessionSecure` and legacy `SessionSecureAbstract` at
`SessionAdvice.default.session = sessionAdviceBudget = 2 ^ 33`. -/
theorem sessionSecure_iff_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecure (Pt := Pt) ℓ ↔ SessionSecureAbstract (Pt := Pt) ℓ :=
  sessionSecureAt_iff_abstract (Pt := Pt) SessionAdvice.default ℓ


/-! ## 3. Kernel-checked `old ↔ new` equivalence theorems (`std3`-only) -/

/-- Exact logical equivalence between clean `ModelSecureAt` and legacy `ModelSecureAbstractAt`
(zero weakening, zero drift). -/
theorem modelSecureAt_iff_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : CompositionAdvice) (S : Setup) (ℓ : ℕ) :
    ModelSecureAt (Pt := Pt) advice S ℓ ↔
      ModelSecureAbstractAt (Pt := Pt) advice.comp advice.keyIndPrim advice.session S ℓ := by
  unfold ModelSecureAt ModelSecureAbstractAt
  dsimp only [CompositionScenario.spqrKemFailTerm, MultiSessionQueryProfile.qDR]
  constructor
  · intro h hLawful ⟨k, hk, hEncLen⟩ hSetup P C K qep decT encT Dh encPt δ_kem δ_dh δ_spqr
      hWF hSpqr hKem hOK hSpqrKem b qStart qs hq32 w n T_A D_A hWin hMin hWidth hFits A hBnd
      hCoins hRAM
    let sc : CompositionScenario Pt S ℓ :=
      ⟨⟨hLawful, k, hk, hEncLen⟩, hSetup, P, C, K, qep, decT, encT, Dh, encPt, δ_kem, δ_dh,
        δ_spqr, hWF, hSpqr, hKem, hOK, hSpqrKem⟩
    let qp : MultiSessionQueryProfile := ⟨b, qStart, qs, hq32⟩
    let res : AdmissibleBudget (sc.machineReq advice qp) :=
      ⟨w, n, T_A, D_A, hWin, hMin, hWidth, hFits⟩
    exact iff_and_split.mp (h sc qp res A hBnd hCoins hRAM)
  · intro h sc qp res A hBnd hCoins hRAM
    exact iff_and_split.mpr
      (h sc.ptCodec.hLawful ⟨sc.ptCodec.width, sc.ptCodec.hWidthLe, sc.ptCodec.hEncodeLen⟩
        sc.hSetup sc.P sc.C sc.K sc.qep sc.decT sc.encT sc.Dh sc.encPt sc.δ_kem sc.δ_dh sc.δ_spqr
        sc.hWF sc.hSpqr sc.hKem sc.hGroupKem sc.hSpqrKem qp.b qp.qStart qp.qs qp.hCounterFits32
        res.w res.n res.steps res.advice res.hWindow res.hWireMin res.hWidthOK res.hAdviceFits
        A hBnd hCoins hRAM)

/-- Exact logical equivalence between clean `ModelSecure` and legacy `ModelSecureAbstract` at
`CompositionAdvice.default = (2 ^ 28, 2 ^ 31, 2 ^ 33)`. -/
theorem modelSecure_iff_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecure (Pt := Pt) S ℓ ↔ ModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAt_iff_abstract (Pt := Pt) CompositionAdvice.default S ℓ


/-! ## 3. Clean conclusion bridge lemmas -/

private theorem withExcusedAbortTerm_eq_add {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (run : CliRun) (exc? : Option (Inputs → Prop))
    (A : CliGameAdversary S ℓ (BitVec 512)) (rhs : ℝ≥0∞) :
    withExcusedAbortTerm S run kem.unreachedPrims realPEParams ℓ sc.qep x25519DecT x25519EncT A
        exc? rhs =
      rhs + sc.excusedAbortTerm run exc? A := by
  cases exc? with
  | none => simp [withExcusedAbortTerm, CliScenario.excusedAbortTerm]
  | some exc => rfl

private theorem cliRunner_twoClause_iff_conclusion {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (advice : CliAdvice) (run : CliRun) (exc? : Option (Inputs → Prop))
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
        (adv            := sc.advantage run A)
        (commonTerms    := ov.sessionBoundSum + sc.kemFailureTerms qp
                           + sc.excusedAbortTerm run exc? A)
        (realKeyIndTerm := ov.inSecKeyIndReal)
        (roPrimTerm     := ov.pqxdhPrimBound)
        (roSound        := ov.sharedRoSound)
        (wireBits       := res.n) ↔
      CliAbstractConclusion advice.cli advice.keyIndPrim advice.session S ℓ
        res.w res.n res.steps res.advice run kem.unreachedPrims kem.primitives exc?
        sc.δ_kem sc.δ_spqr sc.qep qp.b qp.qStart qp.qs A := by
  dsimp only [CliScenario.overhead, CliScenario.advantage, CliScenario.kemFailureTerms,
    CliAbstractConclusion, KemChoice.modelPrimsBundle,
    MultiSessionQueryProfile.b_ki, MultiSessionQueryProfile.qDR]
  rw [iff_and]
  simp only [withExcusedAbortTerm_eq_add, add_assoc]

/-- Exact equivalence between direct-style `CliRunnerSecure advice .kyber1024` and the CPS-encoded
`CliPqxdhSecurityForAbstractAt` specialized to `(run, exc?)`. -/
theorem cliRunnerSecure_kyber1024_iff_abstract (advice : CliAdvice)
    (run : CliRun) (exc? : Option (Inputs → Prop)) (S : Setup) (ℓ : ℕ) :
    CliRunnerSecure advice .kyber1024 run exc? S ℓ ↔
      CliPqxdhSecurityForAbstractAt advice.cli advice.keyIndPrim advice.session S ℓ
        (fun Bound => Bound run exc?) := by
  unfold CliRunnerSecure CliScenario.cliRunnerSecure CliPqxdhSecurityForAbstractAt
  dsimp only [AdmissibleBudget.RealizesBudget, CliScenario.machineReq,
    CliScenario.gameAnsBudget, MultiSessionQueryProfile.BoundsCli, MultiSessionQueryProfile.qTot,
    MultiSessionQueryProfile.qDR]
  constructor
  · intro h hSetup hKemColl ε hGap δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A
      hWin hMin hWidth hFits A hBnd hCoins hRAM
    let sc : CliScenario .kyber1024 S ℓ :=
      ⟨hSetup, hℓ, qep, hKemColl, .kyber1024 ε hGap, δ_spqr, hSpqrKem⟩
    let qp : MultiSessionQueryProfile := ⟨b, qStart, qs, hq32⟩
    let res : AdmissibleBudget (sc.machineReq advice qp) :=
      ⟨w, n, T_A, D_A, hWin, hMin, hWidth, hFits⟩
    have hRAM' :
        WordRAMGameRealizesBudget (BhCliGA S ℓ)
          .single w n (cliGameAnsBudget S ℓ qep) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A) := by
      rw [wordRAMGameRealizesBudget_single_eq]
      exact hRAM
    exact (cliRunner_twoClause_iff_conclusion advice run exc? sc qp res A).mp
      (h sc qp res A hBnd hCoins hRAM')
  · intro h sc qp res A hBnd hCoins hRAM
    rw [wordRAMGameRealizesBudget_single_eq] at hRAM
    rcases sc with ⟨hSetup, hℓ, qep, hKemColl, kemEv, δ_spqr, hSpqrKem⟩
    cases kemEv with
    | kyber1024 ε hGap =>
      exact (cliRunner_twoClause_iff_conclusion advice run exc?
          ⟨hSetup, hℓ, qep, hKemColl, .kyber1024 ε hGap, δ_spqr, hSpqrKem⟩ qp res A).mpr
        (h hSetup hKemColl ε hGap δ_spqr hSpqrKem qep hℓ qp.b qp.qStart qp.qs qp.hCounterFits32
          res.w res.n res.steps res.advice res.hWindow res.hWireMin res.hWidthOK res.hAdviceFits
          A hBnd hCoins hRAM)

/-- Exact equivalence between direct-style `∀ kemKeyGen, CliRunnerSecure advice (.anyValid kemKeyGen)`
and the CPS-encoded `CliPqxdhSecurityForAnyKemAbstractAt` specialized to `(run, exc?)`. -/
theorem cliRunnerSecure_anyKem_iff_abstract (advice : CliAdvice)
    (run : CliRun) (exc? : Option (Inputs → Prop)) (S : Setup) (ℓ : ℕ) :
    (∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8),
        CliRunnerSecure advice (.anyValid kemKeyGen) run exc? S ℓ) ↔
      CliPqxdhSecurityForAnyKemAbstractAt advice.cli advice.keyIndPrim advice.session S ℓ
        (fun Bound => ∀ kemKeyGen, Bound run kemKeyGen exc?) := by
  unfold CliRunnerSecure CliScenario.cliRunnerSecure CliPqxdhSecurityForAnyKemAbstractAt
  dsimp only [AdmissibleBudget.RealizesBudget, CliScenario.machineReq,
    CliScenario.gameAnsBudget, MultiSessionQueryProfile.BoundsCli, MultiSessionQueryProfile.qTot,
    MultiSessionQueryProfile.qDR]
  constructor
  · intro h hSetup kemKeyGen hValid hKemColl δ_kem hDelta δ_spqr hSpqrKem qep hℓ b qStart qs hq32
      w n T_A D_A hWin hMin hWidth hFits A hBnd hCoins hRAM
    let sc : CliScenario (.anyValid kemKeyGen) S ℓ :=
      ⟨hSetup, hℓ, qep, hKemColl, .anyValid kemKeyGen hValid δ_kem hDelta, δ_spqr, hSpqrKem⟩
    let qp : MultiSessionQueryProfile := ⟨b, qStart, qs, hq32⟩
    let res : AdmissibleBudget (sc.machineReq advice qp) :=
      ⟨w, n, T_A, D_A, hWin, hMin, hWidth, hFits⟩
    have hRAM' :
        WordRAMGameRealizesBudget (BhCliGA S ℓ)
          .single w n (cliGameAnsBudget S ℓ qep) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A) := by
      rw [wordRAMGameRealizesBudget_single_eq]
      exact hRAM
    exact (cliRunner_twoClause_iff_conclusion advice run exc? sc qp res A).mp
      (h kemKeyGen sc qp res A hBnd hCoins hRAM')
  · intro h kemKeyGen sc qp res A hBnd hCoins hRAM
    rw [wordRAMGameRealizesBudget_single_eq] at hRAM
    rcases sc with ⟨hSetup, hℓ, qep, hKemColl, kemEv, δ_spqr, hSpqrKem⟩
    cases kemEv with
    | anyValid _ hValid δ_kem hDelta =>
      exact (cliRunner_twoClause_iff_conclusion advice run exc?
          ⟨hSetup, hℓ, qep, hKemColl, .anyValid kemKeyGen hValid δ_kem hDelta, δ_spqr, hSpqrKem⟩
          qp res A).mpr
        (h hSetup kemKeyGen hValid hKemColl δ_kem hDelta δ_spqr hSpqrKem qep hℓ qp.b qp.qStart qp.qs
          qp.hCounterFits32 res.w res.n res.steps res.advice res.hWindow res.hWireMin res.hWidthOK
          res.hAdviceFits A hBnd hCoins hRAM)


private theorem withExcusedAbortTermWithKeygen_eq_add {S : Setup} {ℓ : ℕ}
    (sc : KeygenCliScenario S ℓ) (run : CliRun) (exc? : Option (Inputs → Prop))
    (A : CliGameAdversary S ℓ (BitVec 512)) (rhs : ℝ≥0∞) :
    withExcusedAbortTermWithKeygen S run realMathOracles realPEParamsWithKeygen ℓ sc.qep
        x25519DecT x25519EncT A exc? rhs =
      rhs + sc.excusedAbortTerm run exc? A := by
  cases exc? with
  | none => simp [withExcusedAbortTermWithKeygen, KeygenCliScenario.excusedAbortTerm]
  | some exc => rfl

private theorem cliKeygenRunner_twoClause_iff_conclusion {S : Setup} {ℓ : ℕ}
    (advice : CliAdvice) (run : CliRun) (exc? : Option (Inputs → Prop))
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
        (adv            := sc.advantage run A)
        (commonTerms    := ov.sessionBoundSum + sc.kemFailureTerms qp
                           + sc.excusedAbortTerm run exc? A)
        (realKeyIndTerm := ov.inSecKeyIndReal)
        (roPrimTerm     := ov.pqxdhPrimBound)
        (roSound        := ov.sharedRoSound)
        (wireBits       := res.n) ↔
      CliAbstractKeygenConclusion advice.cli advice.keyIndPrim advice.session S ℓ
        res.w res.n res.steps res.advice run realMathOracles realPEParamsWithKeygen
        keygenPrimitives exc? sc.δ_kem sc.δ_spqr sc.qep qp.b qp.qStart qp.qs A := by
  dsimp only [KeygenCliScenario.overhead, KeygenCliScenario.advantage,
    KeygenCliScenario.kemFailureTerms, CliAbstractKeygenConclusion, keygenModelPrimsBundle,
    MultiSessionQueryProfile.b_ki, MultiSessionQueryProfile.qDR]
  rw [iff_and]
  simp only [withExcusedAbortTermWithKeygen_eq_add, add_assoc]

/-- Exact equivalence between direct-style `CliKeygenRunnerSecure` and the CPS-encoded
`CliPqxdhSecurityWithKeygenForAbstractAt` specialized to `(run, exc?)`. -/
theorem cliKeygenRunnerSecure_iff_abstract (advice : CliAdvice)
    (run : CliRun) (exc? : Option (Inputs → Prop)) (S : Setup) (ℓ : ℕ) :
    CliKeygenRunnerSecure advice run exc? S ℓ ↔
      CliPqxdhSecurityWithKeygenForAbstractAt advice.cli advice.keyIndPrim advice.session S ℓ
        (fun Bound => Bound run exc?) := by
  unfold CliKeygenRunnerSecure KeygenCliScenario.cliKeygenRunnerSecure
    CliPqxdhSecurityWithKeygenForAbstractAt
  dsimp only [AdmissibleBudget.RealizesBudget, KeygenCliScenario.machineReq,
    KeygenCliScenario.gameAnsBudget, MultiSessionQueryProfile.BoundsKeygenCli,
    MultiSessionQueryProfile.qTot, MultiSessionQueryProfile.qDR]
  constructor
  · intro h hSetup hKemColl ε hGap δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A
      hWin hMin hWidth hFits A hBnd hCoins hRAM
    let sc : KeygenCliScenario S ℓ := ⟨hSetup, hℓ, qep, hKemColl, ε, hGap, δ_spqr, hSpqrKem⟩
    let qp : MultiSessionQueryProfile := ⟨b, qStart, qs, hq32⟩
    let res : AdmissibleBudget (sc.machineReq advice qp) :=
      ⟨w, n, T_A, D_A, hWin, hMin, hWidth, hFits⟩
    have hRAM' :
        WordRAMGameRealizesBudget (BhKeygenCliGA S ℓ)
          .single w n (cliKeygenGameAnsBudget S ℓ qep) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A) := by
      rw [wordRAMGameRealizesBudget_single_eq]
      exact hRAM
    exact (cliKeygenRunner_twoClause_iff_conclusion advice run exc? sc qp res A).mp
      (h sc qp res A hBnd hCoins hRAM')
  · intro h sc qp res A hBnd hCoins hRAM
    rw [wordRAMGameRealizesBudget_single_eq] at hRAM
    exact (cliKeygenRunner_twoClause_iff_conclusion advice run exc? sc qp res A).mpr
      (h sc.hSetup sc.hKemColl sc.ε sc.hGap sc.δ_spqr sc.hSpqrKem sc.qep sc.hℓ qp.b qp.qStart qp.qs
        qp.hCounterFits32 res.w res.n res.steps res.advice res.hWindow res.hWireMin res.hWidthOK
        res.hAdviceFits A hBnd hCoins hRAM)


end CryptoVerification.E2E.Abstract

namespace CryptoVerification.LibsignalCli.Abstract

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliRun Inputs CliReachesSampleNttStuck
  CliReachesSampleNttStuckKeygen CliPqxdhElfCorrect cliRun)
open CryptoVerification.E2E.Abstract
open MainSecurity.Complexity

/-! ## 5. Kernel-checked `old ↔ new` equivalence theorems (`std3`-only) -/

/-- Exact logical equivalence between clean `CliBinaryCorrectAndSecureAt` and legacy
`CliPqxdhBinaryCorrectAndSecureAbstractAt`. -/
theorem cliBinaryCorrectAndSecureAt_iff_abstract (advice : CliAdvice) (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecureAt advice bytes ↔
      CliPqxdhBinaryCorrectAndSecureAbstractAt advice.cli advice.keyIndPrim advice.session bytes := by
  constructor
  · rintro ⟨elf, hParse, hCorr, hSec⟩
    refine ⟨elf, hParse, hCorr, fun S ℓ => ?_⟩
    exact (cliRunnerSecure_kyber1024_iff_abstract advice (cliRun elf)
      (some (CliReachesSampleNttStuck elf)) S ℓ).mp (hSec S ℓ)
  · rintro ⟨elf, hParse, hCorr, hSec⟩
    refine ⟨elf, hParse, hCorr, fun S ℓ => ?_⟩
    exact (cliRunnerSecure_kyber1024_iff_abstract advice (cliRun elf)
      (some (CliReachesSampleNttStuck elf)) S ℓ).mpr (hSec S ℓ)

/-- Exact logical equivalence between clean `CliBinaryCorrectAndSecure` and legacy
`CliPqxdhBinaryCorrectAndSecureAbstract` at `CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliBinaryCorrectAndSecure_iff_abstract (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecure bytes ↔ CliPqxdhBinaryCorrectAndSecureAbstract bytes :=
  cliBinaryCorrectAndSecureAt_iff_abstract CliAdvice.default bytes

/-- Exact logical equivalence between clean `CliBinaryCorrectAndSecureAnyKemAt` and legacy
`CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt`. -/
theorem cliBinaryCorrectAndSecureAnyKemAt_iff_abstract (advice : CliAdvice)
    (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecureAnyKemAt advice bytes ↔
      CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt advice.cli advice.keyIndPrim advice.session
        bytes := by
  constructor
  · rintro ⟨elf, hParse, hCorr, hSec⟩
    refine ⟨elf, hParse, hCorr, fun S ℓ => ?_⟩
    exact (cliRunnerSecure_anyKem_iff_abstract advice (cliRun elf)
      (some (CliReachesSampleNttStuck elf)) S ℓ).mp (hSec S ℓ)
  · rintro ⟨elf, hParse, hCorr, hSec⟩
    refine ⟨elf, hParse, hCorr, fun S ℓ => ?_⟩
    exact (cliRunnerSecure_anyKem_iff_abstract advice (cliRun elf)
      (some (CliReachesSampleNttStuck elf)) S ℓ).mpr (hSec S ℓ)

/-- Exact logical equivalence between clean `CliBinaryCorrectAndSecureAnyKem` and legacy
`CliPqxdhBinaryCorrectAndSecureAnyKemAbstract` at `CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliBinaryCorrectAndSecureAnyKem_iff_abstract (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecureAnyKem bytes ↔ CliPqxdhBinaryCorrectAndSecureAnyKemAbstract bytes :=
  cliBinaryCorrectAndSecureAnyKemAt_iff_abstract CliAdvice.default bytes

/-- Exact logical equivalence between clean direct-style `CliBinaryKeygenSecureAt` and legacy CPS
`CliPqxdhBinarySecureWithKeygenAbstractAt` (zero weakening, zero drift). -/
theorem cliBinaryKeygenSecureAt_iff_abstract (advice : CliAdvice) (bytes : List (BitVec 8)) :
    CliBinaryKeygenSecureAt advice bytes ↔
      CliPqxdhBinarySecureWithKeygenAbstractAt advice.cli advice.keyIndPrim advice.session
        bytes := by
  constructor
  · rintro ⟨elf, hParse, hSec⟩
    refine ⟨elf, hParse, fun S ℓ => ?_⟩
    exact (cliKeygenRunnerSecure_iff_abstract advice (cliRun elf)
      (some (CliReachesSampleNttStuckKeygen elf)) S ℓ).mp (hSec S ℓ)
  · rintro ⟨elf, hParse, hSec⟩
    refine ⟨elf, hParse, fun S ℓ => ?_⟩
    exact (cliKeygenRunnerSecure_iff_abstract advice (cliRun elf)
      (some (CliReachesSampleNttStuckKeygen elf)) S ℓ).mpr (hSec S ℓ)

/-- Exact logical equivalence between clean direct-style `CliBinaryKeygenSecure` and legacy CPS
`CliPqxdhBinarySecureWithKeygenAbstract` at `CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliBinaryKeygenSecure_iff_abstract (bytes : List (BitVec 8)) :
    CliBinaryKeygenSecure bytes ↔ CliPqxdhBinarySecureWithKeygenAbstract bytes :=
  cliBinaryKeygenSecureAt_iff_abstract CliAdvice.default bytes


end CryptoVerification.LibsignalCli.Abstract
