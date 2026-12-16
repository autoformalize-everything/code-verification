/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.RefinementPreservation
public import Symbolic.Specifications.Security.Readable
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsSecBridge
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RefinementPreservation

/-!
# Kernel-Checked Bidirectional Equivalences for Readable Symbolic Headlines

Proves zero-strength-loss `↔` equivalences between the readable symbolic binary statements
(`CompRefinesCliBinaryReadable`, `SignalSessionSecureReadable`) and the canonical predicates
(`CompRefinesCliBinary`, `SignalSessionSecure`), plus one-line disproof transfer for all 33
`BugInjection/` symbolic disproofs and parametric binary security from readable refinement.
-/

set_option autoImplicit false

namespace Symbolic.Proofs.Readable.HeadlineEquiv

open DY.Libsignal.Composed.Refinement.Cli (CompRefinesCliBinary RealPrimsAdmissible)
open DY.Libsignal.Composed.Security (SignalSessionSecure)
open DY.Libsignal.Composed.Security.Readable (
  CompRefinesCliBinaryReadable SignalSessionSecureReadable
)

/-- Exact bidirectional equivalence between `CompRefinesCliBinaryReadable` and
`CompRefinesCliBinary`. -/
public theorem compRefinesCliBinaryReadable_iff (bytes : List (BitVec 8)) :
    CompRefinesCliBinaryReadable bytes ↔ CompRefinesCliBinary bytes := by
  constructor
  · rintro ⟨hAdm, elf, hParse, hProg, hRef⟩
    refine ⟨hAdm, elf, hParse, hProg, ?_⟩
    intro interp hContracts hRealPrims ks hWF kb
    dsimp only
    intro evs hTr hInv
    rcases hRef ⟨interp, hContracts, hRealPrims, ks, hWF, kb⟩ evs hTr hInv with
      hExp | ⟨evs₁, ev, evs₂, hEq, g, ss, vis, hE, hC⟩
    · exact Or.inl hExp
    · exact Or.inr ⟨evs₁, ev, evs₂, g, ss, vis, hEq, hE, hC⟩
  · rintro ⟨hAdm, elf, hParse, hProg, hRef⟩
    refine ⟨hAdm, elf, hParse, hProg, ?_⟩
    intro ctx evs hTr hInv
    rcases hRef ctx.interp ctx.hContracts ctx.hRealPrims ctx.ks ctx.hSetupWF ctx.kb
        evs hTr hInv with
      hExp | ⟨evs₁, ev, evs₂, g, ss, vis, hEq, hE, hC⟩
    · exact Or.inl hExp
    · exact Or.inr ⟨evs₁, ev, evs₂, hEq, g, ss, vis, hE, hC⟩

/-- Exact bidirectional equivalence between `SignalSessionSecureReadable` and
`SignalSessionSecure`. -/
public theorem signalSessionSecureReadable_iff (bytes : List (BitVec 8)) :
    SignalSessionSecureReadable bytes ↔ SignalSessionSecure bytes := by
  constructor
  · rintro ⟨hAdm, elf, hParse, hProg, hSec⟩
    refine ⟨hAdm, elf, hParse, hProg, ?_⟩
    intro interp hContracts hRealPrims ks hWF kb
    dsimp only
    intro evs hTr hInv hFresh
    exact hSec ⟨interp, hContracts, hRealPrims, ks, hWF, kb⟩ evs hTr hInv hFresh
  · rintro ⟨hAdm, elf, hParse, hProg, hSec⟩
    refine ⟨hAdm, elf, hParse, hProg, ?_⟩
    intro ctx evs hTr hInv hFresh
    exact hSec ctx.interp ctx.hContracts ctx.hRealPrims ctx.ks ctx.hSetupWF ctx.kb
      evs hTr hInv hFresh

/-- One-line transfer for all 33 `BugInjection/` symbolic disproofs: any refutation of
`SignalSessionSecure mutantBytes` immediately refutes `SignalSessionSecureReadable mutantBytes`. -/
public theorem not_signalSessionSecureReadable_of_not_secure {bytes : List (BitVec 8)}
    (h : ¬ SignalSessionSecure bytes) : ¬ SignalSessionSecureReadable bytes :=
  fun hr => h ((signalSessionSecureReadable_iff bytes).mp hr)

/-- Parametric Theorem 1 transfer: any ELF image `bytes` satisfying `CompRefinesCliBinaryReadable`
satisfies `SignalSessionSecureReadable` via composed model security and refinement preservation. -/
public theorem signalSessionSecureReadable_of_refines {bytes : List (BitVec 8)}
    (href : CompRefinesCliBinaryReadable bytes) :
    SignalSessionSecureReadable bytes :=
  (signalSessionSecureReadable_iff bytes).mpr <|
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsSecBridge.signalSessionSecure_of_refines
      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.model_security_proof
      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_refinement_preservation_cli_proof
      ((compRefinesCliBinaryReadable_iff bytes).mp href)

/-- Real-primitive admissibility (`RealPrimsAdmissible`), without importing `CliElf`. -/
public theorem real_prims_admissible_readable_proof : RealPrimsAdmissible := by
  obtain ⟨interp, hExt, hMatch⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  exact ⟨interp, hExt, hMatch⟩

end Symbolic.Proofs.Readable.HeadlineEquiv
