/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShape
public import BugInjection.Framework.DirectElfCompat
public import Symbolic.Proofs.LegacyFromInit.Binary

/-!
# Direct-ELF and Real-Primitive CLI Refinement Shapes and Disproof Lemmas

Bug-injection harness infrastructure outside every promoted headline's trusted base. Defines
`CliSetupMatchesReal`, `cliCompShapeElf`, `cliCompShapeRealSpec`, `cliCompShapeSpqr`, and
`cliCompShapeReal` over `elfRelGuarded elf` and `elfRel elf` (`Program.pureMem`), together with the
witness-to-disproof lemmas refuting `SignalSessionSecureForLegacy` and `SignalSessionSecureLegacy`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection

open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement.Cli
  (CliTraces CliTurn CoinsFresh ExternContractsHoldCli InvertsGuarded
   RealPrimsMatch RealSpqrMatch elfRel initDirs
   realSpqrMatch_withRealSpqr withRealSpqr)

/-- Real-primitive witness compatibility predicate: `SetupMatches { w with kyberCts := [] } iw.1 r`
together with `ExternContractsHoldCli iw.1` and `RealPrimsMatch iw.1`. Clearing `kyberCts` avoids
assuming zero-failure Kyber-1024 roundtrip over all `2^256` coins while preserving all setup key,
signature, registration-ID, and `CoinsFresh` bindings of `w`. -/
def CliSetupMatchesReal (w : PQXDHSpqrSetup)
    (iw : CryptoProofLib.Refinement.ExternInterpretation ×
      CryptoVerification.SignalSession.CliHooks)
    (r : DY.Libsignal.Composed.Refinement.ProtocolSetup) : Prop :=
  SetupMatches { w with kyberCts := [] } iw.1 r ∧
    ExternContractsHoldCli iw.1 ∧
    RealPrimsMatch iw.1

/-- Direct-ELF variant of `cliCompShape` parameterized by `.symtab`-resolved `addrs`
(definitionally `cliCompShape` under `Program.pureMem`). -/
def cliCompShapeElf (_addrs : CryptoVerification.SignalSession.CliElfAddrs) : RefinementShape :=
  cliCompShape

/-- Variant of `cliCompShape` whose `ghostOk` pins the seven SPQR fields of `S` to real SPQR V1
semantics (`RealSpqrMatch S`). -/
def cliCompShapeRealSpec : RefinementShape :=
  { cliCompShape with
    ghostOk := fun _ _ S => RealSpqrMatch S }

/-- Variant of `cliCompShape` whose `ghostOk` requires `RealSpqrMatch S`, whose `contracts` require
`RealPrimsMatch`, and whose `traces` relation uses `elfRel elf` (no `RealHooksAgreeOnInput`
filter). -/
def cliCompShapeReal (_addrs : CryptoVerification.SignalSession.CliElfAddrs) : RefinementShape :=
  { cliCompShapeRealSpec with
    contracts := fun iw _ => ExternContractsHoldCli iw.1 ∧ RealPrimsMatch iw.1
    traces := fun elf iw r evs =>
      CliTraces (elfRel elf) iw.1 r (CliTurn.init (initDirs iw.1 r)) evs ∧
        InvertsGuarded iw.1 r evs }

/-- Lifts a `cliCompShape.SpecHalf` (`ghostOk = True`) to `cliCompShapeRealSpec.SpecHalf`
(`ghostOk = RealSpqrMatch`). -/
theorem specHalf_realSpec_of_specHalf
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop} {τ : List CliEvent}
    (hs : cliCompShape.SpecHalf fits τ) :
    cliCompShapeRealSpec.SpecHalf fits τ :=
  fun iw r hfit => ⟨(hs iw r hfit).1, fun S _ => (hs iw r hfit).2 S trivial⟩

/-- Alias for `cliCompShapeRealSpec` used across parallel real-primitive disproof branches. -/
abbrev cliCompShapeSpqr : RefinementShape := cliCompShapeRealSpec

/-- Refutes `SignalSessionSecureForLegacy` at `elfRel elf` for any ELF parsed and `.symtab`-resolved from
`bytes` given `cliCompShapeRealSpec.SpecHalf` (`RealSpqrMatch`), real-primitive direct-ELF
`ImplHalf`, and `CoinsFresh`. -/
theorem not_signalSessionSecureForReal_of_realSpec_witness
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop} {τ : List CliEvent}
    {bytes : List (BitVec 8)}
    (hs : cliCompShapeRealSpec.SpecHalf fits τ)
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf fits elf τ)
    (hcf : ∀ iw r, fits iw r → CoinsFresh r τ) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy (elfRel elf) := by
  intro elf addrs hparse hres hsec
  obtain ⟨⟨interp, W⟩, r, hfit, ⟨hc, hReal⟩, htr, hg⟩ := hi elf addrs hparse hres
  obtain ⟨hwf, hne⟩ := hs (interp, W) r hfit
  obtain ⟨T, hall⟩ := hsec interp hc hReal r hwf
  refine hne (withRealSpqr interp T) (realSpqrMatch_withRealSpqr interp T) ?_
  rcases hall τ htr hg (hcf (interp, W) r hfit) with
    ⟨hex, _⟩ | ⟨evs₁, ev, evs₂, heq, ⟨g, ss, vis, hE, hN⟩, _⟩
  · exact Or.inl hex
  · exact Or.inr ⟨evs₁, ev, evs₂, g, ss, vis, heq, hE, hN⟩

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF witness with
`cliCompShapeRealSpec.SpecHalf` (`RealSpqrMatch S`). -/
theorem not_signalSessionSecureReal_of_realSpec_witness
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop} {τ : List CliEvent}
    {bytes : List (BitVec 8)}
    (hs : cliCompShapeRealSpec.SpecHalf fits τ)
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf fits elf τ)
    (hcf : ∀ iw r, fits iw r → CoinsFresh r τ) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes := by
  rintro ⟨_hadm, elf, hparse, _hprog, hsec⟩
  exact not_signalSessionSecureForReal_of_realSpec_witness hs hi hcf
    elf (CryptoVerification.SignalSession.cliElfAddrsOfElf elf) hparse rfl hsec

/-- Alias for `not_signalSessionSecureForReal_of_realSpec_witness`. -/
abbrev not_signalSessionSecureFor_real_of_spqr_witness :=
  @not_signalSessionSecureForReal_of_realSpec_witness

/-- Alias for `not_signalSessionSecureReal_of_realSpec_witness`. -/
abbrev not_signalSessionSecureReal_of_spqr_witness :=
  @not_signalSessionSecureReal_of_realSpec_witness

/-- Refutes `SignalSessionSecureForLegacy` at `elfRel elf` for any ELF parsed and `.symtab`-resolved from
`bytes` given `SpecHalf`, real-primitive direct-ELF `ImplHalf`, and `CoinsFresh`. -/
theorem not_signalSessionSecureFor_real_of_witness
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop} {τ : List CliEvent}
    {bytes : List (BitVec 8)}
    (hs : cliCompShape.SpecHalf fits τ)
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf fits elf τ)
    (hcf : ∀ iw r, fits iw r → CoinsFresh r τ) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy (elfRel elf) :=
  not_signalSessionSecureForReal_of_realSpec_witness (specHalf_realSpec_of_specHalf hs) hi hcf

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF witness (`SpecHalf`,
real-primitive `ImplHalf` on the parsed `elf` and `.symtab`-resolved `addrs`, and `CoinsFresh`). -/
theorem not_signalSessionSecureReal_of_witness
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop} {τ : List CliEvent}
    {bytes : List (BitVec 8)}
    (hs : cliCompShape.SpecHalf fits τ)
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf fits elf τ)
    (hcf : ∀ iw r, fits iw r → CoinsFresh r τ) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness (specHalf_realSpec_of_specHalf hs) hi hcf

end Symbolic.BugInjection
