/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase

/-!
# `libsignal-cli` CLI Harness, I/O, Handshake & Ratchet Subsystem Specification

Re-exports the pure definitions from `LibsignalBinary.UntrustedSpecs.Cli.SpecDefs` into
`LibsignalBinary.Proofs.Cli.Spec`, proves the `InputsEquivRaw` extensionality corollaries, and
states `CliSatisfiesModule pl` for `GeneratedLean.CliAtoms`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Spec

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp memPool)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen CliRunsTo Inputs cliRun
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (
  FilesVisibleRaw InputsEquivRaw LoadableFile loadState_eq_of_inputsEquiv_of_visible_of_loadable
)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Cli.Base (CliPlacement)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliFullPlacement LibsignalCliStaticLoaded LibsignalCliStaticWritable
)

export CryptoVerification.SignalSession (pkVecTag? pkToE?)

export LibsignalBinary.UntrustedSpecs.Cli (
  pqSessionOf SessMatchesPm instDecidableSessMatchesPm pqRecvMatchingPmModel noMatchRecordBytes
  NoMatchSessionFilePure ofLe32 readU32LE splitId splitSigned normDjbKey normKyberKey
  parseBundleDir bundleReadNames BundleReadWithinCap instDecidableBundleReadWithinCap
  BundleFilesFlatRaw pqInitInputsFRaw IsFsTwin CliExtendedForTwins CliExtendedElfCorrect
  CliExtendedBinaryCorrect
)

/-! ## `InputsEquivRaw` Extensionality for `cliRun` and `CliReachesSampleNttStuck` -/

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`, `cliRun elf` produces identical
outcomes on `i` and `i'`. -/
theorem cliRun_eq_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    cliRun elf i = cliRun elf i' := by
  have hls := loadState_eq_of_inputsEquiv_of_visible_of_loadable elf heq hvis hvis' hload hload'
  unfold cliRun CliRunsTo
  rw [hls]

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`, `CliReachesSampleNttStuck elf`
is invariant between `i` and `i'`. -/
theorem cliReachesSampleNttStuck_iff_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    CliReachesSampleNttStuck elf i ↔ CliReachesSampleNttStuck elf i' := by
  have hls := loadState_eq_of_inputsEquiv_of_visible_of_loadable elf heq hvis hvis' hload hload'
  unfold CliReachesSampleNttStuck
  simp only [hls]

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`,
`CliReachesSampleNttStuckKeygen elf` is invariant between `i` and `i'`. -/
theorem cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    CliReachesSampleNttStuckKeygen elf i ↔ CliReachesSampleNttStuckKeygen elf i' := by
  have hls := loadState_eq_of_inputsEquiv_of_visible_of_loadable elf heq hvis hvis' hload hload'
  unfold CliReachesSampleNttStuckKeygen
  simp only [hls]

/-! ## Subsystem Contract (`CliSatisfiesModule`) -/

/-- Abstract `SatisfiesModule` contract for the CLI subsystem (`CliAtoms` `main` +
`libsignal_cli_io` + `libsignal_cli_{handshake,ratchet}` composed over `MuslRust`, `Mallocng`,
`RustStd`, `Runtime`, `Wire`, `Crypto`, `Protocol`, and `Spqr` in `LibsignalBinary`). -/
structure CliSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : CliPlacement pl
  /-- Whole-process functional correctness and totality for any `ET_EXEC` ELF `elf` carved at `pl`
      whose loaded/writable segments satisfy `LibsignalCliStaticLoaded` and
      `LibsignalCliStaticWritable`. -/
  elf_extended_correct :
    ∀ {elf : ElfImage} {phdrAddr entryAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
      {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx WritableInit : SepProp},
      LibsignalCliFullPlacement pl entryAddr →
      elf.WellFormed = true →
      elf.entry = entryAddr →
      elf.phdrVaddr = phdrAddr →
      elf.phent = 56 →
      elf.phnum = phnum →
      elf.brkStart.toNat ≤ STACK_BASE_MIN →
      (∀ {inputs : ProcessInputs} {s0 : State},
        elf.loadState inputs = .ok s0 →
        memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
          |==> (LoadedCtx ∗ WritableInit)) →
      MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes →
      (LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
      (WritableInit ⊢ LibsignalCliStaticWritable pl) →
      CryptoSampleNttSymtab elf pl →
      CliExtendedElfCorrect elf

end LibsignalBinary.Proofs.Cli.Spec
