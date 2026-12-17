/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ExternInterpretationProofDefs
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness

/-!
# Links and Non-Vacuity Checks for `Composed/Cli/Model.lean`

Relates `CompRefinesCliModelMoves` to `LockedReading` under model determinism (`DraftDet`),
proves that `PqModelRel` admits every spec-conforming run with file-system extensionality
(`FilesExt`) as well as every aborted outcome (`rel_of_specs`, `rel_nonempty`), and checks
joint satisfiability of `ExternInterpretationTotalOnUsedSymbols`, `ExternContractsHoldCli`,
and `ModelAgree`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli.ModelLinks.Draft

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PreKeyBundleFields PreKeyMessageFields UnreachedPqxdhPrimitives
  PEParams initiateTapeLen wireWhisper wirePrekey)
open CryptoVerification.SignalSession (PqParty pqInitInputs pqSendInputs pqRecvInputs
  pqxdhExpectedOutcome pqInitModel pqSendModel pqRecvWhisperModel pqRecvPrekeyModel
  PqSessionMatches PqxdhPartyInSpecDomain Inputs Outcome filesOf)

/-- Process input equivalence up to `filesOf` from the CLI migration design draft. -/
@[expose] def InputsEquiv (i i' : Inputs) : Prop :=
  i.argv = i'.argv ∧ i.dirs = i'.dirs ∧ i.stdin = i'.stdin ∧
    ∀ p, filesOf i.files p = filesOf i'.files p

/-- Four-clause call relation from the CLI migration design draft. -/
@[expose] def PqCall (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty) (i₀ : Inputs)
    (o₀ : Outcome) : Prop :=
  (∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen), st.session = none ∧
    i₀ = pqInitInputs W st b t ∧ o₀ = pqxdhExpectedOutcome W i₀ (pqInitModel X W st b t)) ∨
  (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64), m.length < 2 ^ 32 ∧
    i₀ = pqSendInputs W st m r ∧ o₀ = pqxdhExpectedOutcome W i₀ (pqSendModel W st m r.toList)) ∨
  (∃ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 ∧
    i₀ = pqRecvInputs W st (wireWhisper :: c) rc ∧
    o₀ = pqxdhExpectedOutcome W i₀ (pqRecvWhisperModel W st c rc)) ∨
  (∃ (m : PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 ∧
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) ∧
    i₀ = pqRecvInputs W st (wirePrekey :: m.bytes) rc ∧
    o₀ = pqxdhExpectedOutcome W i₀ (pqRecvPrekeyModel X W st m rc))

/-- Five-argument run relation from the CLI migration design draft. -/
@[expose] def PqModelRel (Xof : ExternInterpretation → UnreachedPqxdhPrimitives)
    (Wof : ExternInterpretation → PEParams) (interp : ExternInterpretation) (i : Inputs)
    (o : Outcome) : Prop :=
  ∃ st i₀, PqxdhPartyInSpecDomain (Wof interp) st ∧ InputsEquiv i i₀ ∧
    PqCall (Xof interp) (Wof interp) st i₀ o

end Symbolic.Proofs.Tests.Refinement.Cli.ModelLinks.Draft

namespace Symbolic.Proofs.Tests.Refinement.Cli.ModelLinks

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.E2E (UnreachedPqxdhPrimitives PEParams wirePrekey wireWhisper)
open CryptoVerification.SignalSession (Inputs Outcome CliRun CliHooks CliSpecPqxdh
  CliSpecPqxdhNoMatch PqxdhPartyInSpecDomain OutcomeMatchesModelExceptPath stdinCapBytes
  PqSessionMatches pqSendInputs pqRecvInputs pqxdhExpectedOutcome pqInitModel pqRecvPrekeyModel
  filesOf publicBundleOf sessionFile partyAddress maxPlaintextBytes)

theorem draft_at (Xof : ExternInterpretation → UnreachedPqxdhPrimitives)
    (Wof : ExternInterpretation → PEParams) (interp : ExternInterpretation) (i : Inputs)
    (o : Outcome) :
    Draft.PqModelRel Xof Wof interp i o ↔
      Draft.PqModelRel (fun _ => Xof interp) (fun _ => Wof interp) interp i o := Iff.rfl

theorem inputsEquiv_draft (i i' : Inputs) : InputsEquiv i i' ↔ Draft.InputsEquiv i i' := Iff.rfl

/-- On an input that the draft relation names at `(X, P)` with outcome `o`, every outcome
that meets `PqModelPost` at `P` equals `o`. -/
theorem post_eq_of_draft {interp : ExternInterpretation} {P : PEParams}
    {X : UnreachedPqxdhPrimitives} {i : Inputs} {o o' : Outcome}
    (hd : Draft.PqModelRel (fun _ => X) (fun _ => P) interp i o)
    (hp : PqModelPost interp P i o') : o' = o := by
  obtain ⟨st, i₀, hwf, heq, hc⟩ := hd
  rcases hc with ⟨b, t, hs0, rfl, rfl⟩ | ⟨m, r, hm, rfl, rfl⟩ | ⟨c, rc, hc, rfl, rfl⟩ |
      ⟨m, rc, hm, hmatch, rfl, rfl⟩
  · exact hp.init X st b t hwf hs0 heq
  · exact hp.send st m r hwf hm heq
  · exact hp.recvWhisper st c rc hwf hc heq
  · exact hp.recvPrekey X st m rc hwf hm hmatch heq

/-- On an input the draft names, `PqModelRel` lets the run exit only with the draft's outcome. -/
theorem rel_exited_eq_draft {interp : ExternInterpretation} {P : PEParams}
    {X : UnreachedPqxdhPrimitives} {i : Inputs} {o : Outcome} {code : Nat}
    {out : DY.Libsignal.HwBytes} {files : DirectorySnapshot}
    (hd : Draft.PqModelRel (fun _ => X) (fun _ => P) interp i o)
    (hr : PqModelRel interp P i (some (.exited code out files))) :
    Outcome.exited code out files = o := by
  rcases hr with h | ⟨_, ho, hp⟩
  · cases h
  · cases ho; exact post_eq_of_draft hd hp

theorem cliTraces_mono {Rel Rel' : Inputs → Option Outcome → Prop}
    (h : ∀ i o, Rel i o → Rel' i o) {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {τ : List DY.Libsignal.HwEvents.MachineEvent}
    {calls : List (DY.Participant × Bool)} (htr : CliTracesMoves Rel interp r t τ calls) :
    CliTracesMoves Rel' interp r t τ calls :=
  Symbolic.Proofs.Tests.Refinement.Cli.cliTraces_mono h htr

/-- Model determinism obligation: on an input that the draft relation names with outcome `o`, `o`
meets every clause naming the same call. -/
@[expose] def DraftDet (Xof : ExternInterpretation → UnreachedPqxdhPrimitives)
    (Wof : ExternInterpretation → PEParams) : Prop :=
  ∀ interp i o, Draft.PqModelRel Xof Wof interp i o → PqModelPost interp (Wof interp) i o

/-- Nearest well-typed reading of the design draft's target line (`ω := Unit`; `Agree` ties
`Wof interp` to `interp` by `ModelAgree`; `R` lifts the draft relation to `Option Outcome`). -/
@[expose] def LockedReading (Xof : ExternInterpretation → UnreachedPqxdhPrimitives)
    (Wof : ExternInterpretation → PEParams) : Prop :=
  CompRefinesCliRMoves (ω := Unit) (fun interp _ => ModelAgree interp (Wof interp))
    (fun interp _ i o => ∃ o', o = some o' ∧ Draft.PqModelRel Xof Wof interp i o') initDirs

/-- `CompRefinesCliModelMoves` implies `LockedReading Xof Wof` for every `Xof`, `Wof`,
under `DraftDet`. -/
theorem locked_of_root (Xof : ExternInterpretation → UnreachedPqxdhPrimitives)
    (Wof : ExternInterpretation → PEParams) (hdet : DraftDet Xof Wof)
    (hroot : CompRefinesCliModelMoves) : LockedReading Xof Wof := fun interp hx _ hA r hr =>
  let ⟨S, hS⟩ := hroot interp hx (Wof interp) hA r hr
  ⟨S, fun τ calls htr => hS τ calls
    (cliTraces_mono (fun i _ ⟨o', ho, hd⟩ => ho ▸ .inr ⟨o', rfl, hdet interp i o' hd⟩) htr)⟩

@[expose] def X₀ : UnreachedPqxdhPrimitives :=
  ⟨fun _ => [], fun _ _ _ => [], fun _ _ => [], fun _ _ => [], fun _ => ([], []), fun _ => [],
   fun _ _ _ => false⟩

/-- File-system extensionality of a run up to `InputsEquiv` (allowing `none`). -/
def FilesExt (run : CliRun) : Prop :=
  ∀ i i' : Inputs, InputsEquiv i i' → run i = none ∨ run i = run i'

/-- On within-cap inputs (`i.stdin.length ≤ stdinCapBytes` and `send` plaintext
`≤ maxPlaintextBytes`), `PqModelRel` contains every run that reads files through `filesOf` only and
meets `CliSpecPqxdh`, `CliSpecPqxdhNoMatch`, and `NoMatchSessionFile` at `P` for every `X`. -/
theorem rel_of_specs {run : CliRun} {interp : ExternInterpretation} {P : PEParams}
    (hext : FilesExt run) (hspec : ∀ X, CliSpecPqxdh run X P ∧ CliSpecPqxdhNoMatch run X P)
    (hnoMatchSess : ∀ X st x g m rc, PqxdhPartyInSpecDomain P st → st.session = some (x, g) →
      m.inner.length + 2048 < 2 ^ 32 → (wirePrekey :: m.bytes).length ≤ stdinCapBytes →
      ¬ PqSessionMatches x g m → ∀ o, run (pqRecvInputs P st (wirePrekey :: m.bytes) rc) = some o →
        NoMatchSessionFile X P st x g m rc o)
    (hpkReject : ∀ st body rc, PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
      (wirePrekey :: body).length ≤ stdinCapBytes → parsePreKey body = none →
      ∀ o, run (pqRecvInputs P st (wirePrekey :: body) rc) = some o →
        o = .exited 1 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files))
    (hpkUntyped : ∀ st body q rc, PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
      (wirePrekey :: body).length ≤ stdinCapBytes → parsePreKey body = some q →
      preKeyOfBody? body = none → (∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q) →
      ∀ o, run (pqRecvInputs P st (wirePrekey :: body) rc) = some o →
        o = .exited 1 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files))
    (hpkMatching : ∀ st x g body q rc, PqxdhPartyInSpecDomain P st → st.session = some (x, g) →
      body.length < 2 ^ 32 → (wirePrekey :: body).length ≤ stdinCapBytes →
      parsePreKey body = some q → PqFieldsMatch x g q →
      ∀ o, run (pqRecvInputs P st (wirePrekey :: body) rc) = some o →
        o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: body) rc)
          (pqRecvMatchingFieldsModel P st x g q rc))
    (hpkParsed : ∀ X st body m rc, PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
      (wirePrekey :: body).length ≤ stdinCapBytes → preKeyOfBody? body = some m →
      m.inner.length + 2048 < 2 ^ 32 → (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      ∀ o, run (pqRecvInputs P st (wirePrekey :: body) rc) = some o →
        o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: body) rc)
          (pqRecvPrekeyModel X P st m rc))
    (hpkParsedNm : ∀ X st x g body m rc, PqxdhPartyInSpecDomain P st → st.session = some (x, g) →
      body.length < 2 ^ 32 → (wirePrekey :: body).length ≤ stdinCapBytes →
      preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
      ∀ o, run (pqRecvInputs P st (wirePrekey :: body) rc) = some o →
        OutcomeMatchesModelExceptPath P (pqRecvInputs P st (wirePrekey :: body) rc)
            (sessionFile (partyAddress st.party.other))
            (pqRecvPrekeyModel X P { st with session := none } m rc) o ∧
          NoMatchSessionFile X P st x g m rc o)
    (hinitFiles : ∀ X st files b t, PqxdhPartyInSpecDomain P st → st.session = none →
      BundleFilesFlat files → parseBundleFiles (filesOf files) = some (publicBundleOf b) →
      ∀ o, run (pqInitInputsF P st files t) = some o →
        ScrubAgree o (pqxdhExpectedOutcome P (pqInitInputsF P st files t) (pqInitModel X P st b t)))
    (hinitReject : ∀ st files t, PqxdhPartyInSpecDomain P st → st.session = none →
      BundleFilesFlat files → parseBundleFiles (filesOf files) = none →
      ∀ o, run (pqInitInputsF P st files t) = some o →
        o = .exited 1 [] (filesOf (pqInitInputsF P st files t).files))
    (i : Inputs) (hstdin : i.stdin.length ≤ stdinCapBytes)
    (hsendCap : ∀ st m coins, InputsEquiv i (pqSendInputs P st m coins) →
      m.length ≤ maxPlaintextBytes) :
    run i = none ∨ PqModelRel interp P i (run i) := by
  cases hri : run i with
  | none => exact .inl rfl
  | some o =>
    refine .inr (.inr ⟨o, rfl, ?_⟩)
    have key : ∀ {i₀}, InputsEquiv i i₀ → run i₀ = some o := fun he =>
      ((hext i _ he).resolve_left (by rw [hri]; simp)).symm.trans hri
    have stdin_le {s : List (BitVec 8)} (hs : i.stdin = s) : s.length ≤ stdinCapBytes :=
      hs ▸ hstdin
    have not_gt (s : List (BitVec 8)) (hs : i.stdin = s) : ¬ s.length > stdinCapBytes :=
      Nat.not_lt.mpr (stdin_le hs)
    refine ⟨fun X st b t hwf hs0 he => by
        have h := ((hspec X).1 st hwf).1 b t hs0; rw [key he] at h; exact Option.some.inj h,
      fun st m coins hwf hm he => by
        have h := ((hspec X₀).1 st hwf).2.1 m coins hm
        rw [ite_eq_right (not_gt m he.2.2.1),
          ite_eq_right (Nat.not_lt.mpr (hsendCap st m coins he)), key he] at h
        exact Option.some.inj h,
      fun st body rc hwf hb he => by
        have h := ((hspec X₀).1 st hwf).2.2.1 body rc hb
        rw [ite_eq_right (not_gt (wireWhisper :: body) he.2.2.1), key he] at h
        exact Option.some.inj h,
      fun X st m rc hwf hm hmatch he => by
        have h := ((hspec X).1 st hwf).2.2.2.1 m rc hm hmatch
        rw [ite_eq_right (not_gt (wirePrekey :: m.bytes) he.2.2.1), key he] at h
        exact Option.some.inj h,
      fun X st x g m rc hwf hs hm hnm he => by
        have h := (hspec X).2 st hwf x g hs m rc hm hnm
        rw [ite_eq_right (not_gt (wirePrekey :: m.bytes) he.2.2.1)] at h
        obtain ⟨_, h₁, hobs⟩ := h; rw [key he] at h₁; cases h₁; exact hobs,
      fun st c rc hwf hc h1 h2 he => by
        have h := ((hspec X₀).1 st hwf).2.2.2.2.1 c rc hc h1 h2
        rw [ite_eq_right (not_gt c he.2.2.1), key he] at h; exact Option.some.inj h,
      fun X st x g m rc hwf hs hm hnm he =>
        hnoMatchSess X st x g m rc hwf hs hm (stdin_le he.2.2.1) hnm o (key he),
      fun st body rc hwf hlen hp he =>
        hpkReject st body rc hwf hlen (stdin_le he.2.2.1) hp o (key he),
      fun st body q rc hwf hlen hp hpk hnm he =>
        hpkUntyped st body q rc hwf hlen (stdin_le he.2.2.1) hp hpk hnm o (key he),
      fun st x g body q rc hwf hs hlen hp hfm he =>
        hpkMatching st x g body q rc hwf hs hlen (stdin_le he.2.2.1) hp hfm o (key he),
      fun X st body m rc hwf hlen hpk hin hsm he =>
        hpkParsed X st body m rc hwf hlen (stdin_le he.2.2.1) hpk hin hsm o (key he),
      fun X st x g body m rc hwf hs hlen hpk hin hnm he =>
        hpkParsedNm X st x g body m rc hwf hs hlen (stdin_le he.2.2.1) hpk hin hnm o (key he),
      fun X st files b t hwf hs hflat hparse he =>
        hinitFiles X st files b t hwf hs hflat hparse o (key he),
      fun st files t hwf hs hflat hparse he =>
        hinitReject st files t hwf hs hflat hparse o (key he)⟩

theorem rel_nonempty (interp : ExternInterpretation) (P : PEParams) (i : Inputs) :
    PqModelRel interp P i (some .aborted) := .inl rfl

theorem hooksAgree_iff_modelAgree (interp : ExternInterpretation) (W : CliHooks) :
    HooksMatchInterpretation interp W ↔ ModelAgree interp ⟨W.C, W.Q⟩ := Iff.rfl

/-- Joint satisfiability of `ExternInterpretationTotalOnUsedSymbols`, `ExternContractsHoldCli`,
and `ModelAgree`. -/
theorem modelAgree_satisfiable : ∃ (interp : ExternInterpretation) (P : PEParams),
      ExternInterpretationTotalOnUsedSymbols interp ∧ ExternContractsHoldCli interp ∧
      ModelAgree interp P := by
  obtain ⟨interp, W, ht, hx, hA⟩ :=
    Symbolic.Proofs.Tests.Refinement.Cli.comp_externsSatisfiable_cli_test
  exact ⟨interp, ⟨W.C, W.Q⟩, ht, hx, (hooksAgree_iff_modelAgree interp W).1 hA⟩

#print axioms DY.Libsignal.Composed.Refinement.Cli.ModelAgree
#print axioms DY.Libsignal.Composed.Refinement.Cli.InputsEquiv
#print axioms DY.Libsignal.Composed.Refinement.Cli.PqModelPost
#print axioms DY.Libsignal.Composed.Refinement.Cli.PqModelRel
#print axioms DY.Libsignal.Composed.Refinement.Cli.CompRefinesCliModelMoves
#print axioms draft_at
#print axioms inputsEquiv_draft
#print axioms post_eq_of_draft
#print axioms rel_exited_eq_draft
#print axioms cliTraces_mono
#print axioms locked_of_root
#print axioms rel_of_specs
#print axioms rel_nonempty
#print axioms hooksAgree_iff_modelAgree
#print axioms modelAgree_satisfiable

end Symbolic.Proofs.Tests.Refinement.Cli.ModelLinks
