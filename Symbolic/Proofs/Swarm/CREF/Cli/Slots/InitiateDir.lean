/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDirAux
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure

/-!
# Alice Directory Invariant and `CliTurn` Transitions for `init`

Relates `CliTurn` directory snapshots to Alice's `PqParty` state across `records` lookup
and exit-0 `CliTurn.after` transitions.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.SignalSession

/-- Alice's directory invariant at a CLI directory `d`:
`st` is a well-formed `AlicePqParty` (`PqxdhPartyInSpecDomain P st`) whose encoded directory
`filesOf` agrees with `d` at every path. -/
structure AliceDirState (interp : ExternInterpretation) (P : PEParams)
    (r : ProtocolSetup) (d : DirectorySnapshot) (st : PqParty) : Prop where
  alice  : AlicePqParty interp r st
  wf     : PqxdhPartyInSpecDomain P st
  dir_eq : d = filesOf (encodeDir P st)

theorem encodeRecordX_ne_nil (x : RecordExtras) (g : GhostState HwBytes) :
    encodeRecordUnderExtras (fun _ => x) g ≠ [] :=
  Symbolic.Swarm.CREF.Cli.encodeRecordX_ne_nil x g

theorem alicePqParty_records_eq {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (hEq : ExternCryptoLawsHold interp)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {t : CliTurn} {st : PqParty}
    (halice : AlicePqParty interp r st) (hdir : t.dirs r.alice = filesOf (encodeDir P st)) :
    t.records r r.alice = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  unfold CliTurn.records; rw [hdir, encodeDir_of_alicePqParty hagree hEq hwf halice]
  cases hs : st.session with
  | none =>
    have hnone : filesOf (commonFiles interp r r.alice) (sessionPathOf r r.alice) = none := by
      rw [filesOf_eq_optFold (alicePathList_commonFiles interp r), sessionPathOf_alice_eq]
      refine foldl_false_eq_none _ _ fun f hf => ?_
      unfold commonFiles at hf
      simp only [peerNameOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
      have hne : ∀ p : String, (Arm64.normalizePath p).head? ≠ some "sessions" →
          SamePath (sessionFile ⟨bobUuid, 1⟩) p = false := fun p h => by
        unfold SamePath; rw [normalizePath_sessionFile_bob1]
        exact beq_false_of_ne fun he => h (by rw [← he]; rfl)
      rcases hf with rfl | rfl | rfl | rfl <;> (dsimp only; exact hne _ (by decide))
    simp only [List.append_nil, Option.map_none, hnone]
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hsess_al :
        AlicePathList [(sessionPathOf r r.alice, encodeRecordUnderExtras (fun _ => x) g)] := by
      intro f hf; rw [List.mem_singleton] at hf; subst hf
      dsimp only; rw [sessionPathOf_alice_eq]; simp [aliceKeepPaths]
    rw [filesOf_append_of_alicePaths (alicePathList_commonFiles interp r) hsess_al,
      filesOf_eq_optFold hsess_al]
    simp [encodeRecordX_ne_nil x g]

theorem AliceDirState.records_eq {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (hEq : ExternCryptoLawsHold interp)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {t : CliTurn} {st : PqParty}
    (hd : AliceDirState interp P r (t.dirs r.alice) st) :
    t.records r r.alice = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g :=
  alicePqParty_records_eq hagree hEq hwf hd.alice hd.dir_eq

theorem AliceDirState.after_exit0 {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (hEq : ExternCryptoLawsHold interp)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {t : CliTurn} {st : PqParty}
    (hd : AliceDirState interp P r (t.dirs r.alice) st) (hsess_none : st.session = none)
    {c : CliCall} {peer : Address} {dir : String} (hparty : c.party = r.alice)
    (hcmd : c.cmd = .init peer dir) (bE : PreKeyBundleFields)
    (tVec : List.Vector (BitVec 8) initiateTapeLen) {st' : PqParty}
    (hal' : AlicePqParty interp r st') (hwf' : PqxdhPartyInSpecDomain P st')
    (x : RecordExtras) (g : GhostState HwBytes) (hsess' : st'.session = some (x, g)) :
    let t' := t.after r c 0 [] (filesOf ((pqInitInputs P st bE tVec).files ++ encodeDir P st'))
    AliceDirState interp P r (t'.dirs r.alice) st' ∧
    (∀ q, q ≠ r.alice → t'.dirs q = t.dirs q) ∧
    t'.sent = t.sent ∧
    t'.bobOff = t.bobOff ∧
    t'.opkUsed r = t.opkUsed r ∧
    t'.leakRecords r = fun q =>
      if q = r.alice then some (encodeRecordUnderExtras (fun _ => x) g) else t.leakRecords r q := by
  intro t'
  have hnot_pknm : ¬ PreKeyNoMatch r t c := fun ⟨hp_bob, _⟩ => hwf.1 (hparty.symm.trans hp_bob)
  have hdirs_other : ∀ q, q ≠ r.alice → t'.dirs q = t.dirs q := fun q hq => by
    simp [t', CliTurn.after, hparty, hq]
  have hbobOff : t'.bobOff = t.bobOff := by simp [t', CliTurn.after, hnot_pknm]
  have hscr : scrub (filesOf ((pqInitInputs P st bE tVec).files ++ encodeDir P st')) =
      filesOf (encodeDir P st') :=
    Symbolic.Swarm.CREF.Cli.scrub_filesOf_pqInputs_accept P st st' _ _ _ _
      (Symbolic.Swarm.CREF.Cli.regularFileList_bundle_files (publicBundleOf bE))
      (Symbolic.Swarm.CREF.Cli.isScrubbedPath_bundle_files (publicBundleOf bE)) fun f hf => by
        rw [encodeDir_of_alicePqParty hagree hEq hwf hd.alice, hsess_none, List.append_nil] at hf
        rw [encodeDir_of_alicePqParty hagree hEq hwf hal', hsess']
        exact ⟨f, List.mem_append_left _ hf, rfl⟩
  have hd' : AliceDirState interp P r (t'.dirs r.alice) st' :=
    ⟨hal', hwf', by simp [t', CliTurn.after, hparty, hscr]⟩
  refine ⟨hd', hdirs_other, by simp [t', CliTurn.after, hcmd], hbobOff,
    by unfold CliTurn.opkUsed; rw [hdirs_other r.bob hwf.1.symm], ?_⟩
  funext q; by_cases hqa : q = r.alice
  · subst hqa
    simp only [↓reduceIte, CliTurn.leakRecords, hwf.1, and_false,
      hd'.records_eq hagree hEq hwf, hsess', Option.map_some]
  · simp only [hqa, ↓reduceIte, CliTurn.leakRecords, hbobOff, CliTurn.records, hdirs_other q hqa]

end Symbolic.Swarm.CREF.Cli.Slots
