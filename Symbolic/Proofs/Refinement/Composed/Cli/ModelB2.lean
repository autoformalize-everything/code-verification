/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ModelV2SlotsBase
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.Cli.TopEvents
import Symbolic.Proofs.Swarm.UA.Assembly
import Symbolic.Proofs.Swarm.UA.SlotInit
import Symbolic.Proofs.Swarm.UA.SlotRecvW
import Symbolic.Proofs.Swarm.UA.SlotRpkNO
import Symbolic.Proofs.Swarm.UA.SlotRpkProm
import Symbolic.Proofs.Swarm.UA.SlotSend
import Symbolic.Proofs.Swarm.UA.Top
import Symbolic.Proofs.Swarm.UA.XlateInv

/-!
# Guarded Bounded-I/O Model Relation and Machine-Free Refinement

Defines the bounded-I/O postcondition `PqModelPostB2` and run relation `PqModelRelB2`, reduces
within-cap steps to `PqModelPost`, maps above-cap rejected steps to `RunRejected`, and proves
`comp_refines_cli_model_b2` from `comp_refines_cli_model`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli.ParD3
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (PreKeyBundleFields PreKeyMessageFields UnreachedPqxdhPrimitives PEParams
  RecordExtras initiateTapeLen wireWhisper wirePrekey djbKey)
open LibsignalBinary.UntrustedSpecs.SignalSession (loadable_pqRecvInputs)
open CryptoVerification.SignalSession (Inputs Outcome PqParty PublicBundle filesOf encodeDir pqInputs
  pqInitInputs pqSendInputs pqRecvInputs pqxdhExpectedOutcome pqInitModel pqSendModel
  pqRecvWhisperModel pqRecvPrekeyModel PqSessionMatches PqxdhPartyInSpecDomain
  OutcomeMatchesModelExceptPath sessionFile partyAddress publicBundleOf bundleDir coinsFile
  stdioPaths stdinCapBytes maxPlaintextBytes fileCapBytes Cmd)
open Symbolic.Swarm.CREF.Cli (interpOfParams initDirs_interpOfParams RegularFileList
  regularFileList_encodeDir regularFile_root filesOf_append_of_regular filesOf_eq_none_of_forall_ne
  filesOf_ne_none_of_mem isScrubbedPath_encodeDir isScrubbedPath_congr IsScrubbedPath
  scrub_filesOf_pqInputs_reject inputsEquiv_pqInputs inputsEquiv_pqSendInputs inputsEquiv_pqRecvInputs
  records_of_pqPartyInv keyToBytes32_bytesToKey32 bytesToVec_toList_of_len peerOf_eq_addrE_other)
open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)

/-! ## Guarded model postcondition and relation -/

/-- The five bundle filenames opened by `read_bundle`. -/
@[expose] def bundleReadNamesB2 : List String :=
  ["identity-key", "registration-id", "signed-pre-key", "kyber-pre-key", "one-time-pre-key"]

/-- Every bundle file under `dirName` has length at most `fileCapBytes`. -/
@[expose] def BundleReadWithinCapB2 (d : DirectorySnapshot) (dirName : String) : Prop :=
  ∀ name ∈ bundleReadNamesB2, ((d (dirName ++ "/" ++ name)).getD []).length ≤ fileCapBytes

instance (d : DirectorySnapshot) (dirName : String) :
    Decidable (BundleReadWithinCapB2 d dirName) := by
  unfold BundleReadWithinCapB2; infer_instance

/-- Guarded PQXDH model postcondition incorporating `stdinCapBytes`, `maxPlaintextBytes`, and
`fileCapBytes` rejection outcomes. -/
structure PqModelPostB2 (_interp : ExternInterpretation) (P : PEParams) (i : Inputs)
    (o : Outcome) : Prop where
  init : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none →
    InputsEquiv i (pqInitInputs P st b t) →
    o = pqxdhExpectedOutcome P (pqInitInputs P st b t) (pqInitModel X P st b t)
  send : ∀ (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64),
    PqxdhPartyInSpecDomain P st → m.length < 2 ^ 32 →
    InputsEquiv i (pqSendInputs P st m coins) →
    o = if m.length > stdinCapBytes then
        .exited 2 [] (filesOf (pqSendInputs P st m coins).files)
      else if m.length > maxPlaintextBytes then
        .exited 1 [] (filesOf (pqSendInputs P st m coins).files)
      else
        pqxdhExpectedOutcome P (pqSendInputs P st m coins) (pqSendModel P st m coins.toList)
  recvWhisper : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    InputsEquiv i (pqRecvInputs P st (wireWhisper :: body) rc) →
    o = if (wireWhisper :: body).length > stdinCapBytes then
        .exited 2 [] (filesOf (pqRecvInputs P st (wireWhisper :: body) rc).files)
      else
        pqxdhExpectedOutcome P (pqRecvInputs P st (wireWhisper :: body) rc)
          (pqRecvWhisperModel P st body rc)
  recvPrekey : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (m : PreKeyMessageFields)
      (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: m.bytes) rc) →
    o = if (wirePrekey :: m.bytes).length > stdinCapBytes then
        .exited 2 [] (filesOf (pqRecvInputs P st (wirePrekey :: m.bytes) rc).files)
      else
        pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: m.bytes) rc)
          (pqRecvPrekeyModel X P st m rc)
  recvPrekeyNoMatch : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → m.inner.length + 2048 < 2 ^ 32 →
    ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: m.bytes) rc) →
    if (wirePrekey :: m.bytes).length > stdinCapBytes then
      o = .exited 2 [] (filesOf (pqRecvInputs P st (wirePrekey :: m.bytes) rc).files)
    else
      OutcomeMatchesModelExceptPath P (pqRecvInputs P st (wirePrekey :: m.bytes) rc)
        (sessionFile (partyAddress st.party.other))
        (pqRecvPrekeyModel X P { st with session := none } m rc) o
  recvOther : ∀ (st : PqParty) (c : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → c.length < 2 ^ 32 →
    c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
    InputsEquiv i (pqRecvInputs P st c rc) →
    o = if c.length > stdinCapBytes then
        .exited 2 [] (filesOf (pqRecvInputs P st c rc).files)
      else
        .exited 1 [] (filesOf (pqRecvInputs P st c rc).files)
  recvPrekeyNoMatchSession : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → m.inner.length + 2048 < 2 ^ 32 →
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes →
    ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: m.bytes) rc) →
    NoMatchSessionFile X P st x g m rc o
  recvOverStdinCap : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → (wirePrekey :: body).length < 2 ^ 32 →
    (wirePrekey :: body).length > stdinCapBytes →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = .exited 2 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files)
  recvPrekeyReject : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = none →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = .exited 1 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files)
  recvPrekeyUntyped : ∀ (st : PqParty) (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = some q → preKeyOfBody? body = none →
    (∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = .exited 1 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files)
  recvPrekeyMatching : ∀ (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = some q → PqFieldsMatch x g q →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: body) rc)
      (pqRecvMatchingFieldsModel P st x g q rc)
  recvPrekeyParsed : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes)
      (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: body) rc)
      (pqRecvPrekeyModel X P st m rc)
  recvPrekeyParsedNoMatch : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (body : HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    OutcomeMatchesModelExceptPath P (pqRecvInputs P st (wirePrekey :: body) rc)
        (sessionFile (partyAddress st.party.other))
        (pqRecvPrekeyModel X P { st with session := none } m rc) o ∧
      NoMatchSessionFile X P st x g m rc o
  initFiles : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (files : List (String × HwBytes))
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none → BundleFilesFlat files →
    BundleReadWithinCapB2 (filesOf files) bundleDir →
    parseBundleFiles (filesOf files) = some (publicBundleOf b) →
    InputsEquiv i (pqInitInputsF P st files t) →
    ScrubAgree o (pqxdhExpectedOutcome P (pqInitInputsF P st files t) (pqInitModel X P st b t))
  initOverFileCap : ∀ (st : PqParty) (files : List (String × HwBytes))
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none → BundleFilesFlat files →
    ¬ BundleReadWithinCapB2 (filesOf files) bundleDir →
    InputsEquiv i (pqInitInputsF P st files t) →
    o = .exited 1 [] (filesOf (pqInitInputsF P st files t).files)
  initReject : ∀ (st : PqParty) (files : List (String × HwBytes))
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none → BundleFilesFlat files →
    parseBundleFiles (filesOf files) = none →
    InputsEquiv i (pqInitInputsF P st files t) →
    o = .exited 1 [] (filesOf (pqInitInputsF P st files t).files)

/-- Guarded PQXDH run relation allowing aborts, missing outcomes, or `PqModelPostB2` exits. -/
@[expose] def PqModelRelB2 (interp : ExternInterpretation) (P : PEParams) (i : Inputs)
    (o : Option Outcome) : Prop :=
  (o = some .aborted ∨ o = none) ∨ ∃ out_o, o = some out_o ∧ PqModelPostB2 interp P i out_o

/-- Whole-protocol CLI refinement instantiated with `ModelAgree` and `PqModelRelB2`. -/
@[expose] def CompRefinesCliModelB2 : Prop :=
  CompRefinesCli ModelAgree PqModelRelB2

/-! ## Within-cap reduction -/

/-- Whether a CLI call's inputs satisfy the bounded-I/O limits (`fileCapBytes`, `maxPlaintextBytes`,
`stdinCapBytes`). -/
@[expose] def CallWithinCap (c : CliCall) : Prop :=
  match c.cmd with
  | .keygen _ _ => False
  | .init _ _ => BundleReadWithinCapB2 (filesOf c.bundle) bundleDir
  | .send _ => c.stdin.length ≤ maxPlaintextBytes
  | .recv _ => c.stdin.length ≤ stdinCapBytes

instance (c : CliCall) : Decidable (CallWithinCap c) := by
  unfold CallWithinCap; cases c.cmd <;> infer_instance

private theorem maxPlaintextBytes_le_stdinCapBytes : maxPlaintextBytes ≤ stdinCapBytes := by
  decide

private theorem bundleReadName_props {name : String} (hm : name ∈ bundleReadNamesB2) :
    (bundleDir ++ "/" ++ name) ∉ stdioPaths ∧
    IsScrubbedPath (bundleDir ++ "/" ++ name) = true ∧
    Arm64.normalizePath (bundleDir ++ "/" ++ name) ≠ Arm64.normalizePath coinsFile := by
  simp only [bundleReadNamesB2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

private theorem filesOf_encodeDir_bundle_none (P : PEParams) (st : PqParty) {p : String}
    (hscr : IsScrubbedPath p = true) : filesOf (encodeDir P st) p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_encodeDir P st) fun f hf heq => by
    have := (isScrubbedPath_congr heq).symm.trans hscr
    rw [isScrubbedPath_encodeDir P st f hf] at this; cases this

private theorem regularFile_coins (coins : HwBytes) : RegularFileList [(coinsFile, coins)] :=
  regularFile_root (by decide) (by decide) (by decide) (by decide)

private theorem filesOf_extra_bundle_eq {bundle : List (String × HwBytes)}
    (hflat : BundleFilesFlat bundle) (coins : HwBytes) {p : String}
    (hne : Arm64.normalizePath p ≠ Arm64.normalizePath coinsFile) :
    filesOf (bundle ++ [(coinsFile, coins)]) p = filesOf bundle p := by
  have hreg_c := regularFile_coins coins
  rw [filesOf_append_of_regular (regularFileList_of_bundleFilesFlat hflat) hreg_c p]
  have hc_none : filesOf [(coinsFile, coins)] p = none :=
    filesOf_eq_none_of_forall_ne hreg_c fun f hf heq => by
      rcases List.mem_singleton.mp hf with rfl; exact hne heq
  simp [hc_none]

private theorem filesOf_pqInitInputsF_bundle_eq (P : PEParams) (st : PqParty)
    {files : List (String × HwBytes)} (hflat : BundleFilesFlat files)
    (t : List.Vector (BitVec 8) initiateTapeLen) {name : String} (hm : name ∈ bundleReadNamesB2) :
    filesOf (pqInitInputsF P st files t).files (bundleDir ++ "/" ++ name) =
      filesOf files (bundleDir ++ "/" ++ name) := by
  obtain ⟨_, hscr, hne⟩ := bundleReadName_props hm
  change filesOf (encodeDir P st ++ files ++ [(coinsFile, t.toList)]) _ = _
  rw [List.append_assoc,
    filesOf_append_of_regular (regularFileList_encodeDir P st)
      ((regularFileList_of_bundleFilesFlat hflat).append (regularFile_coins t.toList)),
    filesOf_extra_bundle_eq hflat t.toList hne,
    filesOf_encodeDir_bundle_none P st hscr, Option.or_none]

theorem pqModelPost_of_b2_withinCap {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {t : CliTurn} {c : CliCall} {i : Inputs} {o : Outcome} {st₀ : PqParty}
    (hnext : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hdir₀ : t.dirs c.party = filesOf (encodeDir P st₀)) (hcap : CallWithinCap c)
    (hpost : PqModelPostB2 interp P i o) : PqModelPost interp P i o := by
  have hrecv_le : ∀ {st : PqParty} {s : HwBytes} {rc : BitVec 256},
      InputsEquiv i (pqRecvInputs P st s rc) → s.length ≤ stdinCapBytes := fun {_} {s} {_} heq => by
    have ha := hin.1.symm.trans heq.1
    cases hm : c.cmd <;> rw [hm] at ha <;> simp [Cmd.argv, pqRecvInputs, pqInputs] at ha
    have hst_eq : s = c.stdin := heq.2.2.1.symm.trans hin.2.2.1
    rw [hst_eq]; simpa [CallWithinCap, hm] using hcap
  exact
    { init := hpost.init
      send := fun st m coins hwf hlen heq => by
        have ha := hin.1.symm.trans heq.1
        cases hm : c.cmd <;> rw [hm] at ha <;> simp [Cmd.argv, pqSendInputs, pqInputs] at ha
        have hle_pt : m.length ≤ maxPlaintextBytes := by
          have hst_eq : m = c.stdin := heq.2.2.1.symm.trans hin.2.2.1
          rw [hst_eq]; simpa [CallWithinCap, hm] using hcap
        have hle_sc := Nat.le_trans hle_pt maxPlaintextBytes_le_stdinCapBytes
        simpa only [Nat.not_lt.mpr hle_sc, Nat.not_lt.mpr hle_pt, ↓reduceIte] using
          hpost.send st m coins hwf hlen heq
      recvWhisper := fun st body rc hwf hlen heq => by
        simpa only [Nat.not_lt.mpr (hrecv_le heq), ↓reduceIte] using
          hpost.recvWhisper st body rc hwf hlen heq
      recvPrekey := fun X st m rc hwf hlen hmatch heq => by
        simpa only [Nat.not_lt.mpr (hrecv_le heq), ↓reduceIte] using
          hpost.recvPrekey X st m rc hwf hlen hmatch heq
      recvPrekeyNoMatch := fun X st x g m rc hwf hsess hlen hnm heq => by
        simpa only [Nat.not_lt.mpr (hrecv_le heq), ↓reduceIte] using
          hpost.recvPrekeyNoMatch X st x g m rc hwf hsess hlen hnm heq
      recvOther := fun st c_in rc hwf hlen hw hp heq => by
        simpa only [Nat.not_lt.mpr (hrecv_le heq), ↓reduceIte] using
          hpost.recvOther st c_in rc hwf hlen hw hp heq
      recvPrekeyNoMatchSession := fun X st x g m rc hwf hsess hlen hnm heq =>
        hpost.recvPrekeyNoMatchSession X st x g m rc hwf hsess hlen (hrecv_le heq) hnm heq
      recvPrekeyReject := fun st body rc hwf hlen hnone heq =>
        hpost.recvPrekeyReject st body rc hwf hlen (hrecv_le heq) hnone heq
      recvPrekeyUntyped := fun st body q rc hwf hlen hq hnone hnm heq =>
        hpost.recvPrekeyUntyped st body q rc hwf hlen (hrecv_le heq) hq hnone hnm heq
      recvPrekeyMatching := fun st x g body q rc hwf hsess hlen hq hfm heq =>
        hpost.recvPrekeyMatching st x g body q rc hwf hsess hlen (hrecv_le heq) hq hfm heq
      recvPrekeyParsed := fun X st body m rc hwf hlen hm hinner hmatch heq =>
        hpost.recvPrekeyParsed X st body m rc hwf hlen (hrecv_le heq) hm hinner hmatch heq
      recvPrekeyParsedNoMatch := fun X st x g body m rc hwf hsess hlen hm hinner hnm heq =>
        hpost.recvPrekeyParsedNoMatch X st x g body m rc hwf hsess hlen (hrecv_le heq) hm hinner hnm heq
      initFiles := fun X st files b tVec hwf hsess hflat hparse heq => by
        have ha := hin.1.symm.trans heq.1
        cases hm : c.cmd <;> rw [hm] at ha <;> simp [Cmd.argv, pqInitInputsF, pqInputs] at ha
        have hguard := hnext.2.2.2.2; rw [hm] at hguard
        have hflat_c : BundleFilesFlat c.bundle := hguard.2.2.2.2.2.1
        have hcap_c : BundleReadWithinCapB2 (filesOf c.bundle) bundleDir := by
          simpa [CallWithinCap, hm] using hcap
        refine hpost.initFiles X st files b tVec hwf hsess hflat (fun name hm' => ?_) hparse heq
        obtain ⟨hns, hscr, hne_coins⟩ := bundleReadName_props hm'
        have hi_eq := hin.2.2.2.1 (bundleDir ++ "/" ++ name) hns
        rw [hdir₀, filesOf_encodeDir_bundle_none P st₀ hscr, Option.or_none,
          CliCall.extra, filesOf_extra_bundle_eq hflat_c c.coins hne_coins] at hi_eq
        have hf_eq := (heq.2.2.2 (bundleDir ++ "/" ++ name)).symm.trans hi_eq
        rw [filesOf_pqInitInputsF_bundle_eq P st hflat tVec hm'] at hf_eq
        rw [hf_eq]; exact hcap_c name hm'
      initReject := hpost.initReject }

/-! ## Above-cap step rejection -/

private theorem after_eq_self_of_ne_zero {r : ProtocolSetup} {t : CliTurn} {c : CliCall}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hne : code ≠ 0) (hscr : scrub files = t.dirs c.party) :
    t.after r c code out files = t := by
  rcases t with ⟨dirs, sent, bobOff⟩
  cases code with
  | zero => exact absurd rfl hne
  | succ _ =>
    cases c.cmd <;>
      (dsimp only [CliTurn.after]; congr 1
       · funext q; split_ifs with hq <;> [exact hq ▸ hscr; rfl]
       · exact List.append_nil sent
       · simp)

theorem aboveCap_exited_reject_core {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {t : CliTurn} {c : CliCall} {i : Inputs} {st₀ : PqParty}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hdir : t.dirs c.party = filesOf (encodeDir P st₀))
    (hpeer : peerOf r c.party = partyAddress st₀.party.other)
    (hwf₀ : PqxdhPartyInSpecDomain P st₀)
    (hsess_init : c.party = r.alice → t.records r r.alice = none → st₀.session = none)
    (hnext : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hnot_cap : ¬ CallWithinCap c)
    (hpost : PqModelPostB2 interp P i (.exited code out files)) :
    code ≠ 0 ∧ out = [] ∧ t.after r c code out files = t ∧
      RunRejected (runEventOf c (some (code, out))) := by
  obtain ⟨hcoins, hsb, _, _, hguard⟩ := hnext
  have hin_enc : InputsFor c (filesOf (encodeDir P st₀)) i := hdir ▸ hin
  have hscr_nil : ∀ cmd coins stdin,
      scrub (filesOf (pqInputs P st₀ cmd [] coins stdin).files) = t.dirs c.party := fun _ _ _ => by
    rw [hdir]
    exact scrub_filesOf_pqInputs_reject P st₀ _ [] _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hex_rej : (code = 1 ∨ code = 2) ∧ out = [] ∧ scrub files = t.dirs c.party := by
    cases hm : c.cmd with
    | keygen _ _ => rw [hm] at hguard; exact hguard.elim
    | init peer dir =>
      rw [hm] at hcoins hguard
      obtain ⟨hal, rfl, rfl, hstdin, hrec_none, hflat, _⟩ := hguard
      have hcap' : ¬ BundleReadWithinCapB2 (filesOf c.bundle) bundleDir := by
        simpa [CallWithinCap, hm] using hnot_cap
      have hsess : st₀.session = none := hsess_init hal hrec_none
      have hc192 : c.coins.length = initiateTapeLen := by simpa [coinsLen, initiateTapeLen] using hcoins
      let tVec := bytesToVec initiateTapeLen c.coins
      have heq : InputsEquiv i (pqInitInputsF P st₀ c.bundle tVec) := by
        unfold pqInitInputsF
        rw [← show c.cmd = .init (partyAddress st₀.party.other) bundleDir by rw [hm, ← hal, hpeer],
          bytesToVec_toList_of_len hc192, ← hstdin]
        exact inputsEquiv_pqInputs hin_enc (regularFileList_of_bundleFilesFlat hflat) rfl
      have ho := hpost.initOverFileCap st₀ c.bundle tVec hwf₀ hsess hflat hcap' heq
      injection ho with hc hout hfs
      refine ⟨Or.inl hc, hout, hfs ▸ hdir ▸ ?_⟩
      exact scrub_filesOf_pqInputs_reject P st₀ _ c.bundle tVec.toList []
        (regularFileList_of_bundleFilesFlat hflat) (isScrubbedPath_of_bundleFilesFlat hflat)
    | send peer =>
      rw [hm] at hcoins hguard
      obtain ⟨_, rfl, hbun, _, _⟩ := hguard
      have hsb' : c.stdin.length < 2 ^ 32 := by simpa [StdinBounded, hm] using hsb
      have hgt_pt : c.stdin.length > maxPlaintextBytes :=
        Nat.lt_of_not_ge (by simpa [CallWithinCap, hm] using hnot_cap)
      have hc64 : c.coins.length = 64 := by simpa [coinsLen] using hcoins
      let coinsVec := bytesToVec 64 c.coins
      have heq := inputsEquiv_pqSendInputs hin_enc (by rw [hm, hpeer]) hbun
        (bytesToVec_toList_of_len hc64).symm
      have ho := hpost.send st₀ c.stdin coinsVec hwf₀ hsb' heq
      by_cases hgt_sc : c.stdin.length > stdinCapBytes
      · simp only [hgt_sc, ↓reduceIte] at ho; injection ho with hc hout hfs
        exact ⟨Or.inr hc, hout, hfs ▸ hscr_nil _ _ _⟩
      · simp only [hgt_sc, hgt_pt, ↓reduceIte] at ho; injection ho with hc hout hfs
        exact ⟨Or.inl hc, hout, hfs ▸ hscr_nil _ _ _⟩
    | recv peer =>
      rw [hm] at hcoins hguard
      obtain ⟨_, rfl, hbun, _⟩ := hguard
      have hgt_sc : c.stdin.length > stdinCapBytes :=
        Nat.lt_of_not_ge (by simpa [CallWithinCap, hm] using hnot_cap)
      have hc32 : c.coins.length = 32 := by simpa [coinsLen] using hcoins
      let rc := CryptoGames.HKDF.bytesToKey32 c.coins
      have heq := inputsEquiv_pqRecvInputs hin_enc (by rw [hm, hpeer]) hbun
        (keyToBytes32_bytesToKey32 hc32).symm
      have ho_ex : Outcome.exited code out files =
          .exited 2 [] (filesOf (pqRecvInputs P st₀ c.stdin rc).files) := by
        cases hst_in : c.stdin with
        | nil => rw [hst_in] at hgt_sc; exact absurd hgt_sc (by decide)
        | cons b0 body =>
          rw [hst_in] at heq hgt_sc
          by_cases hbw : b0 = wireWhisper
          · subst hbw
            have hbody_lt : body.length < 2 ^ 32 := by
              unfold StdinBounded at hsb; rw [hm] at hsb
              exact hsb.1 body (hst_in.trans (by rfl))
            simpa only [hgt_sc, ↓reduceIte] using hpost.recvWhisper st₀ body rc hwf₀ hbody_lt heq
          · have hnot_w : (b0 :: body).head? ≠ some wireWhisperTag := fun h => hbw (Option.some.inj h)
            have hlen_lt : (b0 :: body).length < 2 ^ 32 := by
              unfold StdinBounded at hsb; rw [hm, hst_in] at hsb; exact hsb.2.1 hnot_w
            by_cases hbp : b0 = wirePrekey
            · subst hbp; exact hpost.recvOverStdinCap st₀ body rc hwf₀ hlen_lt hgt_sc heq
            · simpa only [hgt_sc, ↓reduceIte] using hpost.recvOther st₀ (b0 :: body) rc hwf₀
                hlen_lt (fun h => hbw (Option.some.inj h)) (fun h => hbp (Option.some.inj h)) heq
      injection ho_ex with hc hout hfs
      exact ⟨Or.inr hc, hout, hfs ▸ hscr_nil _ _ _⟩
  obtain ⟨hc12, hout, hscr⟩ := hex_rej
  have hne : code ≠ 0 := by rcases hc12 with rfl | rfl <;> decide
  refine ⟨hne, hout, after_eq_self_of_ne_zero hne hscr, fun out' hex => ?_⟩
  simp only [runEventOf, Option.some.injEq, Prod.mk.injEq] at hex; exact hne hex.1

private theorem coins_le_maxLfs {interp : ExternInterpretation} {r : ProtocolSetup} {t : CliTurn}
    {c : CliCall} (hval : ValidCall interp r t c) :
    c.coins.length ≤ Arm64.MAX_LFS_FILESIZE := by
  obtain ⟨h, _, _, _, hguard⟩ := hval
  have hmax : 192 ≤ Arm64.MAX_LFS_FILESIZE := by decide
  rw [h]
  cases hm : c.cmd with
  | keygen _ _ => rw [hm] at hguard; exact hguard.elim
  | init _ _ | send _ | recv _ => simp only [coinsLen]; omega

private theorem inputsFor_pqInputs_nil {P : PEParams} {st : PqParty} {c₀ : CliCall}
    {d : DirectorySnapshot} (hdir : d = filesOf (encodeDir P st))
    (hbun : c₀.bundle = []) (hwf : PqxdhPartyInSpecDomain P st)
    (hcoins : c₀.coins.length ≤ Arm64.MAX_LFS_FILESIZE) :
    InputsFor c₀ d (pqInputs P st c₀.cmd [] c₀.coins c₀.stdin) := by
  have hreg_ed := regularFileList_encodeDir P st
  have hreg_c := regularFile_coins c₀.coins
  have hreg_all := (hreg_ed.append (l₂ := []) (fun _ h => by cases h)).append hreg_c
  have hmax : 2 ^ 31 ≤ Arm64.MAX_LFS_FILESIZE := by decide
  have hload := (loadable_pqRecvInputs P st [] 0#256).2
  have hvis : ∀ f ∈ encodeDir P st ++ [] ++ [(coinsFile, c₀.coins)],
      (Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false) ∧
        f.2.length ≤ Arm64.MAX_LFS_FILESIZE := fun f hf => by
    rcases List.mem_append.mp hf with hf' | hf'
    · rw [List.append_nil] at hf'
      exact ⟨hload f (by simp [pqRecvInputs, pqInputs, hf']),
        Nat.le_trans (Nat.le_of_lt (hwf.2.1 f hf').1) hmax⟩
    · rw [List.mem_singleton] at hf'; subst hf'
      exact ⟨hload (coinsFile, CryptoGames.HMAC.keyToBytes32 0#256)
        (by simp [pqRecvInputs, pqInputs]), hcoins⟩
  refine ⟨rfl, rfl, rfl, fun p _ => ?_,
    fun f hf => ⟨(hreg_all f hf).1, (hreg_all f hf).2.1, (hvis f hf).1.1, (hvis f hf).1.2,
      (hvis f hf).2⟩⟩
  dsimp only [pqInputs, CliCall.extra]
  rw [hdir, List.append_nil, hbun, List.nil_append, filesOf_append_of_regular hreg_ed hreg_c p]

private theorem pqModelPost_no_prekey {interp : ExternInterpretation} {P : PEParams}
    {i : Inputs} {o : Outcome}
    (hnsend : ∀ st m coins, ¬ InputsEquiv i (pqSendInputs P st m coins))
    (hnpk : ∀ st body rc, ¬ InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc))
    (hinit : ∀ X st b t, PqxdhPartyInSpecDomain P st → st.session = none →
      InputsEquiv i (pqInitInputs P st b t) →
      o = pqxdhExpectedOutcome P (pqInitInputs P st b t) (pqInitModel X P st b t))
    (hrecvW : ∀ st body rc, PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
      InputsEquiv i (pqRecvInputs P st (wireWhisper :: body) rc) →
      o = pqxdhExpectedOutcome P (pqRecvInputs P st (wireWhisper :: body) rc)
        (pqRecvWhisperModel P st body rc))
    (hrecvO : ∀ st c_in rc, PqxdhPartyInSpecDomain P st → c_in.length < 2 ^ 32 →
      c_in.head? ≠ some wireWhisper → c_in.head? ≠ some wirePrekey →
      InputsEquiv i (pqRecvInputs P st c_in rc) →
      o = .exited 1 [] (filesOf (pqRecvInputs P st c_in rc).files))
    (hinitF : ∀ X st files b t, PqxdhPartyInSpecDomain P st → st.session = none →
      BundleFilesFlat files → parseBundleFiles (filesOf files) = some (publicBundleOf b) →
      InputsEquiv i (pqInitInputsF P st files t) →
      ScrubAgree o (pqxdhExpectedOutcome P (pqInitInputsF P st files t) (pqInitModel X P st b t)))
    (hinitR : ∀ st files t, PqxdhPartyInSpecDomain P st → st.session = none →
      BundleFilesFlat files → parseBundleFiles (filesOf files) = none →
      InputsEquiv i (pqInitInputsF P st files t) →
      o = .exited 1 [] (filesOf (pqInitInputsF P st files t).files)) :
    PqModelPost interp P i o :=
  { init := hinit, send := fun _ _ _ _ _ h => (hnsend _ _ _ h).elim, recvWhisper := hrecvW,
    recvPrekey := fun _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    recvPrekeyNoMatch := fun _ _ _ _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim, recvOther := hrecvO,
    recvPrekeyNoMatchSession := fun _ _ _ _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    recvPrekeyReject := fun _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    recvPrekeyUntyped := fun _ _ _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    recvPrekeyMatching := fun _ _ _ _ _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    recvPrekeyParsed := fun _ _ _ _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    recvPrekeyParsedNoMatch := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (hnpk _ _ _ h).elim,
    initFiles := hinitF, initReject := hinitR }

private theorem dummy_inCap_rejected_step {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {t t_clean : CliTurn} {accepted : List HwBytes} {c : CliCall}
    (hr : ProtocolSetupWF r)
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hnext : ValidCall interp r t c) :
    ∃ c₀ i₀ files₀,
      ValidCall interp r t c₀ ∧ InputsFor c₀ (t.dirs c₀.party) i₀ ∧
      PqModelRel interp P i₀ (some (.exited 1 [] files₀)) ∧
      t.after r c₀ 1 [] files₀ = t ∧ RunRejected (runEventOf c₀ (some (1, []))) ∧
      (∀ peer, (runEventOf c₀ (some (1, []))).cmd ≠ .send peer) := by
  obtain ⟨hp, st₀, hst₀, hwf₀⟩ := caller_st_of_validCall hr hsim hnext
  obtain ⟨_, _, hfb, hbca, hguard⟩ := hnext
  have hpeer : peerOf r c.party = partyAddress st₀.party.other := by
    rw [peerOf_eq_addrE_other, ← hst₀.party_eq]
  have hargv_ne : ∀ {α : Prop} {s₁ s₂ : String} {l₁ l₂ : List String},
      s₁ :: l₁ = s₂ :: l₂ → s₁ ≠ s₂ → α := fun h hne => absurd (List.cons.inj h).1 hne
  have hfinish : ∀ (c₀ : CliCall) (i₀ : Inputs),
      c₀.party = c.party → (∀ peer, c₀.cmd ≠ .send peer) →
      i₀ = pqInputs P st₀ c₀.cmd [] c₀.coins c₀.stdin → c₀.bundle = [] →
      ValidCall interp r t c₀ → PqModelPost interp P i₀ (.exited 1 [] (filesOf i₀.files)) →
      ∃ c₀ i₀ files₀,
        ValidCall interp r t c₀ ∧ InputsFor c₀ (t.dirs c₀.party) i₀ ∧
        PqModelRel interp P i₀ (some (.exited 1 [] files₀)) ∧
        t.after r c₀ 1 [] files₀ = t ∧ RunRejected (runEventOf c₀ (some (1, []))) ∧
        (∀ peer, (runEventOf c₀ (some (1, []))).cmd ≠ .send peer) :=
    fun c₀ i₀ hp₀ hns hi₀ hbun₀ hval₀ hpost₀ => by
    have hdir₀ : t.dirs c₀.party = filesOf (encodeDir P st₀) := hp₀ ▸ hst₀.dir_eq
    have hin₀ := hi₀ ▸ inputsFor_pqInputs_nil hdir₀ hbun₀ hwf₀ (coins_le_maxLfs hval₀)
    have hscr₀ : scrub (filesOf i₀.files) = t.dirs c₀.party := by
      rw [hi₀, hdir₀]
      exact scrub_filesOf_pqInputs_reject P st₀ _ [] _ _ (fun _ h => nomatch h) (fun _ h => nomatch h)
    exact ⟨c₀, i₀, filesOf i₀.files, hval₀, hin₀, PqModelRel.of_post hpost₀,
      after_eq_self_of_ne_zero Nat.one_ne_zero hscr₀, fun _ h => by simp [runEventOf] at h, hns⟩
  cases hm : c.cmd with
  | keygen _ _ => rw [hm] at hguard; exact hguard.elim
  | init _ _ =>
    rw [hm] at hguard
    have hal : c.party = r.alice := hguard.1
    let tVec₀ := List.Vector.replicate initiateTapeLen 0#8
    let c₀ : CliCall :=
      { party := r.alice, cmd := .init (peerOf r r.alice) bundleDir, bundle := [],
        stdin := [], coins := tVec₀.toList }
    let i₀ := pqInitInputsF P st₀ [] tVec₀
    have hc_eq : c₀.cmd = .init (partyAddress st₀.party.other) bundleDir := by
      dsimp only [c₀]; rw [← hal, hpeer]
    have hnil_none : filesOf [] (bundleDir ++ "/" ++ "identity-key") = none :=
      filesOf_eq_none_of_forall_ne (fun _ h => by cases h) (fun _ h => by cases h)
    have hec : ecKeyParses [] = false := by decide
    have hparse_empty : parseBundleFiles (filesOf []) = none := by
      unfold parseBundleFiles; simp [hnil_none, parseEcKey, hec]
    have hvalid₀ : ValidCall interp r t c₀ :=
      ⟨tVec₀.2, trivial, show FilesBounded (t.dirs r.alice) from hal ▸ hfb, fun _ => hr.1,
       rfl, rfl, rfl, rfl, hguard.2.2.2.2.1, (fun _ h => by cases h),
       (fun _ hb => by rw [hparse_empty] at hb; cases hb)⟩
    have hid_none : filesOf i₀.files (bundleDir ++ "/" ++ "identity-key") = none :=
      (filesOf_pqInitInputsF_bundle_eq P st₀ (fun _ h => by cases h) tVec₀ (by decide)).trans hnil_none
    refine hfinish c₀ i₀ hal.symm (fun _ h => nomatch h)
      (by unfold i₀ pqInitInputsF; rw [← hc_eq]) rfl hvalid₀ ?_
    refine pqModelPost_no_prekey
      (fun _ _ _ h => hargv_ne h.1 (by decide)) (fun _ _ _ h => hargv_ne h.1 (by decide))
      (fun _ st' b t' _ _ heq => by
        have hmem : (bundleDir ++ "/identity-key", djbKey b.idPub) ∈ (pqInitInputs P st' b t').files := by
          unfold pqInitInputs pqInputs PublicBundle.files
          simp only [List.mem_append, List.mem_cons]; left; right; left; left; rfl
        have hreg' : RegularFileList (pqInitInputs P st' b t').files :=
          ((regularFileList_encodeDir P st').append
            (regularFileList_of_bundleFilesFlat (bundleFilesFlat_publicBundleOf b))).append
            (regularFile_coins t'.toList)
        exact (filesOf_ne_none_of_mem hreg' hmem rfl ((heq.2.2.2 _).symm.trans hid_none)).elim)
      (fun _ _ _ _ _ h => hargv_ne h.1 (by decide)) (fun _ _ _ _ _ _ _ h => hargv_ne h.1 (by decide))
      (fun _ st' files' _ t' _ _ hflat' hparse heq => by
        have hf_none : filesOf files' (bundleDir ++ "/" ++ "identity-key") = none := by
          rw [← filesOf_pqInitInputsF_bundle_eq P st' hflat' t' (by decide),
            ← heq.2.2.2 (bundleDir ++ "/" ++ "identity-key"), hid_none]
        unfold parseBundleFiles at hparse; simp [hf_none, parseEcKey, hec] at hparse)
      (fun _ _ _ _ _ _ _ heq => congrArg _ (funext heq.2.2.2))
  | send _ | recv _ =>
    let mkRecv (s₀ : HwBytes) : CliCall :=
      { party := c.party, cmd := .recv (peerOf r c.party), bundle := [],
        stdin := s₀, coins := CryptoGames.HMAC.keyToBytes32 0#256 }
    have hmk_recv : ∀ (s₀ : HwBytes),
        s₀.head? ≠ some wirePrekey → StdinBounded (mkRecv s₀) →
        ((t.records r c.party ≠ none ∧ ∃ body, s₀ = wireWhisperTag :: body ∧ PqFromHonest t.sent body) ∨
          (c.party = r.bob ∧ (s₀.head? ≠ some wireWhisperTag ∨ t.records r r.bob = none) ∧
            (∀ q, parsePreKeyWire s₀ = some q → PqFromHonest t.sent q.message))) →
        (∀ st' body' rc', PqxdhPartyInSpecDomain P st' → body'.length < 2 ^ 32 →
          InputsEquiv (pqRecvInputs P st₀ s₀ 0#256) (pqRecvInputs P st' (wireWhisper :: body') rc') →
          Outcome.exited 1 [] (filesOf (pqRecvInputs P st₀ s₀ 0#256).files) =
            pqxdhExpectedOutcome P (pqRecvInputs P st' (wireWhisper :: body') rc')
              (pqRecvWhisperModel P st' body' rc')) →
        (∀ st' c_in rc', PqxdhPartyInSpecDomain P st' → c_in.length < 2 ^ 32 →
          c_in.head? ≠ some wireWhisper → c_in.head? ≠ some wirePrekey →
          InputsEquiv (pqRecvInputs P st₀ s₀ 0#256) (pqRecvInputs P st' c_in rc') →
          Outcome.exited 1 [] (filesOf (pqRecvInputs P st₀ s₀ 0#256).files) =
            .exited 1 [] (filesOf (pqRecvInputs P st' c_in rc').files)) → _ :=
      fun s₀ hnpk hsb₀ hgr₀ hrecvW hrecvO => by
      have hvalid₀ : ValidCall interp r t (mkRecv s₀) :=
        ⟨by simp [mkRecv, CryptoGames.HMAC.keyToBytes32, coinsLen], hsb₀, hfb, hbca, hp, rfl, rfl, hgr₀⟩
      refine hfinish (mkRecv s₀) (pqRecvInputs P st₀ s₀ 0#256) rfl (fun _ h => nomatch h)
        (by unfold pqRecvInputs; dsimp only [mkRecv]; rw [hpeer]) rfl hvalid₀ ?_
      exact pqModelPost_no_prekey
        (fun _ _ _ h => hargv_ne h.1 (by decide))
        (fun _ _ _ h => hnpk (by rw [show s₀ = _ from h.2.2.1]; rfl))
        (fun _ _ _ _ _ _ h => hargv_ne h.1 (by decide)) hrecvW hrecvO
        (fun _ _ _ _ _ _ _ _ _ h => hargv_ne h.1 (by decide))
        (fun _ _ _ _ _ _ _ h => hargv_ne h.1 (by decide))
    rcases hp with hal | hbob
    · have hrec_ne : t.records r c.party ≠ none := by
        cases hm' : c.cmd with
        | keygen _ _ | init _ _ => rw [hm'] at hm; cases hm
        | send _ => rw [hm'] at hguard; exact hguard.2.2.2.2
        | recv _ =>
          rw [hm'] at hguard
          exact hguard.2.2.2.elim (·.1) fun ⟨hb, _⟩ => absurd (hal.symm.trans hb) hr.1
      refine hmk_recv [wireWhisperTag] (by decide)
        ⟨fun _ hb => by injection hb with _ hnil; subst hnil; decide, fun h => absurd rfl h,
         fun _ hq => by simp [mkRecv, parsePreKeyWire, wireWhisperTag, DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hq,
         fun _ _ _ _ _ _ _ _ _ _ _ hw => by
           unfold preKeyWire at hw
           simp [mkRecv, wireWhisperTag, DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hw⟩
        (Or.inl ⟨hrec_ne, [], rfl, fun _ h => nomatch h⟩)
        (fun st' body' rc' _ _ heq => by
          injection (heq.2.2.1 : [wireWhisper] = wireWhisper :: body') with _ hb_nil; subst hb_nil
          rw [show pqRecvWhisperModel P st' [] rc' = some none by
            unfold pqRecvWhisperModel; cases st'.session <;> rfl]
          exact congrArg (Outcome.exited 1 []) (funext heq.2.2.2))
        (fun _ _ _ _ _ hcw _ heq => by cases heq.2.2.1; exact absurd rfl hcw)
    · refine hmk_recv [] (by decide)
        ⟨(fun _ hb => nomatch hb), (fun _ => by change [].length < 2 ^ 32; decide),
         (fun _ hq => by simp [mkRecv, parsePreKeyWire] at hq),
         (fun _ _ _ _ _ _ _ _ _ _ _ hw => by unfold preKeyWire at hw; simp [mkRecv] at hw)⟩
        (Or.inr ⟨hbob, Or.inl (by decide), fun _ hq => by simp [parsePreKeyWire] at hq⟩)
        (fun _ _ _ _ _ heq => nomatch heq.2.2.1)
        (fun _ _ _ _ _ _ _ heq => congrArg _ (funext heq.2.2.2))

/-- Advances `PqTurnSim1A (interpOfParams interp P) P r` across one within-cap step. -/
private theorem pqTurnSim1A_step_inCap {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {t t_clean : CliTurn} {accepted : List HwBytes} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P) (hr : ProtocolSetupWF r)
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hval : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hRel1 : PqModelRel interp P i (some (.exited code out files))) :
    ∃ t_clean' accepted',
      PqTurnSim1A (interpOfParams interp P) P r (t.after r c code out files) t_clean' accepted' :=
  let ⟨t_clean', accepted', hsim', _⟩ :=
    Symbolic.Proofs.Swarm.UA.Assembly.uaSlot_dispatch
      Symbolic.Proofs.Swarm.UA.SlotInit.slot_init_ua
      Symbolic.Proofs.Swarm.UA.SlotSend.slot_send_ua
      (Symbolic.Proofs.Swarm.UA.SlotRecvW.slot_recvw_ua_of
        Symbolic.Proofs.Swarm.UA.XlateInv.xlate_inv Symbolic.Proofs.Swarm.UA.Top.xlate_exc_w)
      Symbolic.Proofs.Swarm.UA.SlotRpkNO.slot_rpk_no_ua
      (Symbolic.Proofs.Swarm.UA.SlotRpkProm.slot_rpk_prom_ua_of_exc_w
        Symbolic.Proofs.Swarm.UA.Top.xlate_exc_w)
      interp P r hext hagree hr (evs_pre := []) hsim hval hin hRel1
  ⟨t_clean', accepted', hsim'⟩

private theorem aboveCap_reject_of_sim {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {t t_clean : CliTurn} {accepted : List HwBytes} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot} (hr : ProtocolSetupWF r)
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hval : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hcap : ¬ CallWithinCap c) (hpost : PqModelPostB2 interp P i (.exited code out files)) :
    t.after r c code out files = t ∧ RunRejected (runEventOf c (some (code, out))) :=
  let ⟨_, st₀, hst₀, hwf₀⟩ := caller_st_of_validCall hr hsim hval
  let ⟨_, _, hafter, hrej⟩ := aboveCap_exited_reject_core hst₀.dir_eq
    (by rw [peerOf_eq_addrE_other, ← hst₀.party_eq]) hwf₀
    (fun hal hrec_none => by
      have hrec := records_of_pqPartyInv hst₀; rw [hal, hrec_none] at hrec
      cases hs : st₀.session <;> simp [hs] at hrec; rfl)
    hval hin hcap hpost
  ⟨hafter, hrej⟩

/-- Advances `PqTurnSim1A (interpOfParams interp P) P r` across one `PqModelPostB2` step. -/
theorem pqTurnSim1A_step_b2 {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {t t_clean : CliTurn} {accepted : List HwBytes} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P) (hr : ProtocolSetupWF r)
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hval : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hpost : PqModelPostB2 interp P i (.exited code out files)) :
    ∃ t_clean' accepted',
      PqTurnSim1A (interpOfParams interp P) P r (t.after r c code out files) t_clean' accepted' := by
  by_cases hcap : CallWithinCap c
  · obtain ⟨_, _, hst₀, _⟩ := caller_st_of_validCall hr hsim hval
    exact pqTurnSim1A_step_inCap hext hagree hr hsim hval hin
      (PqModelRel.of_post (pqModelPost_of_b2_withinCap hval hin hst₀.dir_eq hcap hpost))
  · exact ⟨t_clean, accepted, (aboveCap_reject_of_sim hr hsim hval hin hcap hpost).1.symm ▸ hsim⟩

section RelEvTransfer

variable {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
  {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}

private def RelEv (e e' : CliEvent) : Prop :=
  e = e' ∨ ∃ ev ev', e = .run ev ∧ e' = .run ev' ∧
    RunRejected ev ∧ RunRejected ev' ∧ (∀ peer, ev'.cmd ≠ .send peer)

private def RelEvCore (e e' : CliEvent) : Prop :=
  e = e' ∨ ∃ ev ev', e = .run ev ∧ e' = .run ev' ∧ RunRejected ev ∧ RunRejected ev'

private theorem relEvCore_of_relEv {e e' : CliEvent} (h : RelEv e e') : RelEvCore e e' :=
  h.elim Or.inl fun ⟨ev, ev', h1, h2, hr1, hr2, _⟩ => Or.inr ⟨ev, ev', h1, h2, hr1, hr2⟩

private theorem relEvCore_symm {e e' : CliEvent} (h : RelEvCore e e') : RelEvCore e' e :=
  h.elim (fun h => Or.inl h.symm) fun ⟨ev, ev', h1, h2, hr1, hr2⟩ =>
    Or.inr ⟨ev', ev, h2, h1, hr2, hr1⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with | nil => exact h₂ | cons h _ ih => exact .cons h ih

private theorem forall₂_split_r {α β : Type} {R : α → β → Prop} {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction ys₁ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons _ _ ih =>
    cases h with | cons hxy hr => obtain ⟨a, b, rfl, h₁, h₂⟩ := ih hr; exact ⟨_ :: a, b, rfl, .cons hxy h₁, h₂⟩

private theorem traces_b2_to_inCap (hext : ExternContractsHoldCli interp)
    (hagree : ModelAgree interp P) (hr : ProtocolSetupWF r) {t : CliTurn} {evs : List CliEvent}
    (htr : CliTraces (PqModelRelB2 interp P) interp r t evs) :
    ∀ {t_clean : CliTurn} {accepted : List HwBytes},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      ∃ evs', CliTraces (PqModelRel interp P) interp r t evs' ∧ List.Forall₂ RelEv evs evs' := by
  have hrefl : ∀ l : List CliEvent, List.Forall₂ RelEv l l :=
    fun _ => List.forall₂_same.mpr fun _ _ => Or.inl rfl
  induction htr with
  | done t => exact fun _ => ⟨[], .done t, .nil⟩
  | clear p _ ih =>
    intro _ _ hsim
    obtain ⟨evs', htr', hrel⟩ := ih (pqTurnSim1A_clearSession p hr hsim)
    exact ⟨evs', .clear p htr', hrel⟩
  | breakInvert hbi _ ih =>
    intro _ _ hsim
    obtain ⟨evs', htr', hrel⟩ := ih hsim
    exact ⟨.env _ :: evs', .breakInvert hbi htr', .cons (Or.inl rfl) hrel⟩
  | @step t leaks c i code out files evs_rest hleak hnext hin hRel _ ih =>
    intro t_clean accepted hsim
    have hpost : PqModelPostB2 interp P i (.exited code out files) := by
      rcases hRel with (h | h) | ⟨_, ho, hp⟩
      · cases h
      · cases h
      · injection ho with ho'; exact ho' ▸ hp
    obtain ⟨_, st₀, hst₀, hwf₀⟩ := caller_st_of_validCall hr hsim hnext
    by_cases hcap : CallWithinCap c
    · have hRel1 := PqModelRel.of_post (pqModelPost_of_b2_withinCap hnext hin hst₀.dir_eq hcap hpost)
      obtain ⟨_, _, hsim'⟩ := pqTurnSim1A_step_inCap hext hagree hr hsim hnext hin hRel1
      obtain ⟨evs', htr', hrel⟩ := ih hsim'
      exact ⟨leaks ++ .run (runEventOf c (some (code, out))) :: evs',
        .step hleak hnext hin hRel1 htr', forall₂_append (hrefl leaks) (.cons (Or.inl rfl) hrel)⟩
    · obtain ⟨hafter, hrej⟩ := aboveCap_reject_of_sim hr hsim hnext hin hcap hpost
      obtain ⟨evs', htr', hrel⟩ := ih (hafter.symm ▸ hsim)
      obtain ⟨c₀, i₀, files₀, hvalid₀, hin₀, hRel₀, hafter₀, hrej₀, hnsend₀⟩ :=
        dummy_inCap_rejected_step hr hsim hnext
      exact ⟨leaks ++ .run (runEventOf c₀ (some (1, []))) :: evs',
        .step hleak hvalid₀ hin₀ hRel₀ (hafter₀.symm ▸ hafter ▸ htr'),
        forall₂_append (hrefl leaks) (.cons (Or.inr ⟨_, _, rfl, rfl, hrej, hrej₀, hnsend₀⟩) hrel)⟩
  | @stop t leaks c i o hleak hnext hin _ habort =>
    exact fun _ => ⟨leaks ++ [.run (runEventOf c none)],
      .stop hleak hnext hin (Or.inl habort) habort,
      forall₂_append (hrefl leaks) (.cons (Or.inl rfl) .nil)⟩

/-! ## Guard, explanation, and collision transfer -/

private theorem mem_of_forall₂_relEv {evs evs' : List CliEvent} {e : CliEvent}
    (hrel : List.Forall₂ RelEv evs evs') (hm : e ∈ evs)
    (hnot_rej : ∀ ev, e = .run ev → ¬ RunRejected ev) : e ∈ evs' := by
  induction hrel with
  | nil => cases hm
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact hxy.elim (fun h => h ▸ List.mem_cons_self ..) fun ⟨_, _, h1, _, hrej, _⟩ =>
        absurd hrej (hnot_rej _ h1)
    · exact List.mem_cons_of_mem _ (ih htl)

private theorem invertsGuarded_of_forall₂_relEv {evs evs' : List CliEvent}
    (hrel : List.Forall₂ RelEv evs evs') (hg : InvertsGuarded interp r evs) :
    InvertsGuarded interp r evs' := by
  intro pre' post' e heq'
  obtain ⟨pre, rest, rfl, hpre, hrest⟩ := forall₂_split_r (heq' ▸ hrel)
  cases hrest with
  | @cons x _ post _ hxe _ =>
    have hx : x = .env e := hxe.elim id fun ⟨_, _, _, h2, _⟩ => by cases h2
    subst hx
    have hg0 := hg pre post e rfl
    cases e with
    | invertDH pk sk =>
      obtain ⟨hbrk, hdh, hpk⟩ := hg0
      exact ⟨mem_of_forall₂_relEv hpre hbrk (fun _ h => by cases h),
        hdh.imp_right fun ⟨ev, out, hm, hex, hsk⟩ =>
          ⟨ev, out, mem_of_forall₂_relEv hpre hm (fun _ h hrj => by cases h; exact hrj out hex),
            hex, hsk⟩, hpk⟩
    | invertKEM pk sk =>
      obtain ⟨hbrk, hsk, hpk⟩ := hg0
      exact ⟨mem_of_forall₂_relEv hpre hbrk (fun _ h => by cases h), hsk, hpk⟩
    | breakDH | breakKEM | leak _ _ | registerCorrupt _ _ => trivial

private theorem matchesEvents_of_forall₂_core {evs evs' : List CliEvent}
    (hrel : List.Forall₂ RelEvCore evs evs') :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAt interp r S g initIds tr ss evs vis →
      MatchesEventsAt interp r S g initIds tr ss evs' vis := by
  induction hrel with
  | nil => exact id
  | cons hxy _ ih =>
    intro initIds tr ss vis hm
    rcases hxy with rfl | ⟨ev, ev', rfl, rfl, hrej, hrej'⟩
    · cases hm with
      | run1 hinv hrm hrest => exact .run1 hinv hrm (ih hrest)
      | run0 hinv hrj hrest => exact .run0 hinv hrj (ih hrest)
      | env hinv hem hrest => exact .env hinv hem (ih hrest)
    · cases hm with
      | run1 _ hrm _ => obtain ⟨out, hex⟩ := hrm.2.2.2.2.2.1; exact absurd hex (hrej out)
      | run0 hinv _ hrest => exact .run0 hinv hrej' (ih hrest)

private theorem explains_iff_of_forall₂_relEv {vis : List VisEntry} {evs evs' : List CliEvent}
    (hrel : List.Forall₂ RelEv evs evs') :
    Explains interp r S g ss vis evs ↔ Explains interp r S g ss vis evs' :=
  have hc := hrel.imp fun _ _ => relEvCore_of_relEv
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, matchesEvents_of_forall₂_core hc h4⟩,
   fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, matchesEvents_of_forall₂_core (hc.flip.imp fun _ _ => relEvCore_symm) h4⟩⟩

private theorem readCollisionCli_of_forall₂_core {evs evs' : List CliEvent}
    (hrel : List.Forall₂ RelEvCore evs evs') (hrc : ReadCollisionCli interp r S g ss evs') :
    ReadCollisionCli interp r S g ss evs := by
  rcases hrc with ⟨evs'₁, ev, evs'₂, ss₁, ss₂, m, vis₁, out, rfl, hss, hcmd, hex, hm, hcol⟩
  obtain ⟨evs₁, rest, rfl, hrel₁, hrest⟩ := forall₂_split_r hrel
  cases hrest with
  | @cons x _ evs₂ _ hxy _ =>
    have hx : x = .run ev := hxy.elim id fun ⟨_, _, _, h2, _, hrej'⟩ => by
      cases h2; exact absurd hex (hrej' out)
    subst hx
    exact ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, rfl, hss, hcmd, hex,
      matchesEvents_of_forall₂_core (hrel₁.flip.imp fun _ _ => relEvCore_symm) hm, hcol⟩

private theorem readCollisionCli_iff_of_forall₂_relEv {evs evs' : List CliEvent}
    (hrel : List.Forall₂ RelEv evs evs') :
    ReadCollisionCli interp r S g ss evs ↔ ReadCollisionCli interp r S g ss evs' :=
  have hc := hrel.imp fun _ _ => relEvCore_of_relEv
  ⟨readCollisionCli_of_forall₂_core (hc.flip.imp fun _ _ => relEvCore_symm),
   readCollisionCli_of_forall₂_core hc⟩

private theorem signalMsgCollides_of_forall₂_relEv {evs₁ evs'₁ : List CliEvent} {ev : RunEvent}
    {b : HwBytes} (hrel₁ : List.Forall₂ RelEv evs₁ evs'₁)
    (h : SignalMsgAcceptedOnlyViaCollision interp r S g ss evs'₁ ev b) :
    SignalMsgAcceptedOnlyViaCollision interp r S g ss evs₁ ev b :=
  have hrel' := forall₂_append hrel₁ (.cons (Or.inl rfl) .nil)
  have hacc_iff : ∀ {g' ss' t}, ModelAcceptsTermAfterAttackerSends interp r S g' ss' evs₁ ev t ↔
      ModelAcceptsTermAfterAttackerSends interp r S g' ss' evs'₁ ev t := fun {_ _ _} =>
    ⟨fun ⟨a, b, c, d, e, h1, h2, h3, h4, h5, hx⟩ =>
       ⟨a, b, c, d, e, h1, h2, h3, h4, h5, (explains_iff_of_forall₂_relEv hrel').mp hx⟩,
     fun ⟨a, b, c, d, e, h1, h2, h3, h4, h5, hx⟩ =>
       ⟨a, b, c, d, e, h1, h2, h3, h4, h5, (explains_iff_of_forall₂_relEv hrel').mpr hx⟩⟩
  ⟨h.1, fun g' ss' vis' hex hnrc =>
    (h.2 g' ss' vis' ((explains_iff_of_forall₂_relEv hrel₁).mp hex)
      (fun hrc' => hnrc ((readCollisionCli_iff_of_forall₂_relEv hrel₁).mpr hrc'))).imp_right
      fun ⟨⟨t, htr, hacc⟩, h2⟩ =>
        ⟨⟨t, htr, hacc_iff.mpr hacc⟩, fun t htr hacc' => h2 t htr (hacc_iff.mp hacc')⟩⟩

private theorem collision_of_forall₂_relEv {evs evs' : List CliEvent}
    (hrel : List.Forall₂ RelEv evs evs')
    (hcol : CollisionAfterExplainedPrefix interp r S evs') :
    CollisionAfterExplainedPrefix interp r S evs := by
  obtain ⟨evs'₁, ev', evs'₂, g, ss, vis, rfl, hex', hnext'⟩ := hcol
  obtain ⟨evs₁, rest, rfl, hrel₁, hrest⟩ := forall₂_split_r hrel
  cases hrest with
  | @cons x _ evs₂ _ hxy _ =>
    have hx : x = .run ev' := by
      rcases hxy with rfl | ⟨_, _, _, h2, _, hrej', hnsend'⟩
      · rfl
      · cases h2; exfalso; dsimp only [NextEventCollides] at hnext'
        cases hcmd : ev'.cmd with
        | keygen _ _ | init _ _ => simp only [hcmd] at hnext'
        | send _ => exact hnsend' _ hcmd
        | recv _ => simp only [hcmd] at hnext'; exact hrej' _ hnext'.1.choose_spec
    subst hx
    refine ⟨evs₁, ev', evs₂, g, ss, vis, rfl, (explains_iff_of_forall₂_relEv hrel₁).mpr hex', ?_⟩
    dsimp only [NextEventCollides] at hnext' ⊢
    cases hcmd : ev'.cmd with
    | keygen _ _ | init _ _ => simp only [hcmd] at hnext'
    | send _ =>
      simp only [hcmd] at hnext' ⊢
      exact ⟨hnext'.1, fun g' hg' => hnext'.2 g'
        ⟨hg'.1, hg'.2.imp fun _ hv => (explains_iff_of_forall₂_relEv hrel₁).mp hv⟩⟩
    | recv _ =>
      simp only [hcmd] at hnext' ⊢
      refine ⟨hnext'.1, ?_⟩
      cases hinp : ev'.input with
      | nil => simp only [hinp] at hnext'; exact hnext'.2
      | cons tag body =>
        simp only [hinp] at hnext'
        rcases hnext'.2 with ⟨htag, hsm⟩ | ⟨p, hp, ⟨hk, hver, hidk, hsm⟩ | ⟨hnk, hpk⟩⟩
        · exact Or.inl ⟨htag, signalMsgCollides_of_forall₂_relEv hrel₁ hsm⟩
        · exact Or.inr ⟨p, hp, Or.inl ⟨hk, hver, hidk, signalMsgCollides_of_forall₂_relEv hrel₁ hsm⟩⟩
        · exact Or.inr ⟨p, hp, Or.inr ⟨hnk, hpk.1, fun g' ss' vis' hex hnrc =>
            hpk.2 g' ss' vis' ((explains_iff_of_forall₂_relEv hrel₁).mp hex)
              (fun hrc' => hnrc ((readCollisionCli_iff_of_forall₂_relEv hrel₁).mpr hrc'))⟩⟩

/-! ## Bounded-I/O model refinement -/

private theorem b2_trace_transfer (hext : ExternContractsHoldCli interp)
    (hagree : ModelAgree interp P) (hr : ProtocolSetupWF r)
    (hS : ∀ evs', CliTraces (PqModelRel interp P) interp r (CliTurn.init (initDirs interp r)) evs' →
      InvertsGuarded interp r evs' →
      (∃ g ss vis, Explains interp r S g ss vis evs') ∨
        CollisionAfterExplainedPrefix interp r S evs')
    {evs : List CliEvent}
    (htr : CliTraces (PqModelRelB2 interp P) interp r (CliTurn.init (initDirs interp r)) evs)
    (hg : InvertsGuarded interp r evs) :
    (∃ g ss vis, Explains interp r S g ss vis evs) ∨
      CollisionAfterExplainedPrefix interp r S evs := by
  have hsim₀ : PqTurnSim1A (interpOfParams interp P) P r
      (CliTurn.init (initDirs interp r))
      (CliTurn.init (initDirs (interpOfParams interp P) r)) [] := by
    rw [congrFun (initDirs_interpOfParams interp P).symm r]; exact pqTurnSim1A_init hr hagree
  obtain ⟨evs', htr', hrel⟩ := traces_b2_to_inCap hext hagree hr htr hsim₀
  exact (hS evs' htr' (invertsGuarded_of_forall₂_relEv hrel hg)).imp
    (fun ⟨g, ss, vis, hex'⟩ => ⟨g, ss, vis, (explains_iff_of_forall₂_relEv hrel).mpr hex'⟩)
    (collision_of_forall₂_relEv hrel)

end RelEvTransfer

/-- Whole-protocol CLI refinement for the bounded-I/O model relation `PqModelRelB2`. -/
theorem comp_refines_cli_model_b2 : CompRefinesCliModelB2 := fun interp hext P hagree r hr =>
  let ⟨S, hS⟩ := comp_refines_cli_model interp hext P hagree r hr
  ⟨S, fun _ htr hg => b2_trace_transfer hext hagree hr hS htr hg⟩

/-- Whole-protocol CLI refinement for the bounded-I/O model relation `PqModelRelB2` at
`realCliHooks` with real SPQR V1 semantics (`RealSpqrMatch`). -/
theorem comp_refines_cli_model_b2_real :
    CompRefinesCliRealAt
      (fun interp => PqModelRelB2 interp ⟨realCliHooks.C, realCliHooks.Q⟩) :=
  fun interp hext hmatch r hr =>
    let ⟨T, hS⟩ := comp_refines_cli_model_real interp hext hmatch r hr
    ⟨T, fun _ htr hg =>
      b2_trace_transfer (P := ⟨realCliHooks.C, realCliHooks.Q⟩) hext hmatch hr hS htr hg⟩

/--
info: 'DY.Libsignal.Composed.Refinement.Cli.comp_refines_cli_model_b2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_refines_cli_model_b2

end DY.Libsignal.Composed.Refinement.Cli
