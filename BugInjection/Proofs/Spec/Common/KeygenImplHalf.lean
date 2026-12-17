/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Framework.KeygenSatisfiable
public import BugInjection.Framework.KeygenShape

/-!
# Directory-Opaque `keygen` Implementation-Half Driver (`KeygenImplHalf`)

Self-contained, legacy-free implementation-half toolkit for refuting `SignalSessionSecureKeygen`
across all compiled-ELF BugInjection carriers (2-call, 3-call, multi-call up to 25 calls,
`.clear`, session-record `.leak`, `nB = 1` OPK, `exit = 1` rejections, and post-boot `SIGABRT`
progress refutations):

1. **Computable `FileListKg` / `DirectorySnapshot` algebra (`isCliFilePathKg`, `evalFileListKg`):**
   covers all `partyDirs` (including 2-level `public/*` subdirectories) and `bundle/*`, proving
   `filesOf_eq_evalFileListKg`, `filesVisibleKg_of_check`, `filesBoundedKg_of_check`,
   `scrubDir_filesOf_eq`, `clearSession_filesOf_eq`, `pinPeerIdentity_filesOf_eq`, and
   `bundleFromPublic_filesOf_eq`;
2. **Computable guards:** `checkKeygenInputsFor`, `checkInputsForKg`, `checkStdinBoundedKg`,
   `checkPqFromHonestKg`, `checkPreKeyPqFromHonestKg`, `checkValidBundleChoice`,
   `checkKeyInRecord`, `checkSessionLeaksKg`, `checkValidCallKg`, `invertsGuardedKeygen_of_noInverts`;
3. **`KeygenBoot` constructors:** `keygenBoot_of_runs` and `keygenBoot_of_runs_elf`;
4. **Generic turn & list-stepped trace driver:** `mkTurnKg`, `TurnStateKg`, `TraceStepKg`,
   `step_alice_run`, `step_bob_run`, `step_clear_alice`, `step_clear_bob`,
   `cliTracesKeygen_of_steps`, `cliReachableKeygen_of_steps`, `impl_half_keygen_of_trace`,
   `impl_half_keygen_of_steps`, `impl_half_keygen_of_2_calls`, and `impl_half_keygen_of_3_calls`;
5. **Post-boot progress refutation:** `cliRun_eq_none_of_unmatched`,
   `not_outcomeMatchesProcess_of_abort_stdout_ne_nil`,
   `not_signalSessionSecureKeygen_of_postboot_unmatched_after_steps`, and
   `not_signalSessionSecureKeygen_of_postboot_unmatched`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Common.KeygenImplHalf

open Arm64 (FsEntry FsPath FsState normalizePath)
open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address CliElfAddrs CliReachesSampleNttStuckElf Cmd Inputs Outcome OutcomeMatchesProcess
  bundleDir cliProcessInputs cliProgElf cliReachesSampleNttStuck_imp_elf cliRun cliRunElf
  coinsFile filesOf identityFile partyDirs resolveCliElfAddrs stdioPaths
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (bundleBlob parseBundleFiles parsePreKeyWire preKeyWire)
open DY.Libsignal.Rust (EligibleForSessionPromotion KeyInRecord RecordRec decodeRecordBytes?
  decodeRecordBytes?_sound recordBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (ecKey)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot emptyDir peerOfPair sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliEventKg CliReachableKeygen CliTracesKeygen CliTurnKg
  CompRefinesCliKeygenBinary ExternContractsHoldKeygen FilesBoundedKg FilesVisibleKg InputsForKg
  InvertsGuardedKeygen KeyInDirKeygen KeygenBoot KeygenInputsFor KeygenSetup KeygenSetupWF
  LeaksFromKeygen PqFromHonestKg PreKeyNoMatchKg RealPrimsMatchKg StdinBoundedKg ValidBundleChoice
  ValidCallKeygen bundleFromPublic coinsLenKg elfRelKg keygenArgv pinPeerIdentity runEventOfKg
  runInputKg samePath scrubDir sentBodyKg
)
open DY.Libsignal.Composed.Security (SignalSessionSecure)
open Symbolic.BugInjection (
  KeygenFitsPinned KeygenWitnessRec cliCompShapeKeygen
  not_signalSessionSecureKeygen_of_postboot_progress_fail real_prims_admissible_keygen_witness
)

/-! ## 1. Kernel-Reducible Decimal Formatting and Computable Equality Helpers -/

@[expose] def digitStrFast : Nat → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"

/-- Kernel-reducible decimal formatting matching `toString (n : Nat)` on all `n : Nat` (without
invoking `Nat.toDigits` for `n < 1000`, covering all valid device IDs `1..=127` and pre-key IDs
`0..=101`). -/
@[expose] def natToStrFast (n : Nat) : String :=
  if n < 10 then digitStrFast n
  else if n < 100 then digitStrFast (n / 10) ++ digitStrFast (n % 10)
  else if n < 1000 then
    digitStrFast (n / 100) ++ digitStrFast ((n / 10) % 10) ++ digitStrFast (n % 10)
  else toString n

private theorem digitStrFast_eq_repr (d : Nat) (hd : d < 10) :
    digitStrFast d = Nat.repr d := by
  rw [Nat.repr_of_lt hd]
  match d with
  | 0 => rw [Nat.digitChar_eq_zero.mpr rfl]; rfl
  | 1 => rw [Nat.digitChar_eq_one.mpr rfl]; rfl
  | 2 => rw [Nat.digitChar_eq_two.mpr rfl]; rfl
  | 3 => rw [Nat.digitChar_eq_three.mpr rfl]; rfl
  | 4 => rw [Nat.digitChar_eq_four.mpr rfl]; rfl
  | 5 => rw [Nat.digitChar_eq_five.mpr rfl]; rfl
  | 6 => rw [Nat.digitChar_eq_six.mpr rfl]; rfl
  | 7 => rw [Nat.digitChar_eq_seven.mpr rfl]; rfl
  | 8 => rw [Nat.digitChar_eq_eight.mpr rfl]; rfl
  | 9 => rw [Nat.digitChar_eq_nine.mpr rfl]; rfl
  | _ + 10 => omega

theorem natToStrFast_eq_toString (n : Nat) : natToStrFast n = toString n := by
  rw [Nat.toString_eq_repr]
  unfold natToStrFast
  by_cases h1 : n < 10
  · simp only [h1, ↓reduceIte, digitStrFast_eq_repr n h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n < 100
    · simp only [h2, ↓reduceIte]
      rw [Nat.repr_eq_repr_append_repr (by omega),
          digitStrFast_eq_repr (n / 10) (by omega),
          digitStrFast_eq_repr (n % 10) (by omega)]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : n < 1000
      · simp only [h3, ↓reduceIte]
        rw [Nat.repr_eq_repr_append_repr (by omega),
            Nat.repr_eq_repr_append_repr (n := n / 10) (by omega)]
        have hdiv : (n / 10) / 10 = n / 100 := by omega
        rw [hdiv,
            digitStrFast_eq_repr (n / 100) (by omega),
            digitStrFast_eq_repr ((n / 10) % 10) (by omega),
            digitStrFast_eq_repr (n % 10) (by omega)]
      · simp only [h3, ↓reduceIte, Nat.toString_eq_repr]

/-- Kernel-reducible mirror of `Address.text`. -/
@[expose] def addressTextFast (a : Address) : String :=
  a.name ++ "." ++ natToStrFast a.device

theorem addressTextFast_eq (a : Address) : addressTextFast a = a.text := by
  unfold addressTextFast Address.text
  rw [natToStrFast_eq_toString]

/-- Kernel-reducible mirror of `Cmd.argv`. -/
@[expose] def cmdArgvFast : Cmd → List String
  | .keygen me n => ["keygen", addressTextFast me, natToStrFast n]
  | .init peer bundle => ["init", addressTextFast peer, bundle]
  | .send peer => ["send", addressTextFast peer]
  | .recv peer => ["recv", addressTextFast peer]

theorem cmdArgvFast_eq (c : Cmd) : cmdArgvFast c = c.argv := by
  cases c <;> simp [cmdArgvFast, Cmd.argv, addressTextFast_eq, natToStrFast_eq_toString]

/-- Kernel-reducible mirror of `keygenArgv`. -/
@[expose] def keygenArgvFast (me : Address) (n : Nat) : List String :=
  ["keygen", addressTextFast me, natToStrFast n]

theorem keygenArgvFast_eq (me : Address) (n : Nat) : keygenArgvFast me n = keygenArgv me n := by
  simp [keygenArgvFast, keygenArgv, addressTextFast_eq, natToStrFast_eq_toString]

/-- Kernel-reducible mirror of `sessionPathOfPair`. -/
@[expose] def sessionPathOfPairFast (alice : Participant) (aliceAddr bobAddr : Address)
    (p : Participant) : String :=
  "sessions/" ++ addressTextFast (peerOfPair alice aliceAddr bobAddr p)

theorem sessionPathOfPairFast_eq (alice : Participant) (aliceAddr bobAddr : Address)
    (p : Participant) :
    sessionPathOfPairFast alice aliceAddr bobAddr p =
      sessionPathOfPair alice aliceAddr bobAddr p := by
  unfold sessionPathOfPairFast sessionPathOfPair CryptoVerification.SignalSession.sessionFile
  rw [addressTextFast_eq]

@[expose] def addressEq (a b : Address) : Bool :=
  (a.name == b.name) && (a.device == b.device)

theorem addressEq_iff {a b : Address} : addressEq a b = true ↔ a = b := by
  cases a; cases b
  simp [addressEq]

@[expose] def cmdEq : Cmd → Cmd → Bool
  | .keygen a n, .keygen b m => addressEq a b && (n == m)
  | .init a d1, .init b d2 => addressEq a b && (d1 == d2)
  | .send a, .send b => addressEq a b
  | .recv a, .recv b => addressEq a b
  | _, _ => false

theorem cmdEq_iff {c1 c2 : Cmd} : cmdEq c1 c2 = true ↔ c1 = c2 := by
  cases c1 <;> cases c2 <;> simp [cmdEq, addressEq_iff]

@[expose] def runEventEq (e1 e2 : RunEvent) : Bool :=
  (e1.party == e2.party) && cmdEq e1.cmd e2.cmd && (e1.input == e2.input) &&
    (e1.coins == e2.coins) && (e1.exit == e2.exit)

theorem runEventEq_iff {e1 e2 : RunEvent} : runEventEq e1 e2 = true ↔ e1 = e2 := by
  cases e1; cases e2
  simp [runEventEq, cmdEq_iff, and_assoc]

@[expose] def envEventEq : EnvEvent → EnvEvent → Bool
  | .leak p1 s1, .leak p2 s2 => (p1 == p2) && (s1 == s2)
  | .breakDH, .breakDH => true
  | .breakKEM, .breakKEM => true
  | .invertDH pk1 sk1, .invertDH pk2 sk2 => (pk1 == pk2) && (sk1 == sk2)
  | .invertKEM pk1 sk1, .invertKEM pk2 sk2 => (pk1 == pk2) && (sk1 == sk2)
  | .registerCorrupt p1 k1, .registerCorrupt p2 k2 => (p1 == p2) && (k1 == k2)
  | _, _ => false

theorem envEventEq_iff {e1 e2 : EnvEvent} : envEventEq e1 e2 = true ↔ e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [envEventEq]

@[expose] def cliEventKgEq : CliEventKg → CliEventKg → Bool
  | .run e1, .run e2 => runEventEq e1 e2
  | .env e1, .env e2 => envEventEq e1 e2
  | .clear p1, .clear p2 => p1 == p2
  | _, _ => false

theorem cliEventKgEq_iff {e1 e2 : CliEventKg} : cliEventKgEq e1 e2 = true ↔ e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [cliEventKgEq, runEventEq_iff, envEventEq_iff]

@[expose] def cliEventKgListEq : List CliEventKg → List CliEventKg → Bool
  | [], [] => true
  | x :: xs, y :: ys => cliEventKgEq x y && cliEventKgListEq xs ys
  | _, _ => false

theorem cliEventKgListEq_eq {l1 l2 : List CliEventKg} (h : cliEventKgListEq l1 l2 = true) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [cliEventKgListEq] at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp [cliEventKgListEq] at h
    | cons y ys =>
      simp only [cliEventKgListEq, Bool.and_eq_true] at h
      rw [cliEventKgEq_iff.mp h.1, ih h.2]

/-! ## 2. Computable `FileListKg` and `filesOf` Bridge -/

/-- Concrete directory file list `(path, bytes)` used by `keygen` and post-boot CLI calls. -/
abbrev FileListKg := List (String × HwBytes)

/-- Canonical directory paths for `partyDirs` (including `public` and its 4 subdirs) plus `bundle`. -/
@[expose] def cliDirPathsKg : List FsPath :=
  partyDirs.map normalizePath ++ [[bundleDir]]

/-- Computable check that `p` is a valid regular-file path under `cliDirPathsKg` (non-empty,
non-stdio, not itself a directory in `cliDirPathsKg`, every proper ancestor in `cliDirPathsKg`,
no leading `/`, no `..`). Covers all root, private, `public/*`, and `bundle/*` files. -/
@[expose] def isCliFilePathKg (p : String) : Bool :=
  let np := normalizePath p
  !np.isEmpty &&
  !(stdioPaths.map normalizePath).contains np &&
  !cliDirPathsKg.contains np &&
  ((FsPath.nonEmptyPrefixes np).dropLast).all (fun pref => cliDirPathsKg.contains pref) &&
  !Arm64.hasLeadingSlash p &&
  !Arm64.hasDotDot p

/-- Computable check for `FilesVisibleKg`. -/
@[expose] def checkFilesVisibleKg (files : FileListKg) : Bool :=
  files.all fun f =>
    !(normalizePath f.1).isEmpty &&
    !(stdioPaths.map normalizePath).contains (normalizePath f.1) &&
    !Arm64.hasLeadingSlash f.1 &&
    !Arm64.hasDotDot f.1 &&
    decide (f.2.length ≤ Arm64.MAX_LFS_FILESIZE)

theorem filesVisibleKg_of_check {files : FileListKg} (h : checkFilesVisibleKg files = true) :
    FilesVisibleKg files := by
  intro f hf
  have h1 := List.all_eq_true.mp h f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

/-- Computable check that every entry of `files` has a valid `isCliFilePathKg` path and `< 2^31`
bytes. Implies both `FilesVisibleKg` and `FilesBoundedKg (filesOf files)`. -/
@[expose] def checkFilesBoundedKg (files : FileListKg) : Bool :=
  files.all fun x => isCliFilePathKg x.1 && decide (x.2.length < 2 ^ 31)

/-- Alias for `checkFilesBoundedKg`. -/
abbrev validFileListKg := checkFilesBoundedKg

theorem validFileListKg_paths {files : FileListKg} (h : checkFilesBoundedKg files = true) :
    files.all (fun x => isCliFilePathKg x.1) = true :=
  List.all_eq_true.mpr fun x hx =>
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h x hx)).1

theorem validFileListKg_filter {files : FileListKg} (pred : String × HwBytes → Bool)
    (h : checkFilesBoundedKg files = true) : checkFilesBoundedKg (files.filter pred) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_filter hx)

theorem paths_filter {files : FileListKg} (pred : String × HwBytes → Bool)
    (h : files.all (fun x => isCliFilePathKg x.1) = true) :
    (files.filter pred).all (fun x => isCliFilePathKg x.1) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_filter hx)

private theorem isCliFilePathKg_props {p : String} (h : isCliFilePathKg p = true) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath ∧
    normalizePath p ∉ cliDirPathsKg ∧
    (∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast, pref ∈ cliDirPathsKg) ∧
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  unfold isCliFilePathKg at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨(fun hemp => by rw [hemp] at h; cases h.1.1.1.1.1),
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem filesVisibleKg_of_valid {files : FileListKg} (h : checkFilesBoundedKg files = true) :
    FilesVisibleKg files := by
  have hmax : 2 ^ 31 ≤ Arm64.MAX_LFS_FILESIZE := by decide
  intro f hf
  have h1 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h f hf)
  obtain ⟨hne, hstd, _, _, hsl, hdd⟩ := isCliFilePathKg_props h1.1
  exact ⟨hne, hstd, hsl, hdd, Nat.le_trans (Nat.le_of_lt (of_decide_eq_true h1.2)) hmax⟩

@[expose] def foldStepKg (np : FsPath) (acc : Option HwBytes) (x : String × HwBytes) :
    Option HwBytes :=
  if np == normalizePath x.1 then some x.2 else acc

@[expose] def evalFileListKg (l : FileListKg) (p : String) : Option HwBytes :=
  l.foldl (foldStepKg (normalizePath p)) none

private def entryFileBytesKg : Option FsEntry → Option HwBytes
  | some (.file bs) => some bs
  | _ => none

private def fsStepFileKg (fs : FsState) (x : String × HwBytes) : FsState :=
  (((FsPath.nonEmptyPrefixes (normalizePath x.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile x.1 (some (.file x.2))

private theorem setDir_foldl_nonFile {ancs : List FsPath} {np : FsPath} (fs : FsState)
    (h0 : entryFileBytesKg (fs.entries np) = none) :
    entryFileBytesKg
      ((ancs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries np) = none := by
  induction ancs generalizing fs with
  | nil => exact h0
  | cons a rest ih =>
    apply ih
    unfold FsState.setEntry
    dsimp only
    split <;> [rfl; exact h0]

private theorem setDir_foldl_outside {ancs : List FsPath} {np : FsPath} (fs : FsState)
    (hancs : ∀ pref ∈ ancs, pref ∈ cliDirPathsKg) (hnp : np ∉ cliDirPathsKg) :
    (ancs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries np =
      fs.entries np := by
  induction ancs generalizing fs with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ∈ cliDirPathsKg := hancs a (List.mem_cons_self ..)
    have hne : (np == a) = false := beq_eq_false_iff_ne.mpr (fun h => hnp (h ▸ ha))
    have hstep : (fs.setEntry a (some .dir)).entries np = fs.entries np := by
      unfold FsState.setEntry; dsimp only; rw [hne]; rfl
    rw [List.foldl_cons, ih _ (fun p hp => hancs p (List.mem_cons_of_mem a hp)), hstep]

private theorem foldl_fsStepFileKg_nonFile {l : FileListKg} {np : FsPath} (fs : FsState)
    (hl : ∀ x ∈ l, isCliFilePathKg x.1 = true) (hnp : np = [] ∨ np ∈ cliDirPathsKg)
    (h0 : entryFileBytesKg (fs.entries np) = none) :
    entryFileBytesKg ((l.foldl fsStepFileKg fs).entries np) = none := by
  induction l generalizing fs with
  | nil => exact h0
  | cons x rest ih =>
    obtain ⟨hne_nil, _, hnot_dir, _⟩ := isCliFilePathKg_props (hl x (List.mem_cons_self ..))
    have hne : (np == normalizePath x.1) = false := beq_eq_false_iff_ne.mpr fun heq =>
      hnp.elim (fun h => hne_nil (heq.symm.trans h)) (fun hdir => hnot_dir (heq ▸ hdir))
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy))
    unfold fsStepFileKg FsState.setFile; rw [FsState.setEntry]; dsimp only; rw [hne]
    exact setDir_foldl_nonFile fs h0

private theorem foldl_fsStepFileKg_file {l : FileListKg} {np : FsPath} (fs : FsState)
    (acc : Option HwBytes) (hl : ∀ x ∈ l, isCliFilePathKg x.1 = true)
    (hnot_dir : np ∉ cliDirPathsKg) (h0 : entryFileBytesKg (fs.entries np) = acc) :
    entryFileBytesKg ((l.foldl fsStepFileKg fs).entries np) = l.foldl (foldStepKg np) acc := by
  induction l generalizing fs acc with
  | nil => exact h0
  | cons x rest ih =>
    have hanc_eq := setDir_foldl_outside fs
      (isCliFilePathKg_props (hl x (List.mem_cons_self ..))).2.2.2.1 hnot_dir
    have hstep : entryFileBytesKg ((fsStepFileKg fs x).entries np) = foldStepKg np acc x := by
      unfold fsStepFileKg FsState.setFile; rw [FsState.setEntry]; dsimp only; unfold foldStepKg
      split <;> [rfl; rw [hanc_eq, h0]]
    exact ih (fsStepFileKg fs x) _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) hstep

private theorem foldStepKg_eq_none_of_not_match {l : FileListKg} {np : FsPath}
    (h : ∀ x ∈ l, (np == normalizePath x.1) = false) :
    l.foldl (foldStepKg np) none = none := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]; unfold foldStepKg; rw [h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Pointwise evaluation of `filesOf l` reduces directly to `evalFileListKg l` whenever every
entry of `l` passes `isCliFilePathKg`. -/
theorem filesOf_eq_evalFileListKg {l : FileListKg}
    (hl : l.all (fun x => isCliFilePathKg x.1) = true) (p : String) :
    filesOf l p = evalFileListKg l p := by
  have hall : ∀ x ∈ l, isCliFilePathKg x.1 = true := fun x hx => List.all_eq_true.mp hl x hx
  unfold filesOf CryptoVerification.SignalSession.fsView Arm64.Process.initFsState evalFileListKg
  dsimp only [FsState.files, FsState.getEntry, FsState.setFd]
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp only [hstd, ↓reduceIte]
    exact (foldStepKg_eq_none_of_not_match fun x hx =>
      beq_eq_false_iff_ne.mpr fun heq => (isCliFilePathKg_props (hall x hx)).2.1 (heq ▸ hstd)).symm
  · simp only [hstd, ↓reduceIte]
    by_cases hemp : (normalizePath p).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : normalizePath p = [] := List.isEmpty_iff.mp hemp
      exact (foldStepKg_eq_none_of_not_match fun x hx =>
        beq_eq_false_iff_ne.mpr fun heq =>
          (isCliFilePathKg_props (hall x hx)).1 (heq.symm.trans hnil)).symm
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hempty_init : entryFileBytesKg (({} : FsState).entries (normalizePath p)) = none := by
        show entryFileBytesKg (if (normalizePath p).isEmpty then some .dir else none) = none
        simp [hemp, entryFileBytesKg]
      by_cases hdir : normalizePath p ∈ cliDirPathsKg
      · have lhs_none := foldl_fsStepFileKg_nonFile ({} : FsState) hall (Or.inr hdir) hempty_init
        have rhs_none := foldStepKg_eq_none_of_not_match fun x hx =>
          beq_eq_false_iff_ne.mpr fun heq =>
            (isCliFilePathKg_props (hall x hx)).2.2.1 (heq ▸ hdir)
        change entryFileBytesKg ((l.foldl fsStepFileKg ({} : FsState)).entries (normalizePath p)) = _
        rw [lhs_none, rhs_none]
      · change entryFileBytesKg ((l.foldl fsStepFileKg ({} : FsState)).entries (normalizePath p)) = _
        exact foldl_fsStepFileKg_file ({} : FsState) none hall hdir hempty_init

private theorem foldStepKg_init (np : FsPath) (l : FileListKg) (init : Option HwBytes) :
    l.foldl (foldStepKg np) init = (l.foldl (foldStepKg np) none).or init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (foldStepKg np init x), ih (foldStepKg np none x), Option.or_assoc]
    congr 1
    unfold foldStepKg
    split <;> rfl

theorem evalFileListKg_append (l1 l2 : FileListKg) (p : String) :
    evalFileListKg (l1 ++ l2) p = (evalFileListKg l2 p).or (evalFileListKg l1 p) := by
  unfold evalFileListKg
  rw [List.foldl_append, foldStepKg_init]

theorem filesOf_append_eq_or {l1 l2 : FileListKg}
    (hl1 : l1.all (fun x => isCliFilePathKg x.1) = true)
    (hl2 : l2.all (fun x => isCliFilePathKg x.1) = true) (p : String) :
    filesOf (l1 ++ l2) p = (filesOf l2 p).or (filesOf l1 p) := by
  have hall : (l1 ++ l2).all (fun x => isCliFilePathKg x.1) = true := by
    simp [List.all_append, hl1, hl2]
  rw [filesOf_eq_evalFileListKg hall, filesOf_eq_evalFileListKg hl2,
    filesOf_eq_evalFileListKg hl1, evalFileListKg_append]

private theorem foldStepKg_mem {np : FsPath} {l : FileListKg} {init : Option HwBytes} {b : HwBytes}
    (h : l.foldl (foldStepKg np) init = some b) : init = some b ∨ ∃ q, (q, b) ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl h
  | cons x rest ih =>
    rw [List.foldl_cons] at h
    rcases ih h with hinit | ⟨q, hq⟩
    · unfold foldStepKg at hinit
      split at hinit
      · injection hinit with hb; exact Or.inr ⟨x.1, hb ▸ List.mem_cons_self ..⟩
      · exact Or.inl hinit
    · exact Or.inr ⟨q, List.mem_cons_of_mem x hq⟩

theorem filesBoundedKg_of_check {files : FileListKg} (h : checkFilesBoundedKg files = true) :
    FilesBoundedKg (filesOf files) := by
  intro path b hb
  rw [filesOf_eq_evalFileListKg (validFileListKg_paths h), evalFileListKg] at hb
  rcases foldStepKg_mem hb with hnone | ⟨q, hq⟩
  · cases hnone
  · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h (q, b) hq)).2

/-- Computable extensional equality check between two `FileListKg`s (independent of entry order). -/
@[expose] def sameEvalFileListKg (l1 l2 : FileListKg) : Bool :=
  l1.all (fun x => evalFileListKg l1 x.1 == evalFileListKg l2 x.1) &&
  l2.all (fun x => evalFileListKg l1 x.1 == evalFileListKg l2 x.1)

private theorem evalFileListKg_congr {l : FileListKg} {p q : String}
    (h : normalizePath p = normalizePath q) :
    evalFileListKg l p = evalFileListKg l q := by
  unfold evalFileListKg; rw [h]

theorem evalFileListKg_eq_of_sameEval {l1 l2 : FileListKg}
    (hsame : sameEvalFileListKg l1 l2 = true) (p : String) :
    evalFileListKg l1 p = evalFileListKg l2 p := by
  unfold sameEvalFileListKg at hsame
  obtain ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp hsame
  by_cases hm1 : ∃ x ∈ l1, normalizePath x.1 = normalizePath p
  · obtain ⟨x, hx, hnx⟩ := hm1
    rw [← evalFileListKg_congr hnx, ← evalFileListKg_congr hnx]
    exact beq_iff_eq.mp (List.all_eq_true.mp ha1 x hx)
  · by_cases hm2 : ∃ x ∈ l2, normalizePath x.1 = normalizePath p
    · obtain ⟨x, hx, hnx⟩ := hm2
      rw [← evalFileListKg_congr hnx, ← evalFileListKg_congr hnx]
      exact beq_iff_eq.mp (List.all_eq_true.mp ha2 x hx)
    · unfold evalFileListKg
      rw [foldStepKg_eq_none_of_not_match (fun x hx =>
            beq_eq_false_iff_ne.mpr fun h => hm1 ⟨x, hx, h.symm⟩),
          foldStepKg_eq_none_of_not_match (fun x hx =>
            beq_eq_false_iff_ne.mpr fun h => hm2 ⟨x, hx, h.symm⟩)]

theorem filesOf_eq_of_sameEval {l1 l2 : FileListKg}
    (hl1 : l1.all (fun x => isCliFilePathKg x.1) = true)
    (hl2 : l2.all (fun x => isCliFilePathKg x.1) = true)
    (hsame : sameEvalFileListKg l1 l2 = true) :
    filesOf l1 = filesOf l2 := by
  funext p
  rw [filesOf_eq_evalFileListKg hl1, filesOf_eq_evalFileListKg hl2]
  exact evalFileListKg_eq_of_sameEval hsame p

/-! ## 3. `scrubListKg`, `clearSessionList`, `pinPeerIdentityList`, and `bundleFromPublicList` -/

private theorem foldStepKg_filter_neg (pred : FsPath → Bool) (np : FsPath) (l : FileListKg)
    (init : Option HwBytes) (hpred : pred np = false) :
    (l.filter fun x => !pred (normalizePath x.1)).foldl (foldStepKg np) init =
      l.foldl (foldStepKg np) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hx : pred (normalizePath x.1)
    · simp only [Bool.not_false, ↓reduceIte, List.foldl_cons]
      exact ih (foldStepKg np init x)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : (np == normalizePath x.1) = false := beq_eq_false_iff_ne.mpr fun heq => by
        rw [← heq, hpred] at hx; cases hx
      have hstep : foldStepKg np init x = init := by unfold foldStepKg; rw [hne]; rfl
      rw [hstep]
      exact ih init

private theorem evalFileListKg_filter_pred (pred : FsPath → Bool) (l : FileListKg) (p : String) :
    evalFileListKg (l.filter fun x => !pred (normalizePath x.1)) p =
      if pred (normalizePath p) then none else evalFileListKg l p := by
  unfold evalFileListKg
  cases hp : pred (normalizePath p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact foldStepKg_filter_neg pred (normalizePath p) l none hp
  · simp only [↓reduceIte]
    exact foldStepKg_eq_none_of_not_match fun x hx => by
      have hfx : (!pred (normalizePath x.1)) = true := (List.mem_filter.mp hx).2
      exact beq_eq_false_iff_ne.mpr fun heq => by rw [← heq, hp] at hfx; cases hfx

/-- Path predicate scrubbed by `scrubDir` (`coins` and `bundle/*`). -/
@[expose] def isScrubbedPathKg (p : String) : Bool :=
  samePath p coinsFile || (normalizePath p).head? == some bundleDir

private def scrubPredKg (np : FsPath) : Bool :=
  (np == normalizePath coinsFile) || (np.head? == some bundleDir)

/-- List counterpart of `scrubDir`: drops `coins` and `bundle/*` entries. -/
@[expose] def scrubListKg (files : FileListKg) : FileListKg :=
  files.filter fun x => !isScrubbedPathKg x.1

theorem scrubListKg_paths {files : FileListKg}
    (hl : files.all (fun x => isCliFilePathKg x.1) = true) :
    (scrubListKg files).all (fun x => isCliFilePathKg x.1) = true :=
  paths_filter _ hl

theorem scrubListKg_valid {files : FileListKg} (h : checkFilesBoundedKg files = true) :
    checkFilesBoundedKg (scrubListKg files) = true :=
  validFileListKg_filter _ h

theorem scrubDir_filesOf_eq {files : FileListKg}
    (hl : files.all (fun x => isCliFilePathKg x.1) = true) :
    scrubDir (filesOf files) = filesOf (scrubListKg files) := by
  funext p
  rw [filesOf_eq_evalFileListKg (scrubListKg_paths hl)]
  unfold scrubDir
  rw [filesOf_eq_evalFileListKg hl]
  have hflt : scrubListKg files = files.filter (fun x => !scrubPredKg (normalizePath x.1)) := rfl
  rw [hflt, evalFileListKg_filter_pred]
  rfl

/-- List counterpart of deleting a party's session file at `sessPath`. -/
@[expose] def clearSessionList (sessPath : String) (files : FileListKg) : FileListKg :=
  files.filter fun x => !samePath x.1 sessPath

theorem clearSessionList_paths {sessPath : String} {files : FileListKg}
    (hl : files.all (fun x => isCliFilePathKg x.1) = true) :
    (clearSessionList sessPath files).all (fun x => isCliFilePathKg x.1) = true :=
  paths_filter _ hl

theorem clearSessionList_valid {sessPath : String} {files : FileListKg}
    (h : checkFilesBoundedKg files = true) :
    checkFilesBoundedKg (clearSessionList sessPath files) = true :=
  validFileListKg_filter _ h

theorem clearSession_filesOf_eq {sessPath : String} {files : FileListKg}
    (hl : files.all (fun x => isCliFilePathKg x.1) = true) :
    (fun path => if samePath path sessPath then none else filesOf files path) =
      filesOf (clearSessionList sessPath files) := by
  funext path
  rw [filesOf_eq_evalFileListKg hl, filesOf_eq_evalFileListKg (clearSessionList_paths hl)]
  have hflt : clearSessionList sessPath files =
      files.filter (fun x => !(normalizePath x.1 == normalizePath sessPath)) := rfl
  rw [hflt, evalFileListKg_filter_pred (fun np => np == normalizePath sessPath)]
  rfl

/-- List counterpart of `pinPeerIdentity`: copies `peerFiles`'s `"public/identity-key"` into
`identityFile peerName` of `myFiles` (or deletes it if absent in `peerFiles`). -/
@[expose] def pinPeerIdentityList (peerName : String) (peerFiles myFiles : FileListKg) :
    FileListKg :=
  match evalFileListKg peerFiles "public/identity-key" with
  | some ik => myFiles ++ [(identityFile peerName, ik)]
  | none => myFiles.filter fun x => !samePath x.1 (identityFile peerName)

theorem pinPeerIdentityList_paths {peerName : String} {peerFiles myFiles : FileListKg}
    (hm : myFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hid : isCliFilePathKg (identityFile peerName) = true) :
    (pinPeerIdentityList peerName peerFiles myFiles).all (fun x => isCliFilePathKg x.1) = true := by
  unfold pinPeerIdentityList
  cases evalFileListKg peerFiles "public/identity-key" with
  | none => exact paths_filter _ hm
  | some ik =>
    simp [List.all_append, hm, hid]

theorem pinPeerIdentityList_valid {peerName : String} {peerFiles myFiles : FileListKg}
    (hp : checkFilesBoundedKg peerFiles = true)
    (hm : checkFilesBoundedKg myFiles = true)
    (hid : isCliFilePathKg (identityFile peerName) = true) :
    checkFilesBoundedKg (pinPeerIdentityList peerName peerFiles myFiles) = true := by
  unfold pinPeerIdentityList
  cases hev : evalFileListKg peerFiles "public/identity-key" with
  | none => exact validFileListKg_filter _ hm
  | some ik =>
    have hik : ik.length < 2 ^ 31 := by
      have hbd := filesBoundedKg_of_check hp "public/identity-key" ik
      rw [filesOf_eq_evalFileListKg (validFileListKg_paths hp), hev] at hbd
      exact hbd rfl
    simp [checkFilesBoundedKg, List.all_append, List.all_cons, List.all_nil] at hm ⊢
    exact ⟨hm, hid, hik⟩

theorem pinPeerIdentity_filesOf_eq {peerName : String} {peerFiles myFiles : FileListKg}
    (hp : peerFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hm : myFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hid : isCliFilePathKg (identityFile peerName) = true) :
    pinPeerIdentity peerName (filesOf peerFiles) (filesOf myFiles) =
      filesOf (pinPeerIdentityList peerName peerFiles myFiles) := by
  funext path
  rw [filesOf_eq_evalFileListKg (pinPeerIdentityList_paths hm hid)]
  unfold pinPeerIdentity
  rw [filesOf_eq_evalFileListKg hp, filesOf_eq_evalFileListKg hm]
  unfold pinPeerIdentityList
  cases hev : evalFileListKg peerFiles "public/identity-key" with
  | none =>
    have hflt : (myFiles.filter fun x => !samePath x.1 (identityFile peerName)) =
        myFiles.filter (fun x => !(normalizePath x.1 == normalizePath (identityFile peerName))) :=
      rfl
    rw [hflt, evalFileListKg_filter_pred (fun np => np == normalizePath (identityFile peerName))]
    rfl
  | some ik =>
    rw [evalFileListKg_append]
    have hsingle : evalFileListKg [(identityFile peerName, ik)] path =
        if samePath path (identityFile peerName) then some ik else none := by
      unfold evalFileListKg foldStepKg samePath
      simp
    rw [hsingle]
    cases hs : samePath path (identityFile peerName) <;> simp [Option.or]

/-- Computable checker verifying that `pinPeerIdentity peerName (scrubDir (filesOf rawPeer))
(scrubDir (filesOf rawMy))` equals `filesOf expected`. -/
@[expose] def checkPinPeerIdentity (peerName : String)
    (rawPeer rawMy expected : FileListKg) : Bool :=
  rawPeer.all (fun x => isCliFilePathKg x.1) &&
  rawMy.all (fun x => isCliFilePathKg x.1) &&
  expected.all (fun x => isCliFilePathKg x.1) &&
  isCliFilePathKg (identityFile peerName) &&
  sameEvalFileListKg
    (pinPeerIdentityList peerName (scrubListKg rawPeer) (scrubListKg rawMy))
    expected

theorem pinPeerIdentity_scrub_filesOf_eq_of_check {peerName : String}
    {rawPeer rawMy expected : FileListKg}
    (h : checkPinPeerIdentity peerName rawPeer rawMy expected = true) :
    pinPeerIdentity peerName (scrubDir (filesOf rawPeer)) (scrubDir (filesOf rawMy)) =
      filesOf expected := by
  unfold checkPinPeerIdentity at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hm⟩, hexp⟩, hid⟩, hsame⟩ := h
  rw [scrubDir_filesOf_eq hp, scrubDir_filesOf_eq hm,
    pinPeerIdentity_filesOf_eq (scrubListKg_paths hp) (scrubListKg_paths hm) hid]
  exact filesOf_eq_of_sameEval
    (pinPeerIdentityList_paths (scrubListKg_paths hm) hid) hexp hsame

/-- List counterpart of `bundleFromPublic` reading from `bobFiles` via `evalFileListKg` (using
kernel-reducible `natToStrFast`). -/
@[expose] def bundleFromPublicList (bobFiles : FileListKg)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) : FileListKg :=
  let get (p : String) := (evalFileListKg bobFiles p).getD []
  let kpkSrc := match kpkChoice with
    | .inl () => "public/last-resort-kyber-pre-keys/1"
    | .inr id => "public/one-time-kyber-pre-keys/" ++ natToStrFast id
  [ (bundleDir ++ "/identity-key", get "public/identity-key")
  , (bundleDir ++ "/registration-id", get "public/registration-id")
  , (bundleDir ++ "/signed-pre-key", get "public/signed-pre-keys/1")
  , (bundleDir ++ "/kyber-pre-key", get kpkSrc) ] ++
  match opkChoice with
  | some id => [(bundleDir ++ "/one-time-pre-key", get ("public/one-time-pre-keys/" ++ natToStrFast id))]
  | none => []

theorem bundleFromPublic_filesOf_eq {bobFiles : FileListKg}
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    bundleFromPublic (filesOf bobFiles) kpkChoice opkChoice =
      bundleFromPublicList bobFiles kpkChoice opkChoice := by
  unfold bundleFromPublic bundleFromPublicList
  simp only [filesOf_eq_evalFileListKg hb, natToStrFast_eq_toString]
  rfl

theorem bundleFromPublicList_paths (bobFiles : FileListKg)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    (bundleFromPublicList bobFiles kpkChoice opkChoice).all (fun x => isCliFilePathKg x.1) = true := by
  have h1 : isCliFilePathKg (bundleDir ++ "/identity-key") = true := by decide
  have h2 : isCliFilePathKg (bundleDir ++ "/registration-id") = true := by decide
  have h3 : isCliFilePathKg (bundleDir ++ "/signed-pre-key") = true := by decide
  have h4 : isCliFilePathKg (bundleDir ++ "/kyber-pre-key") = true := by decide
  have h5 : isCliFilePathKg (bundleDir ++ "/one-time-pre-key") = true := by decide
  unfold bundleFromPublicList
  cases opkChoice <;> simp [h1, h2, h3, h4, h5]

/-! ## 4. Computable Checkers for Inputs, Bounds, `PqFromHonestKg`, Leaks, and Inverts -/

/-- Canonical `Inputs` for `keygen <me> <n>` with `coins` (kernel-reducible `argv`). -/
@[expose] def mkKeygenInputs (me : Address) (n : Nat) (coins : HwBytes) : Inputs where
  argv := keygenArgvFast me n
  dirs := partyDirs
  files := [(coinsFile, coins)]
  stdin := []

theorem isCliFilePathKg_coinsFile : isCliFilePathKg coinsFile = true := by decide

theorem keygenInputsFor_mkKeygenInputs {me : Address} {n : Nat} {coins : HwBytes}
    (hlen : coins.length ≤ Arm64.MAX_LFS_FILESIZE) :
    KeygenInputsFor me n coins (mkKeygenInputs me n coins) := by
  refine ⟨keygenArgvFast_eq me n, rfl, rfl, fun _ _ => rfl, ?_⟩
  intro f hf
  simp only [mkKeygenInputs, List.mem_singleton] at hf
  subst hf
  obtain ⟨hne, hstd, _, _, hsl, hdd⟩ := isCliFilePathKg_props isCliFilePathKg_coinsFile
  exact ⟨hne, hstd, hsl, hdd, hlen⟩

/-- Computable checker for `KeygenInputsFor me n coins i`. -/
@[expose] def checkKeygenInputsFor (me : Address) (n : Nat) (coins : HwBytes) (i : Inputs) :
    Bool :=
  (i.argv == keygenArgvFast me n) &&
  (i.dirs == partyDirs) &&
  i.stdin.isEmpty &&
  i.files.all (fun x => isCliFilePathKg x.1) &&
  sameEvalFileListKg i.files [(coinsFile, coins)] &&
  checkFilesVisibleKg i.files

theorem keygenInputsFor_of_check {me : Address} {n : Nat} {coins : HwBytes} {i : Inputs}
    (h : checkKeygenInputsFor me n coins i = true) :
    KeygenInputsFor me n coins i := by
  unfold checkKeygenInputsFor at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨hargv, hdirs⟩, hstdin⟩, hfp⟩, hsame⟩, hvis⟩ := h
  have hcoinsFp : ([(coinsFile, coins)] : FileListKg).all (fun x => isCliFilePathKg x.1) = true := by
    simp [isCliFilePathKg_coinsFile]
  exact ⟨hargv.trans (keygenArgvFast_eq me n), hdirs, hstdin,
    fun p _ => congrFun (filesOf_eq_of_sameEval hfp hcoinsFp hsame) p,
    filesVisibleKg_of_check hvis⟩

/-- Canonical `Inputs` for post-boot CLI call `c` over directory list `dirFiles` (kernel-reducible
`argv`). -/
@[expose] def mkCallInputsKg (c : CliCallKg) (dirFiles : FileListKg) : Inputs where
  argv := cmdArgvFast c.cmd
  dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])
  files := dirFiles ++ c.extra
  stdin := c.stdin

/-- Computable checker for `InputsForKg c (filesOf dirFiles) i` (order-independent on `i.files`). -/
@[expose] def checkInputsForKg (c : CliCallKg) (dirFiles : FileListKg) (i : Inputs) : Bool :=
  (i.argv == cmdArgvFast c.cmd) &&
  (i.dirs == partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])) &&
  (i.stdin == c.stdin) &&
  i.files.all (fun x => isCliFilePathKg x.1) &&
  dirFiles.all (fun x => isCliFilePathKg x.1) &&
  c.extra.all (fun x => isCliFilePathKg x.1) &&
  sameEvalFileListKg i.files (dirFiles ++ c.extra) &&
  checkFilesVisibleKg i.files

theorem inputsForKg_of_check {c : CliCallKg} {dirFiles : FileListKg} {i : Inputs}
    (h : checkInputsForKg c dirFiles i = true) :
    InputsForKg c (filesOf dirFiles) i := by
  unfold checkInputsForKg at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hargv, hdirs⟩, hstdin⟩, hifp⟩, hdfp⟩, hexfp⟩, hsame⟩, hvis⟩ := h
  have happFp : (dirFiles ++ c.extra).all (fun x => isCliFilePathKg x.1) = true := by
    simp [List.all_append, hdfp, hexfp]
  refine ⟨hargv.trans (cmdArgvFast_eq c.cmd), hdirs, hstdin, fun p _ => ?_,
    filesVisibleKg_of_check hvis⟩
  rw [congrFun (filesOf_eq_of_sameEval hifp happFp hsame) p,
    filesOf_append_eq_or hdfp hexfp p]

theorem inputsForKg_mkCallInputsKg {c : CliCallKg} {dirFiles : FileListKg}
    (hdfp : dirFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hbfp : c.bundle.all (fun x => isCliFilePathKg x.1) = true)
    (hvis : checkFilesVisibleKg (dirFiles ++ c.extra) = true) :
    InputsForKg c (filesOf dirFiles) (mkCallInputsKg c dirFiles) := by
  have hexfp : c.extra.all (fun x => isCliFilePathKg x.1) = true := by
    simp [CliCallKg.extra, List.all_append, hbfp, isCliFilePathKg_coinsFile]
  exact ⟨cmdArgvFast_eq c.cmd, rfl, rfl, fun p _ => filesOf_append_eq_or hdfp hexfp p,
    filesVisibleKg_of_check hvis⟩

private theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]
  omega

/-- Computable checker for `StdinBoundedKg c` across all `Cmd` variants. -/
@[expose] def checkStdinBoundedKg (c : CliCallKg) : Bool :=
  match c.cmd with
  | .keygen _ _ => c.stdin.isEmpty
  | .init _ _ => true
  | .send _ => decide (c.stdin.length < 2 ^ 32)
  | .recv _ =>
    decide (c.stdin.length + 2048 < 2 ^ 32) &&
    match parsePreKeyWire c.stdin with
    | some q => decide (q.message.length + 2048 < 2 ^ 32)
    | none => true

theorem stdinBoundedKg_of_check {c : CliCallKg} (h : checkStdinBoundedKg c = true) :
    StdinBoundedKg c := by
  unfold checkStdinBoundedKg at h
  unfold StdinBoundedKg
  cases hcmd : c.cmd with
  | keygen _ _ =>
    simp only [hcmd, List.isEmpty_iff] at h ⊢
    exact h
  | init _ _ => trivial
  | send _ =>
    simp only [hcmd, decide_eq_true_eq] at h ⊢
    exact h
  | recv _ =>
    simp only [hcmd, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨hlt, hq_bound⟩ := h
    refine ⟨?_, fun _ => by omega, ?_, ?_⟩
    · intro body hb; rw [hb] at hlt; simp at hlt; omega
    · intro q hq
      simp only [hq, decide_eq_true_eq] at hq_bound
      exact hq_bound
    · intro preKeyId spkId kpkId regId ik ek ct msg _ _ _ hst
      have hle := msg_length_le_preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg
      rw [← hst] at hle
      omega

/-- Direct membership shortcut for `PqFromHonestKg`. -/
theorem pqFromHonestKg_of_mem {sent : List HwBytes} {body : HwBytes} (h : body ∈ sent) :
    PqFromHonestKg sent body :=
  fun m hm => ⟨body, h, m, hm, rfl⟩

/-- Computable checker for `PqFromHonestKg sent body`: fast-paths `sent.contains body`, otherwise
decodes via `SignalMessage.tryFrom protoSignalCodec` and matches `pqRatchet` against `sent`. -/
@[expose] def checkPqFromHonestKg (sent : List HwBytes) (body : HwBytes) : Bool :=
  sent.contains body ||
  match SignalMessage.tryFrom protoSignalCodec body with
  | .error _ => true
  | .ok m =>
    sent.any fun b =>
      match SignalMessage.tryFrom protoSignalCodec b with
      | .ok m' => m'.pqRatchet == m.pqRatchet
      | .error _ => false

theorem pqFromHonestKg_of_check {sent : List HwBytes} {body : HwBytes}
    (h : checkPqFromHonestKg sent body = true) :
    PqFromHonestKg sent body := by
  unfold checkPqFromHonestKg at h
  rcases Bool.or_eq_true_iff.mp h with hmem | hdec
  · exact pqFromHonestKg_of_mem (List.contains_iff_mem.mp hmem)
  · intro m hm
    rw [hm] at hdec
    obtain ⟨b, hb_mem, hb_ok⟩ := List.any_eq_true.mp hdec
    cases htry : SignalMessage.tryFrom protoSignalCodec b with
    | error _ => simp [htry] at hb_ok
    | ok m' =>
      simp only [htry, beq_iff_eq] at hb_ok
      exact ⟨b, hb_mem, m', htry, hb_ok⟩

/-- Computable checker for the PreKey `PqFromHonestKg` guard on `recv`. -/
@[expose] def checkPreKeyPqFromHonestKg (sent : List HwBytes) (stdin : HwBytes) : Bool :=
  match parsePreKeyWire stdin with
  | none => true
  | some q => checkPqFromHonestKg sent q.message

theorem preKeyPqFromHonestKg_of_check {sent : List HwBytes} {stdin : HwBytes}
    (h : checkPreKeyPqFromHonestKg sent stdin = true) :
    ∀ q, parsePreKeyWire stdin = some q → PqFromHonestKg sent q.message := by
  intro q hq
  unfold checkPreKeyPqFromHonestKg at h
  rw [hq] at h
  exact pqFromHonestKg_of_check h

/-- Computable checker for `ValidBundleChoice`. -/
@[expose] def checkValidBundleChoice (nB : Nat) (kpkChoice : Sum Unit Nat)
    (opkChoice : Option Nat) : Bool :=
  (match kpkChoice with
   | .inl () => true
   | .inr id => decide (2 ≤ id ∧ id ≤ nB + 1)) &&
  (match opkChoice with
   | none => true
   | some id => decide (1 ≤ id ∧ id ≤ nB))

theorem validBundleChoice_of_check {nB : Nat} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    (h : checkValidBundleChoice nB kpkChoice opkChoice = true) :
    ValidBundleChoice nB kpkChoice opkChoice := by
  unfold checkValidBundleChoice at h
  unfold ValidBundleChoice
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨?_, ?_⟩
  · cases kpkChoice with
    | inl u => cases u; trivial
    | inr id => exact of_decide_eq_true h1
  · cases opkChoice with
    | none => trivial
    | some id => exact of_decide_eq_true h2

/-- Computable checker for `KeyInRecord rr k` (covering all 4 disjuncts: `rootKey`, `senderChain`,
`receiverChains` priv/chainKey/messageKeys, and `pqRatchetState`). -/
@[expose] def checkKeyInRecord (rr : RecordRec) (k : HwBytes) : Bool :=
  (k == rr.current.rootKey) ||
  (match rr.current.senderChain with
   | some sc =>
     (k == sc.senderRatchetKeyPrivate) ||
     (match sc.chainKey with
      | some ck => k == ck.2
      | none => false)
   | none => false) ||
  rr.current.receiverChains.any (fun rc =>
    (!rc.senderRatchetKeyPrivate.isEmpty && (k == rc.senderRatchetKeyPrivate)) ||
    (match rc.chainKey with
     | some ck => k == ck.2
     | none => false) ||
    rc.messageKeys.any (fun mk => k == mk.2)) ||
  (k == rr.current.pqRatchetState)

theorem keyInRecord_of_check {rr : RecordRec} {k : HwBytes} (h : checkKeyInRecord rr k = true) :
    KeyInRecord rr k := by
  unfold checkKeyInRecord at h
  unfold KeyInRecord
  rcases Bool.or_eq_true_iff.mp h with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · right; left
        cases hsc : rr.current.senderChain with
        | none => simp [hsc] at h2
        | some sc =>
          simp only [hsc] at h2
          rcases Bool.or_eq_true_iff.mp h2 with hp | hck
          · exact ⟨sc, rfl, Or.inl (beq_iff_eq.mp hp)⟩
          · cases hck' : sc.chainKey with
            | none => simp [hck'] at hck
            | some ck =>
              simp only [hck', beq_iff_eq] at hck
              exact ⟨sc, rfl, Or.inr ⟨ck, hck', hck⟩⟩
    · right; right; left
      obtain ⟨rc, hrc_mem, hrc⟩ := List.any_eq_true.mp h3
      refine ⟨rc, hrc_mem, ?_⟩
      rcases Bool.or_eq_true_iff.mp hrc with h12 | hmk
      · rcases Bool.or_eq_true_iff.mp h12 with hp | hck
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            beq_iff_eq] at hp
          exact Or.inl hp
        · right; left
          cases hck' : rc.chainKey with
          | none => simp [hck'] at hck
          | some ck =>
            simp only [hck', beq_iff_eq] at hck
            exact ⟨ck, rfl, hck⟩
      · right; right
        obtain ⟨mk, hmk_mem, hmk_eq⟩ := List.any_eq_true.mp hmk
        exact ⟨mk, hmk_mem, beq_iff_eq.mp hmk_eq⟩
  · exact Or.inr (Or.inr (Or.inr (beq_iff_eq.mp h4)))

/-- Computable guard that `e` is not an `.invertDH` or `.invertKEM` event. -/
@[expose] def isNotInvertEventKg : CliEventKg → Bool
  | .env (.invertDH _ _) => false
  | .env (.invertKEM _ _) => false
  | _ => true

theorem invertsGuardedKeygen_of_noInverts
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {evs : List CliEventKg}
    (h : evs.all isNotInvertEventKg = true) :
    InvertsGuardedKeygen interp kemKeyGen ks evs := by
  intro pre post e heq
  have hmem : CliEventKg.env e ∈ evs := by rw [heq]; simp
  have hni := List.all_eq_true.mp h (.env e) hmem
  cases e <;> simp [isNotInvertEventKg] at hni ⊢

/-! ## 5. `KeygenBoot` Constructors (`cliRun` and `cliRunElf`) -/

/-- Construct `KeygenBoot (elfRelKg elf) ks` from `CallK0` (`keygen alice nA`) and `CallK1`
(`keygen bob nB`) direct-ELF runs. -/
@[expose] def keygenBoot_of_runs {elf : ElfImage} {ks : KeygenSetup}
    {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    (hinA : KeygenInputsFor ks.aliceAddr ks.nA ks.coinsA inA)
    (hinB : KeygenInputsFor ks.bobAddr ks.nB ks.coinsB inB)
    (hRunA : cliRun elf inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRun elf inB = some (.exited 0 [] (filesOf kgFilesB))) :
    KeygenBoot (elfRelKg elf) ks where
  inA := inA
  inB := inB
  rawDirA := filesOf kgFilesA
  rawDirB := filesOf kgFilesB
  inputsA := hinA
  inputsB := hinB
  runA := hRunA
  runB := hRunB

/-- `cliRunElf`-typed alias of `keygenBoot_of_runs` (since `cliRunElf elf addrs` is definitionally
`cliRun elf`). -/
@[expose] def keygenBoot_of_runs_elf {elf : ElfImage} {addrs : CliElfAddrs} {ks : KeygenSetup}
    {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    (hinA : KeygenInputsFor ks.aliceAddr ks.nA ks.coinsA inA)
    (hinB : KeygenInputsFor ks.bobAddr ks.nB ks.coinsB inB)
    (hRunA : cliRunElf elf addrs inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRunElf elf addrs inB = some (.exited 0 [] (filesOf kgFilesB))) :
    KeygenBoot (elfRelKg elf) ks :=
  keygenBoot_of_runs hinA hinB hRunA hRunB

/-! ## 6. Concrete Turn State `mkTurnKg`, `TurnStateKg`, and Step Lemmas -/

/-- Concrete `CliTurnKg` backed by file lists `aliceFiles` and `bobFiles`. -/
@[expose] def mkTurnKg (ks : KeygenSetup) (aliceFiles bobFiles : FileListKg)
    (sent : List HwBytes) (bobOff : Bool) : CliTurnKg where
  dirs := fun q =>
    if q = ks.alice then filesOf aliceFiles
    else if q = ks.bob then filesOf bobFiles
    else emptyDir
  sent := sent
  bobOff := bobOff

private theorem cliTurnKg_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurnKg.mk d1 s1 b1 = CliTurnKg.mk d2 s2 b2 := by
  subst hd hs hb; rfl

/-- Computable non-empty session record lookup in a `FileListKg`. -/
@[expose] def recordOfFileListKg (files : FileListKg) (sessPath : String) : Option HwBytes :=
  match evalFileListKg files sessPath with
  | some rec_ => if rec_.isEmpty then none else some rec_
  | none => none

private theorem mkTurnKg_dirs_eq {ks : KeygenSetup} {aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} (p : Participant) :
    (mkTurnKg ks aliceFiles bobFiles sent bobOff).dirs p =
      filesOf (if p == ks.alice then aliceFiles else if p == ks.bob then bobFiles else []) := by
  unfold mkTurnKg
  dsimp only
  by_cases ha : p = ks.alice
  · simp [ha]
  · have haB : (p == ks.alice) = false := beq_eq_false_iff_ne.mpr ha
    simp only [ha, haB, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : p = ks.bob
    · simp [hb]
    · have hbB : (p == ks.bob) = false := beq_eq_false_iff_ne.mpr hb
      simp only [hb, hbB, Bool.false_eq_true, ↓reduceIte]
      funext path
      have hnil : ([] : FileListKg).all (fun x => isCliFilePathKg x.1) = true := rfl
      rw [filesOf_eq_evalFileListKg hnil]
      rfl

theorem mkTurnKg_records_eq {ks : KeygenSetup} {aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool}
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true) (p : Participant) :
    (mkTurnKg ks aliceFiles bobFiles sent bobOff).records ks p =
      recordOfFileListKg
        (if p == ks.alice then aliceFiles else if p == ks.bob then bobFiles else [])
        (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr p) := by
  unfold CliTurnKg.records recordOfFileListKg
  rw [mkTurnKg_dirs_eq, ← sessionPathOfPairFast_eq]
  have hfp : (if p == ks.alice then aliceFiles else if p == ks.bob then bobFiles else []).all
      (fun x => isCliFilePathKg x.1) = true := by
    by_cases hpa : p == ks.alice
    · simp [hpa, ha]
    · by_cases hpb : p == ks.bob
      · simp [hpa, hpb, hb]
      · simp [hpa, hpb]
  rw [filesOf_eq_evalFileListKg hfp]
  cases evalFileListKg _ _ with
  | none => rfl
  | some rec_ =>
    cases rec_ <;> rfl

/-- Initial `CliTurnKg` after `KeygenBoot` reduces to `mkTurnKg` via `checkPinPeerIdentity`. -/
theorem initTurnKg_eq {Rel : Inputs → Option Outcome → Prop} {ks : KeygenSetup}
    {kb : KeygenBoot Rel ks} {kgFilesA kgFilesB aliceInit bobInit : FileListKg}
    (hA : kb.rawDirA = filesOf kgFilesA)
    (hB : kb.rawDirB = filesOf kgFilesB)
    (hPinA : checkPinPeerIdentity ks.bobAddr.name kgFilesB kgFilesA aliceInit = true)
    (hPinB : checkPinPeerIdentity ks.aliceAddr.name kgFilesA kgFilesB bobInit = true) :
    CliTurnKg.init kb.initDirs = mkTurnKg ks aliceInit bobInit [] false := by
  unfold CliTurnKg.init mkTurnKg
  refine cliTurnKg_mk_eq (funext fun q => ?_) rfl rfl
  unfold KeygenBoot.initDirs
  rw [hA, hB]
  by_cases hqa : q = ks.alice
  · simp only [hqa, ↓reduceIte]
    exact pinPeerIdentity_scrub_filesOf_eq_of_check hPinA
  · simp only [hqa, ↓reduceIte]
    by_cases hqb : q = ks.bob
    · simp only [hqb, ↓reduceIte]
      exact pinPeerIdentity_scrub_filesOf_eq_of_check hPinB
    · simp only [hqb, ↓reduceIte]

/-- Initial `CliTurnKg` after `KeygenBoot` reduces directly to `pinPeerIdentityList` over scrubbed
`kgFilesA` and `kgFilesB`. -/
theorem initTurnKg_eq_pinList {Rel : Inputs → Option Outcome → Prop} {ks : KeygenSetup}
    {kb : KeygenBoot Rel ks} {kgFilesA kgFilesB : FileListKg}
    (hA : kb.rawDirA = filesOf kgFilesA)
    (hB : kb.rawDirB = filesOf kgFilesB)
    (hpa : kgFilesA.all (fun x => isCliFilePathKg x.1) = true)
    (hpb : kgFilesB.all (fun x => isCliFilePathKg x.1) = true)
    (hidB : isCliFilePathKg (identityFile ks.bobAddr.name) = true)
    (hidA : isCliFilePathKg (identityFile ks.aliceAddr.name) = true) :
    CliTurnKg.init kb.initDirs =
      mkTurnKg ks
        (pinPeerIdentityList ks.bobAddr.name (scrubListKg kgFilesB) (scrubListKg kgFilesA))
        (pinPeerIdentityList ks.aliceAddr.name (scrubListKg kgFilesA) (scrubListKg kgFilesB))
        [] false := by
  unfold CliTurnKg.init mkTurnKg
  refine cliTurnKg_mk_eq (funext fun q => ?_) rfl rfl
  unfold KeygenBoot.initDirs
  rw [hA, hB, scrubDir_filesOf_eq hpa, scrubDir_filesOf_eq hpb]
  by_cases hqa : q = ks.alice
  · simp only [hqa, ↓reduceIte]
    exact pinPeerIdentity_filesOf_eq (scrubListKg_paths hpb) (scrubListKg_paths hpa) hidB
  · simp only [hqa, ↓reduceIte]
    by_cases hqb : q = ks.bob
    · simp only [hqb, ↓reduceIte]
      exact pinPeerIdentity_filesOf_eq (scrubListKg_paths hpa) (scrubListKg_paths hpb) hidA
    · simp only [hqb, ↓reduceIte]

/-- Computable checker for a single session-record `.env (.leak p k)` event at `(aliceFiles, bobFiles)`. -/
@[expose] def checkSessionLeakEventKg (ks : KeygenSetup) (aliceFiles bobFiles : FileListKg) :
    CliEventKg → Bool
  | .env (.leak p k) =>
    let dirFiles := if p == ks.alice then aliceFiles else if p == ks.bob then bobFiles else []
    let sessPath := sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr p
    match evalFileListKg dirFiles sessPath with
    | some recBytes =>
      !recBytes.isEmpty &&
      match decodeRecordBytes? recBytes with
      | some rr => checkKeyInRecord rr k
      | none => false
    | none => false
  | _ => false

/-- Computable checker for a list of session-record leaks (`LeaksFromKeygen`). -/
@[expose] def checkSessionLeaksKg (ks : KeygenSetup) (aliceFiles bobFiles : FileListKg)
    (leaks : List CliEventKg) : Bool :=
  leaks.all (checkSessionLeakEventKg ks aliceFiles bobFiles)

theorem leaksFromKeygen_nil {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {t : CliTurnKg} : LeaksFromKeygen kemKeyGen ks t [] :=
  fun _ h => nomatch h

theorem leaksFromKeygen_of_session_check
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {aliceFiles bobFiles : FileListKg} {sent : List HwBytes} {bobOff : Bool}
    {leaks : List CliEventKg}
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hchk : checkSessionLeaksKg ks aliceFiles bobFiles leaks = true) :
    LeaksFromKeygen kemKeyGen ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) leaks := by
  intro e he
  have h1 := List.all_eq_true.mp hchk e he
  cases e with
  | run _ => simp [checkSessionLeakEventKg] at h1
  | clear _ => simp [checkSessionLeakEventKg] at h1
  | env ev =>
    cases ev with
    | breakDH => simp [checkSessionLeakEventKg] at h1
    | breakKEM => simp [checkSessionLeakEventKg] at h1
    | invertDH _ _ => simp [checkSessionLeakEventKg] at h1
    | invertKEM _ _ => simp [checkSessionLeakEventKg] at h1
    | registerCorrupt _ _ => simp [checkSessionLeakEventKg] at h1
    | leak p k =>
      refine ⟨p, k, Or.inr (Or.inr ?_), rfl⟩
      unfold checkSessionLeakEventKg at h1
      dsimp only at h1
      let dirFiles := if p == ks.alice then aliceFiles else if p == ks.bob then bobFiles else []
      cases hev : evalFileListKg dirFiles
          (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr p) with
      | none =>
        change (match evalFileListKg dirFiles
            (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr p) with
          | some recBytes =>
            !recBytes.isEmpty &&
              match decodeRecordBytes? recBytes with
              | some rr => checkKeyInRecord rr k
              | none => false
          | none => false) = true at h1
        rw [hev] at h1
        cases h1
      | some recBytes =>
        change (match evalFileListKg dirFiles
            (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr p) with
          | some recBytes =>
            !recBytes.isEmpty &&
              match decodeRecordBytes? recBytes with
              | some rr => checkKeyInRecord rr k
              | none => false
          | none => false) = true at h1
        rw [hev] at h1
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1
        obtain ⟨hne, hdec⟩ := h1
        cases hrr : decodeRecordBytes? recBytes with
        | none => simp [hrr] at hdec
        | some rr =>
          simp only [hrr] at hdec
          have hrec_eq : recBytes = recordBytes rr := decodeRecordBytes?_sound hrr
          refine ⟨rr, ?_, keyInRecord_of_check hdec⟩
          rw [mkTurnKg_records_eq ha hb p]
          unfold recordOfFileListKg
          change (match evalFileListKg dirFiles
              (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr p) with
            | some rec_ => if rec_.isEmpty then none else some rec_
            | none => none) = some (recordBytes rr)
          rw [hev]
          dsimp only
          have hneB : recBytes.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
          rw [hneB, ← hrec_eq]
          rfl

/-- Computable `ValidCallKeygen` checker at `(aliceFiles, bobFiles, sent, bobOff)` with bundle
selection `(kpkChoice, opkChoice)` (used when `c.cmd = .init _ _`). -/
@[expose] def checkValidCallKg (ks : KeygenSetup) (kgFilesB aliceFiles bobFiles : FileListKg)
    (sent : List HwBytes) (bobOff : Bool) (c : CliCallKg)
    (kpkChoice : Sum Unit Nat := .inl ()) (opkChoice : Option Nat := none) : Bool :=
  let dirFiles := if c.party == ks.alice then aliceFiles
                  else if c.party == ks.bob then bobFiles else []
  (c.coins.length == coinsLenKg c.cmd) &&
  checkStdinBoundedKg c &&
  checkFilesBoundedKg dirFiles &&
  (!bobOff || c.party != ks.bob) &&
  match c.cmd with
  | .keygen _ _ => false
  | .init peer dir =>
    (c.party == ks.alice) &&
    addressEq peer (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.alice) &&
    (dir == bundleDir) &&
    c.stdin.isEmpty &&
    (recordOfFileListKg aliceFiles (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.alice)).isNone &&
    kgFilesB.all (fun x => isCliFilePathKg x.1) &&
    checkValidBundleChoice ks.nB kpkChoice opkChoice &&
    (c.bundle == bundleFromPublicList kgFilesB kpkChoice opkChoice)
  | .send peer =>
    (c.party == ks.alice || c.party == ks.bob) &&
    addressEq peer (peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) &&
    c.bundle.isEmpty &&
    decide (sent.length < 2 ^ 32 - 1) &&
    (recordOfFileListKg dirFiles (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr c.party)).isSome
  | .recv peer =>
    (c.party == ks.alice || c.party == ks.bob) &&
    addressEq peer (peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) &&
    c.bundle.isEmpty &&
    (((recordOfFileListKg dirFiles (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr c.party)).isSome &&
        match c.stdin with
        | tag :: body => (tag == wireWhisperTag) && checkPqFromHonestKg sent body
        | [] => false) ||
      ((c.party == ks.bob) && (ks.alice != ks.bob) &&
        ((c.stdin.head? != some wireWhisperTag) ||
          (recordOfFileListKg bobFiles (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob)).isNone) &&
        checkPreKeyPqFromHonestKg sent c.stdin))

theorem validCallKeygen_of_check
    {ks : KeygenSetup} {kgFilesB aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {c : CliCallKg}
    {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (h : checkValidCallKg ks kgFilesB aliceFiles bobFiles sent bobOff c kpkChoice opkChoice = true) :
    ValidCallKeygen ks (filesOf kgFilesB) (mkTurnKg ks aliceFiles bobFiles sent bobOff) c := by
  unfold checkValidCallKg at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcoins, hstdin⟩, hbd⟩, hbob⟩, hcmd⟩ := h
  refine ⟨beq_iff_eq.mp hcoins, stdinBoundedKg_of_check hstdin, ?_, ?_, ?_⟩
  · rw [mkTurnKg_dirs_eq]
    exact filesBoundedKg_of_check hbd
  · intro hbo heq
    dsimp only [mkTurnKg] at hbo
    simp [hbo, heq] at hbob
  · cases hc : c.cmd with
    | keygen _ _ => simp [hc] at hcmd
    | init peer dir =>
      simp only [hc, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none,
        addressEq_iff] at hcmd ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨hpa, hpeer⟩, hdir⟩, hst⟩, hnosess⟩, hkgB⟩, hvc⟩, hbun⟩ := hcmd
      have hrec : (mkTurnKg ks aliceFiles bobFiles sent bobOff).records ks ks.alice = none := by
        rw [mkTurnKg_records_eq ha hb ks.alice]
        simpa using hnosess
      refine ⟨hpa, hpeer, hdir, hst, hrec, kpkChoice, opkChoice,
        validBundleChoice_of_check hvc, ?_⟩
      rw [bundleFromPublic_filesOf_eq hkgB]
      exact hbun
    | send peer =>
      simp only [hc, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
        Option.isSome_iff_ne_none, addressEq_iff] at hcmd ⊢
      obtain ⟨⟨⟨⟨hp, hpeer⟩, hbun⟩, hlen⟩, hrec⟩ := hcmd
      refine ⟨(Bool.or_eq_true _ _).mp hp |>.imp beq_iff_eq.mp beq_iff_eq.mp,
        hpeer, hbun, hlen, ?_⟩
      rw [mkTurnKg_records_eq ha hb c.party]
      exact hrec
    | recv peer =>
      simp only [hc, Bool.and_eq_true, addressEq_iff, List.isEmpty_iff] at hcmd ⊢
      obtain ⟨⟨⟨hp, hpeer⟩, hbun⟩, harms⟩ := hcmd
      refine ⟨(Bool.or_eq_true _ _).mp hp |>.imp beq_iff_eq.mp beq_iff_eq.mp, hpeer, hbun, ?_⟩
      rcases Bool.or_eq_true_iff.mp harms with hwh | hpk
      · left
        obtain ⟨hrec, hst⟩ := (Bool.and_eq_true _ _).mp hwh
        refine ⟨by rw [mkTurnKg_records_eq ha hb c.party]; exact Option.isSome_iff_ne_none.mp hrec, ?_⟩
        cases hci : c.stdin with
        | nil => simp [hci] at hst
        | cons tag body =>
          simp only [hci, Bool.and_eq_true, beq_iff_eq] at hst
          exact ⟨body, hst.1 ▸ rfl, pqFromHonestKg_of_check hst.2⟩
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpk
        obtain ⟨⟨⟨hpb, hne⟩, hcond⟩, hpq⟩ := hpk
        have hba : (ks.bob == ks.alice) = false := beq_eq_false_iff_ne.mpr hne.symm
        refine ⟨hpb, ?_, preKeyPqFromHonestKg_of_check hpq⟩
        rcases Bool.or_eq_true_iff.mp hcond with hhead | hnone
        · exact Or.inl (bne_iff_ne.mp hhead)
        · right
          rw [mkTurnKg_records_eq ha hb ks.bob]
          simpa [hba] using Option.isNone_iff_eq_none.mp hnone

theorem checkValidCallKg_bundle_paths
    {ks : KeygenSetup} {kgFilesB aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {c : CliCallKg}
    {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    (h : checkValidCallKg ks kgFilesB aliceFiles bobFiles sent bobOff c kpkChoice opkChoice = true) :
    c.bundle.all (fun x => isCliFilePathKg x.1) = true := by
  unfold checkValidCallKg at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hcmd := h.2
  cases hc : c.cmd with
  | keygen _ _ => simp [hc] at hcmd
  | init peer dir =>
    simp only [hc, Bool.and_eq_true, beq_iff_eq] at hcmd
    rw [hcmd.2]
    exact bundleFromPublicList_paths kgFilesB kpkChoice opkChoice
  | send peer =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at hcmd
    rw [hcmd.1.1.2]; rfl
  | recv peer =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at hcmd
    rw [hcmd.1.2]; rfl

/-- Computable `PreKeyNoMatchKg` mirror on `bobFiles`. -/
@[expose] def checkPreKeyNoMatchKg (ks : KeygenSetup) (bobFiles : FileListKg)
    (c : CliCallKg) : Bool :=
  (c.party == ks.bob) &&
  (match c.cmd with | .recv _ => true | _ => false) &&
  (c.stdin.head? != some wireWhisperTag) &&
  match recordOfFileListKg bobFiles (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob) with
  | none => false
  | some rec_ => !decide (EligibleForSessionPromotion rec_ c.stdin)

theorem decide_preKeyNoMatchKg_eq
    {ks : KeygenSetup} {aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {c : CliCallKg}
    (hne : ks.alice ≠ ks.bob)
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true) :
    decide (PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c) =
      checkPreKeyNoMatchKg ks bobFiles c := by
  have hba : (ks.bob == ks.alice) = false := beq_eq_false_iff_ne.mpr hne.symm
  have hrec_bob :
      (mkTurnKg ks aliceFiles bobFiles sent bobOff).records ks ks.bob =
        recordOfFileListKg bobFiles (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob) := by
    rw [mkTurnKg_records_eq ha hb ks.bob]
    simp [hba]
  cases hchk : checkPreKeyNoMatchKg ks bobFiles c with
  | true =>
    apply decide_eq_true
    unfold checkPreKeyNoMatchKg at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    obtain ⟨⟨⟨hpb, hcmd⟩, hhead⟩, hrec⟩ := hchk
    refine ⟨hpb, ?_, hhead, ?_⟩
    · cases hc : c.cmd <;> simp [hc] at hcmd; exact ⟨_, rfl⟩
    · rw [hrec_bob]
      cases hrf : recordOfFileListKg bobFiles
          (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob) with
      | none => simp [hrf] at hrec
      | some rec_ =>
        simp only [hrf, Bool.not_eq_true', decide_eq_false_iff_not] at hrec
        exact ⟨rec_, rfl, hrec⟩
  | false =>
    apply decide_eq_false
    intro ⟨hpb, ⟨peer, hcmd⟩, hhead, rec_, hrec_eq, hnot_elig⟩
    rw [hrec_bob] at hrec_eq
    unfold checkPreKeyNoMatchKg at hchk
    simp [hpb, hcmd, hhead, hrec_eq, hnot_elig] at hchk

@[expose] def nextSentKg (sent : List HwBytes) (cmd : Cmd) (code : Nat) (out : HwBytes) :
    List HwBytes :=
  sent ++ (match code, cmd with | 0, .send _ => (sentBodyKg out).toList | _, _ => [])

@[expose] def nextBobOffKg (ks : KeygenSetup) (bobFiles : FileListKg) (bobOff : Bool)
    (c : CliCallKg) (code : Nat) : Bool :=
  bobOff || (decide (code = 0) && checkPreKeyNoMatchKg ks bobFiles c)

theorem after_alice_mkTurnKg {ks : KeygenSetup} {aliceFiles bobFiles outFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {c : CliCallKg} {code : Nat} {out : HwBytes}
    (hne : ks.alice ≠ ks.bob)
    (hp : c.party = ks.alice)
    (hout : outFiles.all (fun x => isCliFilePathKg x.1) = true) :
    (mkTurnKg ks aliceFiles bobFiles sent bobOff).after ks c code out (filesOf outFiles) =
      mkTurnKg ks (scrubListKg outFiles) bobFiles (nextSentKg sent c.cmd code out) bobOff := by
  have hnm : ¬ (code = 0 ∧ PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c) := by
    rintro ⟨_, hbob, _⟩
    exact hne (hp.symm.trans hbob)
  have hbo : (bobOff ||
      decide (code = 0 ∧ PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c)) =
      bobOff := by
    rw [decide_eq_false hnm, Bool.or_false]
  unfold CliTurnKg.after
  change CliTurnKg.mk _ _
    (bobOff ||
      decide (code = 0 ∧ PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c)) = _
  rw [hbo, scrubDir_filesOf_eq hout]
  simp only [hp]
  refine cliTurnKg_mk_eq (funext fun q => ?_) rfl rfl
  unfold mkTurnKg
  by_cases hqa : q = ks.alice <;> simp [hqa]

theorem after_bob_mkTurnKg {ks : KeygenSetup} {aliceFiles bobFiles outFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {c : CliCallKg} {code : Nat} {out : HwBytes}
    (hne : ks.alice ≠ ks.bob)
    (hp : c.party = ks.bob)
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hout : outFiles.all (fun x => isCliFilePathKg x.1) = true) :
    (mkTurnKg ks aliceFiles bobFiles sent bobOff).after ks c code out (filesOf outFiles) =
      mkTurnKg ks aliceFiles (scrubListKg outFiles) (nextSentKg sent c.cmd code out)
        (nextBobOffKg ks bobFiles bobOff c code) := by
  have hdec_and :
      decide (code = 0 ∧ PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c) =
        (decide (code = 0) &&
          decide (PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c)) := by
    by_cases h1 : code = 0 <;>
      by_cases h2 : PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c <;>
      simp [h1, h2]
  have hbo :
      (bobOff ||
        decide (code = 0 ∧ PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c)) =
      nextBobOffKg ks bobFiles bobOff c code := by
    unfold nextBobOffKg
    rw [hdec_and, decide_preKeyNoMatchKg_eq hne ha hb]
  unfold CliTurnKg.after
  change CliTurnKg.mk _ _
    (bobOff ||
      decide (code = 0 ∧ PreKeyNoMatchKg ks (mkTurnKg ks aliceFiles bobFiles sent bobOff) c)) = _
  rw [hbo, scrubDir_filesOf_eq hout]
  simp only [hp]
  refine cliTurnKg_mk_eq (funext fun q => ?_) rfl rfl
  unfold mkTurnKg
  by_cases hqa : q = ks.alice
  · subst hqa; simp [hne]
  · simp only [hqa, ↓reduceIte]
    by_cases hqb : q = ks.bob
    · simp only [hqb, ↓reduceIte]
    · simp only [hqb, ↓reduceIte]

theorem clearSession_alice_mkTurnKg {ks : KeygenSetup} {aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool}
    (hne : ks.alice ≠ ks.bob)
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true) :
    (mkTurnKg ks aliceFiles bobFiles sent bobOff).clearSession ks ks.alice =
      mkTurnKg ks
        (clearSessionList (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.alice) aliceFiles)
        bobFiles sent bobOff := by
  unfold CliTurnKg.clearSession
  have hbo : (bobOff && !decide (ks.alice = ks.bob)) = bobOff := by
    rw [decide_eq_false hne]; simp
  change CliTurnKg.mk _ _ (bobOff && !decide (ks.alice = ks.bob)) = _
  rw [hbo]
  refine cliTurnKg_mk_eq (funext fun q => ?_) rfl rfl
  unfold mkTurnKg
  by_cases hqa : q = ks.alice
  · subst hqa
    simp only [↓reduceIte]
    rw [← sessionPathOfPairFast_eq]
    exact clearSession_filesOf_eq ha
  · simp [hqa]

theorem clearSession_bob_mkTurnKg {ks : KeygenSetup} {aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool}
    (hne : ks.alice ≠ ks.bob)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true) :
    (mkTurnKg ks aliceFiles bobFiles sent bobOff).clearSession ks ks.bob =
      mkTurnKg ks aliceFiles
        (clearSessionList (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob) bobFiles)
        sent false := by
  unfold CliTurnKg.clearSession
  have hbo : (bobOff && !decide (ks.bob = ks.bob)) = false := by simp
  change CliTurnKg.mk _ _ (bobOff && !decide (ks.bob = ks.bob)) = _
  rw [hbo]
  refine cliTurnKg_mk_eq (funext fun q => ?_) rfl rfl
  unfold mkTurnKg
  by_cases hqa : q = ks.alice
  · subst hqa; simp [hne]
  · by_cases hqb : q = ks.bob
    · subst hqb
      simp only [hqa, ↓reduceIte]
      rw [← sessionPathOfPairFast_eq]
      exact clearSession_filesOf_eq hb
    · simp [hqa, hqb]

/-- Kernel-reducible counterpart of `runInputKg` replacing `filesOf` with `evalFileListKg`. -/
@[expose] def runInputFastKg (c : CliCallKg) : HwBytes :=
  match c.cmd with
  | .init _ _ => ((parseBundleFiles (evalFileListKg c.bundle)).map bundleBlob).getD []
  | _ => c.stdin

/-- Kernel-reducible counterpart of `runEventOfKg`. -/
@[expose] def runEventOfFastKg (c : CliCallKg) (exit : Option (Nat × HwBytes)) : RunEvent :=
  { party := c.party, cmd := c.cmd, input := runInputFastKg c, coins := c.coins, exit }

theorem runInputKg_eq_fast {c : CliCallKg}
    (hb : c.bundle.all (fun x => isCliFilePathKg x.1) = true) :
    runInputKg c = runInputFastKg c := by
  unfold runInputKg runInputFastKg
  cases c.cmd with
  | init _ _ =>
    have hfn : filesOf c.bundle = evalFileListKg c.bundle :=
      funext (filesOf_eq_evalFileListKg hb)
    rw [hfn]
  | _ => rfl

theorem runEventOfKg_eq_fast {c : CliCallKg}
    (hb : c.bundle.all (fun x => isCliFilePathKg x.1) = true)
    (exit : Option (Nat × HwBytes)) :
    runEventOfKg c exit = runEventOfFastKg c exit := by
  unfold runEventOfKg runEventOfFastKg
  rw [runInputKg_eq_fast hb]

/-! ## 7. Individual `CliTracesKeygen` Step Combinators -/

/-- Single Alice `CliTracesKeygen` step (with optional preceding session-record `leaks`). -/
theorem step_alice_run
    {elf : ElfImage} {ks : KeygenSetup} {kgFilesB aliceFiles bobFiles outFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {leaks evs : List CliEventKg}
    {c : CliCallKg} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {inp : Inputs} {code : Nat} {out : HwBytes}
    (hne : ks.alice ≠ ks.bob)
    (hp : c.party = ks.alice)
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hout : outFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hLeaks : checkSessionLeaksKg ks aliceFiles bobFiles leaks = true)
    (hVal : checkValidCallKg ks kgFilesB aliceFiles bobFiles sent bobOff c kpkChoice opkChoice = true)
    (hInp : checkInputsForKg c aliceFiles inp = true)
    (hRun : cliRun elf inp = some (.exited code out (filesOf outFiles)))
    (hTail : CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB)
      (mkTurnKg ks (scrubListKg outFiles) bobFiles (nextSentKg sent c.cmd code out) bobOff) evs) :
    CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB) (mkTurnKg ks aliceFiles bobFiles sent bobOff)
      (leaks ++ .run (runEventOfFastKg c (some (code, out))) :: evs) := by
  rw [← runEventOfKg_eq_fast (checkValidCallKg_bundle_paths hVal)]
  have hInp' : InputsForKg c ((mkTurnKg ks aliceFiles bobFiles sent bobOff).dirs c.party) inp := by
    rw [mkTurnKg_dirs_eq]; simp [hp]; exact inputsForKg_of_check hInp
  refine CliTracesKeygen.step
    (leaksFromKeygen_of_session_check ha hb hLeaks)
    (validCallKeygen_of_check ha hb hVal)
    hInp' hRun ?_
  rw [after_alice_mkTurnKg hne hp hout]
  exact hTail

/-- Single Bob `CliTracesKeygen` step (with optional preceding session-record `leaks`). -/
theorem step_bob_run
    {elf : ElfImage} {ks : KeygenSetup} {kgFilesB aliceFiles bobFiles outFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {leaks evs : List CliEventKg}
    {c : CliCallKg} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {inp : Inputs} {code : Nat} {out : HwBytes}
    (hne : ks.alice ≠ ks.bob)
    (hp : c.party = ks.bob)
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hout : outFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hLeaks : checkSessionLeaksKg ks aliceFiles bobFiles leaks = true)
    (hVal : checkValidCallKg ks kgFilesB aliceFiles bobFiles sent bobOff c kpkChoice opkChoice = true)
    (hInp : checkInputsForKg c bobFiles inp = true)
    (hRun : cliRun elf inp = some (.exited code out (filesOf outFiles)))
    (hTail : CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB)
      (mkTurnKg ks aliceFiles (scrubListKg outFiles) (nextSentKg sent c.cmd code out)
        (nextBobOffKg ks bobFiles bobOff c code)) evs) :
    CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB) (mkTurnKg ks aliceFiles bobFiles sent bobOff)
      (leaks ++ .run (runEventOfFastKg c (some (code, out))) :: evs) := by
  rw [← runEventOfKg_eq_fast (checkValidCallKg_bundle_paths hVal)]
  have hba : (ks.bob == ks.alice) = false := beq_eq_false_iff_ne.mpr hne.symm
  have hInp' : InputsForKg c ((mkTurnKg ks aliceFiles bobFiles sent bobOff).dirs c.party) inp := by
    rw [mkTurnKg_dirs_eq]; simp [hp, hba]; exact inputsForKg_of_check hInp
  refine CliTracesKeygen.step
    (leaksFromKeygen_of_session_check ha hb hLeaks)
    (validCallKeygen_of_check ha hb hVal)
    hInp' hRun ?_
  rw [after_bob_mkTurnKg hne hp ha hb hout]
  exact hTail

/-- Single `.clear ks.alice` step on `mkTurnKg`. -/
theorem step_clear_alice
    {elf : ElfImage} {ks : KeygenSetup} {kgFilesB aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {evs : List CliEventKg}
    (hne : ks.alice ≠ ks.bob)
    (ha : aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hTail : CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB)
      (mkTurnKg ks
        (clearSessionList (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.alice) aliceFiles)
        bobFiles sent bobOff) evs) :
    CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB) (mkTurnKg ks aliceFiles bobFiles sent bobOff)
      (.clear ks.alice :: evs) := by
  refine CliTracesKeygen.clear ks.alice ?_
  rw [clearSession_alice_mkTurnKg hne ha]
  exact hTail

/-- Single `.clear ks.bob` step on `mkTurnKg`. -/
theorem step_clear_bob
    {elf : ElfImage} {ks : KeygenSetup} {kgFilesB aliceFiles bobFiles : FileListKg}
    {sent : List HwBytes} {bobOff : Bool} {evs : List CliEventKg}
    (hne : ks.alice ≠ ks.bob)
    (hb : bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hTail : CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB)
      (mkTurnKg ks aliceFiles
        (clearSessionList (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob) bobFiles)
        sent false) evs) :
    CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB) (mkTurnKg ks aliceFiles bobFiles sent bobOff)
      (.clear ks.bob :: evs) := by
  refine CliTracesKeygen.clear ks.bob ?_
  rw [clearSession_bob_mkTurnKg hne hb]
  exact hTail

/-! ## 8. Generic List-Stepped Trace & Reachability Driver (`TurnStateKg`, `TraceStepKg`) -/

/-- Concrete inter-call state tracked by the list-stepped driver. -/
structure TurnStateKg where
  aliceFiles : FileListKg
  bobFiles : FileListKg
  sent : List HwBytes
  bobOff : Bool

@[expose] def TurnStateKg.toTurn (ks : KeygenSetup) (st : TurnStateKg) : CliTurnKg :=
  mkTurnKg ks st.aliceFiles st.bobFiles st.sent st.bobOff

/-- Initial `TurnStateKg` computed directly from raw `keygen` outputs via `scrubListKg` and
`pinPeerIdentityList`. -/
@[expose] def initTurnStateKg (ks : KeygenSetup) (kgFilesA kgFilesB : FileListKg) : TurnStateKg where
  aliceFiles := pinPeerIdentityList ks.bobAddr.name (scrubListKg kgFilesB) (scrubListKg kgFilesA)
  bobFiles := pinPeerIdentityList ks.aliceAddr.name (scrubListKg kgFilesA) (scrubListKg kgFilesB)
  sent := []
  bobOff := false

/-- One step in a concrete post-boot CLI execution script. -/
inductive TraceStepKg where
  | clearAlice
  | clearBob
  | run (leaks : List CliEventKg) (c : CliCallKg)
      (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat)
      (inp : Inputs) (code : Nat) (out : HwBytes) (outFiles : FileListKg)

/-- Pure state transition of `TurnStateKg` on one `TraceStepKg`. -/
@[expose] def stepTurnStateKg (ks : KeygenSetup) (st : TurnStateKg) : TraceStepKg → TurnStateKg
  | .clearAlice =>
    { st with
      aliceFiles := clearSessionList
        (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.alice) st.aliceFiles }
  | .clearBob =>
    { st with
      bobFiles := clearSessionList
        (sessionPathOfPairFast ks.alice ks.aliceAddr ks.bobAddr ks.bob) st.bobFiles
      bobOff := false }
  | .run _ c _ _ _ code out outFiles =>
    if c.party == ks.alice then
      { st with
        aliceFiles := scrubListKg outFiles
        sent := nextSentKg st.sent c.cmd code out }
    else
      { st with
        bobFiles := scrubListKg outFiles
        sent := nextSentKg st.sent c.cmd code out
        bobOff := nextBobOffKg ks st.bobFiles st.bobOff c code }

/-- Multi-step state transition of `TurnStateKg`. -/
@[expose] def runTurnStatesKg (ks : KeygenSetup) (st : TurnStateKg) (steps : List TraceStepKg) :
    TurnStateKg :=
  steps.foldl (stepTurnStateKg ks) st

/-- Computable validation of a sequence of `TraceStepKg`s (leaks, `ValidCallKeygen`, `InputsForKg`,
and output `isCliFilePathKg` paths at every step). -/
@[expose] def checkTraceStepsKg (ks : KeygenSetup) (kgFilesB : FileListKg) :
    TurnStateKg → List TraceStepKg → Bool
  | _, [] => true
  | st, s :: rest =>
    let okStep := match s with
      | .clearAlice => true
      | .clearBob => true
      | .run leaks c kpkChoice opkChoice inp _ _ outFiles =>
        let dirFiles := if c.party == ks.alice then st.aliceFiles else st.bobFiles
        (c.party == ks.alice || c.party == ks.bob) &&
        checkSessionLeaksKg ks st.aliceFiles st.bobFiles leaks &&
        checkValidCallKg ks kgFilesB st.aliceFiles st.bobFiles st.sent st.bobOff c
          kpkChoice opkChoice &&
        checkInputsForKg c dirFiles inp &&
        outFiles.all (fun x => isCliFilePathKg x.1)
    okStep && checkTraceStepsKg ks kgFilesB (stepTurnStateKg ks st s) rest

/-- Events emitted by `steps` (using kernel-fast `runEventOfFastKg`). -/
@[expose] def eventsOfTraceStepsFastKg (ks : KeygenSetup) : List TraceStepKg → List CliEventKg
  | [] => []
  | .clearAlice :: rest => .clear ks.alice :: eventsOfTraceStepsFastKg ks rest
  | .clearBob :: rest => .clear ks.bob :: eventsOfTraceStepsFastKg ks rest
  | .run leaks c _ _ _ code out _ :: rest =>
    leaks ++ .run (runEventOfFastKg c (some (code, out))) :: eventsOfTraceStepsFastKg ks rest

/-- Conjunction of `cliRun elf` execution hypotheses for every `.run` step in `steps`. -/
@[expose] def StepsRunKg (elf : ElfImage) : List TraceStepKg → Prop
  | [] => True
  | .clearAlice :: rest => StepsRunKg elf rest
  | .clearBob :: rest => StepsRunKg elf rest
  | .run _ _ _ _ inp code out outFiles :: rest =>
    cliRun elf inp = some (.exited code out (filesOf outFiles)) ∧ StepsRunKg elf rest

/-- `cliRunElf`-typed alias of `StepsRunKg` (definitionally identical). -/
abbrev StepsRunElfKg (elf : ElfImage) (_addrs : CliElfAddrs) := StepsRunKg elf

/-- Builds `CliTracesKeygen` across an arbitrary sequence `steps` (with continuation `htail`,
allowing multi-chunk chaining on long traces such as 25-call witnesses). -/
theorem cliTracesKeygen_of_steps
    {elf : ElfImage} {ks : KeygenSetup} {kgFilesB : FileListKg}
    {st : TurnStateKg} {steps : List TraceStepKg} {tailEvs : List CliEventKg}
    (hne : ks.alice ≠ ks.bob)
    (ha : st.aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : st.bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hchk : checkTraceStepsKg ks kgFilesB st steps = true)
    (hruns : StepsRunKg elf steps)
    (htail : CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB) ((runTurnStatesKg ks st steps).toTurn ks) tailEvs) :
    CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks
      (filesOf kgFilesB) (st.toTurn ks)
      (eventsOfTraceStepsFastKg ks steps ++ tailEvs) := by
  induction steps generalizing st with
  | nil => exact htail
  | cons s rest ih =>
    cases s with
    | clearAlice =>
      simp only [checkTraceStepsKg, Bool.true_and] at hchk
      simp only [eventsOfTraceStepsFastKg, List.cons_append]
      refine step_clear_alice hne ha ?_
      exact ih (st := stepTurnStateKg ks st .clearAlice) (clearSessionList_paths ha) hb hchk hruns htail
    | clearBob =>
      simp only [checkTraceStepsKg, Bool.true_and] at hchk
      simp only [eventsOfTraceStepsFastKg, List.cons_append]
      refine step_clear_bob hne hb ?_
      exact ih (st := stepTurnStateKg ks st .clearBob) ha (clearSessionList_paths hb) hchk hruns htail
    | run leaks c kpkChoice opkChoice inp code out outFiles =>
      simp only [checkTraceStepsKg, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨hparty, hleaks⟩, hval⟩, hinp⟩, hout⟩, hrest⟩ := hchk
      obtain ⟨hrun, hrunsRest⟩ := hruns
      simp only [eventsOfTraceStepsFastKg, List.append_assoc, List.cons_append]
      by_cases hpa : c.party = ks.alice
      · have hpaB : (c.party == ks.alice) = true := beq_iff_eq.mpr hpa
        simp only [hpaB, ↓reduceIte] at hinp hrest htail
        refine step_alice_run hne hpa ha hb hout hleaks hval hinp hrun ?_
        have ih' := ih (st := stepTurnStateKg ks st
          (.run leaks c kpkChoice opkChoice inp code out outFiles))
        simp only [runTurnStatesKg, List.foldl_cons, stepTurnStateKg, hpaB, ↓reduceIte,
          TurnStateKg.toTurn] at ih' hrest htail
        exact ih' (scrubListKg_paths hout) hb hrest hrunsRest htail
      · have hpaB : (c.party == ks.alice) = false := beq_eq_false_iff_ne.mpr hpa
        have hpb : c.party = ks.bob := by
          rcases Bool.or_eq_true_iff.mp hparty with h1 | h2
          · exact absurd (beq_iff_eq.mp h1) hpa
          · exact beq_iff_eq.mp h2
        simp only [hpaB, Bool.false_eq_true, ↓reduceIte] at hinp hrest htail
        refine step_bob_run hne hpb ha hb hout hleaks hval hinp hrun ?_
        have ih' := ih (st := stepTurnStateKg ks st
          (.run leaks c kpkChoice opkChoice inp code out outFiles))
        simp only [runTurnStatesKg, List.foldl_cons, stepTurnStateKg, hpaB, Bool.false_eq_true,
          ↓reduceIte, TurnStateKg.toTurn] at ih' hrest htail
        exact ih' ha (scrubListKg_paths hout) hrest hrunsRest htail

/-- Builds `CliReachableKeygen` across an arbitrary sequence `steps`. -/
theorem cliReachableKeygen_of_steps
    {elf : ElfImage} {ks : KeygenSetup} {kgFilesB : FileListKg}
    {t0 : CliTurnKg} {st : TurnStateKg} {steps : List TraceStepKg}
    (hne : ks.alice ≠ ks.bob)
    (ha : st.aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : st.bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hreach0 : CliReachableKeygen (elfRelKg elf) ks (filesOf kgFilesB) t0 (st.toTurn ks))
    (hchk : checkTraceStepsKg ks kgFilesB st steps = true)
    (hruns : StepsRunKg elf steps) :
    CliReachableKeygen (elfRelKg elf) ks (filesOf kgFilesB) t0
      ((runTurnStatesKg ks st steps).toTurn ks) := by
  induction steps generalizing st with
  | nil => exact hreach0
  | cons s rest ih =>
    cases s with
    | clearAlice =>
      simp only [checkTraceStepsKg, Bool.true_and] at hchk
      have hr1 : CliReachableKeygen (elfRelKg elf) ks (filesOf kgFilesB) t0
          ((stepTurnStateKg ks st .clearAlice).toTurn ks) := by
        have h := CliReachableKeygen.clear ks.alice hreach0
        simpa [TurnStateKg.toTurn, stepTurnStateKg, clearSession_alice_mkTurnKg hne ha] using h
      exact ih (clearSessionList_paths ha) hb hr1 hchk hruns
    | clearBob =>
      simp only [checkTraceStepsKg, Bool.true_and] at hchk
      have hr1 : CliReachableKeygen (elfRelKg elf) ks (filesOf kgFilesB) t0
          ((stepTurnStateKg ks st .clearBob).toTurn ks) := by
        have h := CliReachableKeygen.clear ks.bob hreach0
        simpa [TurnStateKg.toTurn, stepTurnStateKg, clearSession_bob_mkTurnKg hne hb] using h
      exact ih ha (clearSessionList_paths hb) hr1 hchk hruns
    | run leaks c kpkChoice opkChoice inp code out outFiles =>
      simp only [checkTraceStepsKg, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨hparty, _⟩, hval⟩, hinp⟩, hout⟩, hrest⟩ := hchk
      obtain ⟨hrun, hrunsRest⟩ := hruns
      by_cases hpa : c.party = ks.alice
      · have hpaB : (c.party == ks.alice) = true := beq_iff_eq.mpr hpa
        simp only [hpaB, ↓reduceIte] at hinp
        have hInp' : InputsForKg c ((st.toTurn ks).dirs c.party) inp := by
          unfold TurnStateKg.toTurn
          rw [mkTurnKg_dirs_eq]; simp [hpa]; exact inputsForKg_of_check hinp
        have hr1 : CliReachableKeygen (elfRelKg elf) ks (filesOf kgFilesB) t0
            ((stepTurnStateKg ks st
              (.run leaks c kpkChoice opkChoice inp code out outFiles)).toTurn ks) := by
          have h := CliReachableKeygen.step hreach0 (validCallKeygen_of_check ha hb hval) hInp' hrun
          simpa [TurnStateKg.toTurn, stepTurnStateKg, hpaB,
            after_alice_mkTurnKg hne hpa hout] using h
        have ha' : (stepTurnStateKg ks st
            (.run leaks c kpkChoice opkChoice inp code out outFiles)).aliceFiles.all
              (fun x => isCliFilePathKg x.1) = true := by
          simpa [stepTurnStateKg, hpaB] using scrubListKg_paths hout
        have hb' : (stepTurnStateKg ks st
            (.run leaks c kpkChoice opkChoice inp code out outFiles)).bobFiles.all
              (fun x => isCliFilePathKg x.1) = true := by
          simpa [stepTurnStateKg, hpaB] using hb
        exact ih ha' hb' hr1 hrest hrunsRest
      · have hpaB : (c.party == ks.alice) = false := beq_eq_false_iff_ne.mpr hpa
        have hpb : c.party = ks.bob := by
          rcases Bool.or_eq_true_iff.mp hparty with h1 | h2
          · exact absurd (beq_iff_eq.mp h1) hpa
          · exact beq_iff_eq.mp h2
        have hba : (ks.bob == ks.alice) = false := beq_eq_false_iff_ne.mpr hne.symm
        simp only [hpaB, Bool.false_eq_true, ↓reduceIte] at hinp
        have hInp' : InputsForKg c ((st.toTurn ks).dirs c.party) inp := by
          unfold TurnStateKg.toTurn
          rw [mkTurnKg_dirs_eq]; simp [hpb, hba]; exact inputsForKg_of_check hinp
        have hr1 : CliReachableKeygen (elfRelKg elf) ks (filesOf kgFilesB) t0
            ((stepTurnStateKg ks st
              (.run leaks c kpkChoice opkChoice inp code out outFiles)).toTurn ks) := by
          have h := CliReachableKeygen.step hreach0 (validCallKeygen_of_check ha hb hval) hInp' hrun
          simpa [TurnStateKg.toTurn, stepTurnStateKg, hpaB,
            after_bob_mkTurnKg hne hpb ha hb hout] using h
        have ha' : (stepTurnStateKg ks st
            (.run leaks c kpkChoice opkChoice inp code out outFiles)).aliceFiles.all
              (fun x => isCliFilePathKg x.1) = true := by
          simpa [stepTurnStateKg, hpaB] using ha
        have hb' : (stepTurnStateKg ks st
            (.run leaks c kpkChoice opkChoice inp code out outFiles)).bobFiles.all
              (fun x => isCliFilePathKg x.1) = true := by
          simpa [stepTurnStateKg, hpaB] using scrubListKg_paths hout
        exact ih ha' hb' hr1 hrest hrunsRest

/-! ## 9. Turnkey `ImplHalf` Assembly Wrappers (General, List-Stepped, 2-Call, 3-Call) -/

/-- Packages `KeygenSetupWF`, `KeygenBoot` runs (`CallK0`, `CallK1`), `CliTracesKeygen`, and
`InvertsGuardedKeygen` into `(cliCompShapeKeygen elf).ImplHalf (KeygenFitsPinned ...)`. -/
theorem impl_half_keygen_of_trace
    {elf : ElfImage} {ks : KeygenSetup} {evs : List CliEventKg}
    {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    (hwf : KeygenSetupWF ks)
    (hinA : KeygenInputsFor ks.aliceAddr ks.nA ks.coinsA inA)
    (hinB : KeygenInputsFor ks.bobAddr ks.nB ks.coinsB inB)
    (hRunA : cliRun elf inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRun elf inB = some (.exited 0 [] (filesOf kgFilesB)))
    (htr : CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair ks (filesOf kgFilesB)
      (CliTurnKg.init (keygenBoot_of_runs hinA hinB hRunA hRunB).initDirs) evs)
    (hinv : ∀ interp : ExternInterpretation,
      InvertsGuardedKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks evs) :
    (cliCompShapeKeygen elf).ImplHalf
      (KeygenFitsPinned ks (filesOf kgFilesA) (filesOf kgFilesB) elf) elf evs := by
  obtain ⟨interp, hc, hreal⟩ := real_prims_admissible_keygen_witness
  let kb := keygenBoot_of_runs hinA hinB hRunA hRunB
  let r : KeygenWitnessRec elf := ⟨ks, kb⟩
  exact ⟨interp, r, ⟨hwf, rfl, rfl, rfl, hc, hreal⟩, ⟨hc, hreal⟩, rfl, htr, hinv interp⟩

/-- Computable boot-file and identity-path check for `impl_half_keygen_of_steps`. -/
@[expose] def checkBootKg (ks : KeygenSetup) (inA inB : Inputs)
    (kgFilesA kgFilesB : FileListKg) : Bool :=
  checkKeygenInputsFor ks.aliceAddr ks.nA ks.coinsA inA &&
  checkKeygenInputsFor ks.bobAddr ks.nB ks.coinsB inB &&
  kgFilesA.all (fun x => isCliFilePathKg x.1) &&
  kgFilesB.all (fun x => isCliFilePathKg x.1) &&
  isCliFilePathKg (identityFile ks.bobAddr.name) &&
  isCliFilePathKg (identityFile ks.aliceAddr.name)

/-- Turnkey list-stepped `ImplHalf` builder handling ANY trace of `.run` (with leaks, `exit=0/1`,
`nB=0/1`) and `.clear` steps directly from `CallK0`, `CallK1`, and `StepsRunKg`. -/
theorem impl_half_keygen_of_steps
    {elf : ElfImage} {ks : KeygenSetup} {evs : List CliEventKg}
    {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {steps : List TraceStepKg}
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hsteps : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB) steps = true)
    (hEvs : eventsOfTraceStepsFastKg ks steps = evs)
    (hNoInv : evs.all isNotInvertEventKg = true)
    (hRunA : cliRun elf inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRun elf inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRuns : StepsRunKg elf steps) :
    (cliCompShapeKeygen elf).ImplHalf
      (KeygenFitsPinned ks (filesOf kgFilesA) (filesOf kgFilesB) elf) elf evs := by
  unfold checkBootKg at hboot
  simp only [Bool.and_eq_true] at hboot
  obtain ⟨⟨⟨⟨⟨hinA, hinB⟩, hpa⟩, hpb⟩, hidB⟩, hidA⟩ := hboot
  have hinA' := keygenInputsFor_of_check hinA
  have hinB' := keygenInputsFor_of_check hinB
  refine impl_half_keygen_of_trace hwf hinA' hinB' hRunA hRunB ?_
    (fun _ => invertsGuardedKeygen_of_noInverts hNoInv)
  rw [initTurnKg_eq_pinList (kb := keygenBoot_of_runs hinA' hinB' hRunA hRunB)
    rfl rfl hpa hpb hidB hidA, ← hEvs]
  have htr := cliTracesKeygen_of_steps
    (st := initTurnStateKg ks kgFilesA kgFilesB) (tailEvs := [])
    hwf.1
    (pinPeerIdentityList_paths (scrubListKg_paths hpa) hidB)
    (pinPeerIdentityList_paths (scrubListKg_paths hpb) hidA)
    hsteps hRuns (CliTracesKeygen.done _)
  simpa [List.append_nil, initTurnStateKg, TurnStateKg.toTurn] using htr

/-- Turnkey 2-call (`init` + `send`, e.g. `Syn01`, `Syn02`, `Nat02`, `Nat18`, `Nat19`, `Nat25`,
`Nat31`) `ImplHalf` builder. -/
theorem impl_half_keygen_of_2_calls
    {elf : ElfImage} {ks : KeygenSetup} {evs : List CliEventKg}
    {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {c0 c1 : CliCallKg} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {inp0 inp1 : Inputs} {out1 : HwBytes} {files0 files1 : FileListKg}
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hsteps : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB)
      [.run [] c0 kpkChoice opkChoice inp0 0 [] files0,
       .run [] c1 (.inl ()) none inp1 0 out1 files1] = true)
    (hEvs : [.run (runEventOfFastKg c0 (some (0, []))),
             .run (runEventOfFastKg c1 (some (0, out1)))] = evs)
    (hRunA : cliRun elf inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRun elf inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRun0 : cliRun elf inp0 = some (.exited 0 [] (filesOf files0)))
    (hRun1 : cliRun elf inp1 = some (.exited 0 out1 (filesOf files1))) :
    (cliCompShapeKeygen elf).ImplHalf
      (KeygenFitsPinned ks (filesOf kgFilesA) (filesOf kgFilesB) elf) elf evs := by
  have hNoInv : evs.all isNotInvertEventKg = true := by
    rw [← hEvs]; rfl
  exact impl_half_keygen_of_steps hwf hboot hsteps hEvs hNoInv hRunA hRunB ⟨hRun0, hRun1, trivial⟩

/-- Turnkey 3-call (`init` + `send` + `recv`, e.g. `VerifyMacSkip` pilot, `SmallSubgroup`,
`Syn07`, `Syn09`, `Syn10`, `Syn14`, `Nat03`, `Nat05`, `Nat08`) `ImplHalf` builder. -/
theorem impl_half_keygen_of_3_calls
    {elf : ElfImage} {ks : KeygenSetup} {evs : List CliEventKg}
    {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {c0 c1 c2 : CliCallKg} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {inp0 inp1 inp2 : Inputs} {out1 out2 : HwBytes} {code2 : Nat}
    {files0 files1 files2 : FileListKg}
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hsteps : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB)
      [.run [] c0 kpkChoice opkChoice inp0 0 [] files0,
       .run [] c1 (.inl ()) none inp1 0 out1 files1,
       .run [] c2 (.inl ()) none inp2 code2 out2 files2] = true)
    (hEvs : [.run (runEventOfFastKg c0 (some (0, []))),
             .run (runEventOfFastKg c1 (some (0, out1))),
             .run (runEventOfFastKg c2 (some (code2, out2)))] = evs)
    (hRunA : cliRun elf inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRun elf inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRun0 : cliRun elf inp0 = some (.exited 0 [] (filesOf files0)))
    (hRun1 : cliRun elf inp1 = some (.exited 0 out1 (filesOf files1)))
    (hRun2 : cliRun elf inp2 = some (.exited code2 out2 (filesOf files2))) :
    (cliCompShapeKeygen elf).ImplHalf
      (KeygenFitsPinned ks (filesOf kgFilesA) (filesOf kgFilesB) elf) elf evs := by
  have hNoInv : evs.all isNotInvertEventKg = true := by
    rw [← hEvs]; rfl
  exact impl_half_keygen_of_steps hwf hboot hsteps hEvs hNoInv hRunA hRunB
    ⟨hRun0, hRun1, hRun2, trivial⟩

/-! ## 10. Post-Boot Progress Refutation Wrappers (for `Bug17 PreAbortStdoutExfilCli`) -/

/-- `SIGABRT` with non-empty `stdout` matches no `Outcome` (`OutcomeMatchesProcess .aborted`
requires `out.stdout = []`). -/
theorem not_outcomeMatchesProcess_of_abort_stdout_ne_nil {out : ProcessOutcome}
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o out
  | .exited _ _ _, h => by dsimp only [OutcomeMatchesProcess] at h; rw [hsig] at h; cases h.1
  | .aborted, h => hstdout h.2.2.1

/-- Determinism of `ProcessExitsWith`: if `s0` exits with `out` and no `Outcome` matches `out`,
then `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_unmatched {elf : ElfImage} {i : Inputs} {s0 : Arm64.State}
    {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Arm64.Program.pureMem s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    cliRun elf i = none := by
  unfold cliRun
  split
  · next h =>
    obtain ⟨o, s0', hload', hruns⟩ := h
    rw [hload] at hload'
    injection hload' with hs0
    subst hs0
    obtain ⟨sf, hsteps, htermOut⟩ := hexit
    have haux : ∀ {s : Arm64.State} {tr : List Arm64.Effect},
        Arm64.StepReachesTrace Arm64.Program.pureMem (fun s' _ =>
          (∃ out', Arm64.Process.ProcessTerminatedOutcome s' out' ∧ OutcomeMatchesProcess o out' ∧ True) ∨
          (s'.status = .OutOfMemory ∧ False)) s tr →
        Arm64.Steps Arm64.Program.pureMem s sf → OutcomeMatchesProcess o out := by
      intro s tr hreach
      induction hreach with
      | @here s _ hdone =>
        intro hst
        rcases hdone with ⟨out', htermOut', hmatch, _⟩ | ⟨_, hfalse⟩
        · cases hst with
          | refl =>
            have hout_eq : out = out' := by
              rcases htermOut with ⟨c1, hs1, rfl⟩ | ⟨g1, hs1, rfl⟩ <;>
                rcases htermOut' with ⟨c2, hs2, rfl⟩ | ⟨g2, hs2, rfl⟩ <;>
                rw [hs1] at hs2 <;> cases hs2 <;> rfl
            exact hout_eq ▸ hmatch
          | step h1 _ =>
            have hrun : s.status = .Running := by cases h1 <;> assumption
            rcases htermOut' with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
              (change s.status = _ at hs; rw [hrun] at hs; cases hs)
        · exact False.elim hfalse
      | step hrun _ _ ih =>
        intro hst
        cases hst with
        | refl =>
          rcases htermOut with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
            (change sf.status = _ at hs; rw [hrun] at hs; cases hs)
        | step h1 hrest =>
          exact ih _ h1 hrest
    exact False.elim (hunmatched o (haux hruns hsteps))
  · rfl

private theorem runTurnStatesKg_paths {ks : KeygenSetup} {kgFilesB : FileListKg}
    {st : TurnStateKg} {steps : List TraceStepKg}
    (ha : st.aliceFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hb : st.bobFiles.all (fun x => isCliFilePathKg x.1) = true)
    (hchk : checkTraceStepsKg ks kgFilesB st steps = true) :
    (runTurnStatesKg ks st steps).aliceFiles.all (fun x => isCliFilePathKg x.1) = true ∧
    (runTurnStatesKg ks st steps).bobFiles.all (fun x => isCliFilePathKg x.1) = true := by
  induction steps generalizing st with
  | nil => exact ⟨ha, hb⟩
  | cons s rest ih =>
    cases s with
    | clearAlice =>
      simp only [checkTraceStepsKg, Bool.true_and] at hchk
      exact ih (clearSessionList_paths ha) hb hchk
    | clearBob =>
      simp only [checkTraceStepsKg, Bool.true_and] at hchk
      exact ih ha (clearSessionList_paths hb) hchk
    | run leaks c kpkChoice opkChoice inp code out outFiles =>
      simp only [checkTraceStepsKg, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hout⟩, hrest⟩ := hchk
      by_cases hpa : (c.party == ks.alice) = true
      · exact ih (by simpa [stepTurnStateKg, hpa] using scrubListKg_paths hout)
          (by simpa [stepTurnStateKg, hpa] using hb) hrest
      · have hpaF : (c.party == ks.alice) = false := Bool.eq_false_iff.mpr hpa
        exact ih (by simpa [stepTurnStateKg, hpaF] using ha)
          (by simpa [stepTurnStateKg, hpaF] using scrubListKg_paths hout) hrest

/-- Computable check that `cFail` / `inpFail` is a valid guarded CLI call at the turn reached after
executing `steps` from `initTurnStateKg ks kgFilesA kgFilesB`. -/
@[expose] def checkFailCallAfterStepsKg (ks : KeygenSetup) (kgFilesA kgFilesB : FileListKg)
    (steps : List TraceStepKg) (cFail : CliCallKg)
    (kpkChoiceFail : Sum Unit Nat) (opkChoiceFail : Option Nat) (inpFail : Inputs) : Bool :=
  let stF := runTurnStatesKg ks (initTurnStateKg ks kgFilesA kgFilesB) steps
  let dirFiles := if cFail.party == ks.alice then stF.aliceFiles else stF.bobFiles
  (cFail.party == ks.alice || cFail.party == ks.bob) &&
  checkValidCallKg ks kgFilesB stF.aliceFiles stF.bobFiles stF.sent stF.bobOff
    cFail kpkChoiceFail opkChoiceFail &&
  checkInputsForKg cFail dirFiles inpFail

/-- Shared post-boot progress contradiction on `CliElfProgressKeygen elf` (used for both
`¬ SignalSessionSecureKeygen bytes` and `¬ CompRefinesCliKeygenBinary bytes`). -/
theorem not_cliElfProgressKeygen_of_postboot_unmatched_after_steps
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    {ks : KeygenSetup} {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {steps : List TraceStepKg}
    {cFail : CliCallKg} {kpkChoiceFail : Sum Unit Nat} {opkChoiceFail : Option Nat}
    {inpFail : Inputs} {s0 : Arm64.State} {out : ProcessOutcome}
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hsteps : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB) steps = true)
    (hFail : checkFailCallAfterStepsKg ks kgFilesA kgFilesB steps
      cFail kpkChoiceFail opkChoiceFail inpFail = true)
    (hRunA : cliRunElf elf addrs inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRunElf elf addrs inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRuns : StepsRunKg elf steps)
    (hload : elf.loadState (cliProcessInputs inpFail) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs inpFail) :
    ¬ DY.Libsignal.Composed.Refinement.Keygen.CliElfProgressKeygen elf := by
  intro ⟨_, hpostProg⟩
  obtain ⟨interp, hc, hreal⟩ := real_prims_admissible_keygen_witness
  unfold checkBootKg at hboot
  simp only [Bool.and_eq_true] at hboot
  obtain ⟨⟨⟨⟨⟨hinA, hinB⟩, hpa⟩, hpb⟩, hidB⟩, hidA⟩ := hboot
  unfold checkFailCallAfterStepsKg at hFail
  dsimp only at hFail
  simp only [Bool.and_eq_true] at hFail
  obtain ⟨⟨hFailParty, hFailVal⟩, hFailInp⟩ := hFail
  have hinA' := keygenInputsFor_of_check hinA
  have hinB' := keygenInputsFor_of_check hinB
  let kb := keygenBoot_of_runs hinA' hinB' hRunA hRunB
  let st0 := initTurnStateKg ks kgFilesA kgFilesB
  let stF := runTurnStatesKg ks st0 steps
  have ha0 := pinPeerIdentityList_paths (peerFiles := scrubListKg kgFilesB) (scrubListKg_paths hpa) hidB
  have hb0 := pinPeerIdentityList_paths (peerFiles := scrubListKg kgFilesA) (scrubListKg_paths hpb) hidA
  have ⟨haF, hbF⟩ := runTurnStatesKg_paths ha0 hb0 hsteps
  have hInitEq : CliTurnKg.init kb.initDirs = st0.toTurn ks :=
    initTurnKg_eq_pinList (kb := kb) rfl rfl hpa hpb hidB hidA
  have hReach0 : CliReachableKeygen (elfRelKg elf) ks kb.rawDirB
      (CliTurnKg.init kb.initDirs) (st0.toTurn ks) := by
    rw [hInitEq]; exact CliReachableKeygen.init
  have hReachF : CliReachableKeygen (elfRelKg elf) ks kb.rawDirB
      (CliTurnKg.init kb.initDirs) (stF.toTurn ks) :=
    cliReachableKeygen_of_steps hwf.1 ha0 hb0 hReach0 hsteps hRuns
  have hValF : ValidCallKeygen ks kb.rawDirB (stF.toTurn ks) cFail :=
    validCallKeygen_of_check haF hbF hFailVal
  have hInpF : InputsForKg cFail ((stF.toTurn ks).dirs cFail.party) inpFail := by
    unfold TurnStateKg.toTurn
    rw [mkTurnKg_dirs_eq]
    by_cases hca : cFail.party = ks.alice
    · have hcaB : (cFail.party == ks.alice) = true := beq_iff_eq.mpr hca
      simp only [hcaB, ↓reduceIte] at hFailInp ⊢
      exact inputsForKg_of_check hFailInp
    · have hcaB : (cFail.party == ks.alice) = false := beq_eq_false_iff_ne.mpr hca
      have hcb : cFail.party = ks.bob := by
        rcases Bool.or_eq_true_iff.mp hFailParty with h1 | h2
        · exact absurd (beq_iff_eq.mp h1) hca
        · exact beq_iff_eq.mp h2
      have hcbB : (cFail.party == ks.bob) = true := beq_iff_eq.mpr hcb
      simp only [hcaB, hcbB, Bool.false_eq_true, ↓reduceIte] at hFailInp ⊢
      exact inputsForKg_of_check hFailInp
  rcases hpostProg interp hc hreal ks hwf kb (stF.toTurn ks) hReachF cFail inpFail hValF hInpF with
    hne | hst
  · exact hne (cliRun_eq_none_of_unmatched hload hexit hunmatched)
  · exact hNoStuck (cliReachesSampleNttStuck_imp_elf hres hst)

/-- Generic post-boot progress refutation of `SignalSessionSecureKeygen bytes`: after `KeygenBoot`
(`CallK0`, `CallK1`) and any valid prefix `steps`, a valid call `cFail` whose run `inpFail`
terminates in an unmatched `ProcessOutcome` (e.g. `SIGABRT` with non-empty `stdout`) while avoiding
`SampleNTT` divergence refutes `SignalSessionSecureKeygen bytes`. -/
theorem not_signalSessionSecureKeygen_of_postboot_unmatched_after_steps
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    {ks : KeygenSetup} {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {steps : List TraceStepKg}
    {cFail : CliCallKg} {kpkChoiceFail : Sum Unit Nat} {opkChoiceFail : Option Nat}
    {inpFail : Inputs} {s0 : Arm64.State} {out : ProcessOutcome}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hsteps : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB) steps = true)
    (hFail : checkFailCallAfterStepsKg ks kgFilesA kgFilesB steps
      cFail kpkChoiceFail opkChoiceFail inpFail = true)
    (hRunA : cliRunElf elf addrs inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRunElf elf addrs inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRuns : StepsRunKg elf steps)
    (hload : elf.loadState (cliProcessInputs inpFail) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs inpFail) :
    ¬ SignalSessionSecure bytes := by
  rintro ⟨_, elf', hparse', hprog, _⟩
  have helf : elf' = elf := Except.ok.inj (hparse'.symm.trans hparse)
  subst helf
  exact not_cliElfProgressKeygen_of_postboot_unmatched_after_steps
    hres hwf hboot hsteps hFail
    hRunA hRunB hRuns hload hexit hunmatched hNoStuck hprog

/-- Turnkey 1-init-then-unmatched-call refutation of `SignalSessionSecureKeygen bytes` (for
`Bug17 PreAbortStdoutExfilCli`: `CallK0`, `CallK1`, `Call0` `init`, then failing `Call1` `send`
with `SIGABRT` + non-empty `stdout`). -/
theorem not_signalSessionSecureKeygen_of_postboot_unmatched
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    {ks : KeygenSetup} {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {c0 c1 : CliCallKg} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {inp0 inp1 : Inputs} {files0 : FileListKg}
    {s0 : Arm64.State} {out : ProcessOutcome}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hstep0 : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB)
      [.run [] c0 kpkChoice opkChoice inp0 0 [] files0] = true)
    (hFail : checkFailCallAfterStepsKg ks kgFilesA kgFilesB
      [.run [] c0 kpkChoice opkChoice inp0 0 [] files0] c1 (.inl ()) none inp1 = true)
    (hRunA : cliRunElf elf addrs inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRunElf elf addrs inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRun0 : cliRunElf elf addrs inp0 = some (.exited 0 [] (filesOf files0)))
    (hload : elf.loadState (cliProcessInputs inp1) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs inp1) :
    ¬ SignalSessionSecure bytes :=
  not_signalSessionSecureKeygen_of_postboot_unmatched_after_steps
    hparse hres hwf hboot hstep0 hFail
    hRunA hRunB ⟨hRun0, trivial⟩ hload hexit hunmatched hNoStuck

/-- Companion post-boot progress refutation of `CompRefinesCliKeygenBinary bytes`. -/
theorem not_compRefinesCliKeygenBinary_of_postboot_unmatched
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    {ks : KeygenSetup} {inA inB : Inputs} {kgFilesA kgFilesB : FileListKg}
    {c0 c1 : CliCallKg} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {inp0 inp1 : Inputs} {files0 : FileListKg}
    {s0 : Arm64.State} {out : ProcessOutcome}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (hwf : KeygenSetupWF ks)
    (hboot : checkBootKg ks inA inB kgFilesA kgFilesB = true)
    (hstep0 : checkTraceStepsKg ks kgFilesB (initTurnStateKg ks kgFilesA kgFilesB)
      [.run [] c0 kpkChoice opkChoice inp0 0 [] files0] = true)
    (hFail : checkFailCallAfterStepsKg ks kgFilesA kgFilesB
      [.run [] c0 kpkChoice opkChoice inp0 0 [] files0] c1 (.inl ()) none inp1 = true)
    (hRunA : cliRunElf elf addrs inA = some (.exited 0 [] (filesOf kgFilesA)))
    (hRunB : cliRunElf elf addrs inB = some (.exited 0 [] (filesOf kgFilesB)))
    (hRun0 : cliRunElf elf addrs inp0 = some (.exited 0 [] (filesOf files0)))
    (hload : elf.loadState (cliProcessInputs inp1) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs inp1) :
    ¬ CompRefinesCliKeygenBinary bytes := by
  rintro ⟨_, elf', hparse', hprog, _⟩
  have helf : elf' = elf := Except.ok.inj (hparse'.symm.trans hparse)
  subst helf
  exact not_cliElfProgressKeygen_of_postboot_unmatched_after_steps
    hres hwf hboot hstep0 hFail
    hRunA hRunB ⟨hRun0, trivial⟩ hload hexit hunmatched hNoStuck hprog

end Symbolic.BugInjection.Proofs.Common.KeygenImplHalf
