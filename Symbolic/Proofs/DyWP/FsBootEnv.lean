/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs
public import Symbolic.Proofs.DyWP.Init -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg

/-!
# Parametric Filesystem, Directory, `scrubDir`, and `PartyInvFor` Engine (`DyWP.FsBootEnv`)

Unifies the directory-opaque filesystem bridge shared across `SlotInit`, `SlotSend`, `SlotRecvNo`,
`SlotRecvProm`, `SlotRecvW`, and `RefinementKeygen`:
1. `@[dylean_slot_simps]` canonical path-normalization lemmas for all CLI store files.
2. `initFsState` entry characterization (`dirsFold`, `filesFold`, `fsReadEquiv_of_dirReadEquiv_dirs`).
3. `RegularFileList`, `dirReadEquiv_encodeDirFor_encodeDirForAddrs`, and `isFsTwin_pqInputsFor_of_inputsForKg`.
4. `scrubDir` preservation across reject, normal accept, and no-match pre-key accept (`scrubDir_after_*`).
5. `PartyInvFor` / `PqBobInvFor` projections (`wfPqFor_of_partyInvFor`, `partyInvFor_records_eq`,
   `partyInvFor_update_session`, `partyInvFor_of_pqInitModel`, `bobDir_of_step_same_keys`).
6. Pre-key promotion / `PreKeyNoMatchKg` classification helpers.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.FsBootEnv

open CryptoGames.LibsignalSession (GhostState IdentityKey)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
  encodeRecordUnderExtras initiateTapeLen wirePrekey
)
open CryptoVerification.SignalSession (
  Address Cmd DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv
  PqKyberKey PqParty PqSessionMatches baseKeysBytes baseKeysFile bundleDir cliProcessInputs
  coinsFile fileCapBytes filesOf isBaseKeysPath isPublicPath kyberRecordBytes
  lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes partyDirs
  pqInitModel realPEParams sessionFile signedPreKeyFile stdioPaths textBytes
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields parsePreKey parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot ValidCliAddress addrOfPair peerOfPair preKeyOfBody?
)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  filesFold pFold pFold_isSome_of_mem setDirs setDirs_entries
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliTurnKg FilesBoundedKg FilesVisibleKg InputsForKg KeygenSetup
  KeygenSetupWF PreKeyNoMatchKg bundleFromPublic samePath scrubDir
)
open DY.Libsignal.Rust (EligibleForSessionPromotion)
open LibsignalBinary.UntrustedSpecs.Cli (
  BundleFilesFlatRaw IsFsTwin PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  encodeDirFor pqInitModelFor pqInputsFor pqRecvInputsFor pqSendInputsFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  coinsOfParty dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs encodeDirForAddrs_norm_nodup
  isPublicPath_false_of_head_ne normalizePath_identityFile_of_valid
  normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne
  partyPublicMatches_of_agree_public partyTagOf validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SlotEnv (PartyInvFor PqBobInvFor)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList filesOf_append_of_regular filesOf_eq_none_of_forall_ne filesOf_eq_optFold
  filesOf_eq_some_of_mem_nodup regularFile_root regularFile_two
)

/-! ## 1. Canonical Path Normalization Lemmas (`@[dylean_slot_simps]`) -/

@[dylean_slot_simps]
theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] :=
  DY.Libsignal.Composed.Refinement.Cli.SDet.norm_signedPreKeyFile i

@[dylean_slot_simps]
theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] :=
  DY.Libsignal.Composed.Refinement.Cli.SDet.norm_oneTimePreKeyFile i

@[dylean_slot_simps]
theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
      ["one-time-kyber-pre-keys", toString i.toNat] :=
  DY.Libsignal.Composed.Refinement.Cli.SDet.norm_oneTimeKyberPreKeyFile i

@[dylean_slot_simps]
theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] :=
  DY.Libsignal.Composed.Refinement.Cli.SDet.norm_lastResortKyberPreKeyFile i

@[dylean_slot_simps]
theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] :=
  DY.Libsignal.Composed.Refinement.Cli.SDet.norm_baseKeysFile i

/-! ## 2. `initFsState` Entry Characterization & `fsReadEquiv_of_dirReadEquiv_dirs` -/

private def dirsFold (dirs : List String) (a : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun fs d => setDirs (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) fs) a

private theorem initFsState_cliProcessInputs_files (i : Inputs) (p : String) :
    (Arm64.Process.initFsState (cliProcessInputs i)).files p =
      if (Arm64.normalizePath p).isEmpty then some .dir
      else (filesFold i.files (dirsFold i.dirs {})).entries (Arm64.normalizePath p) := rfl

private theorem dropLast_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] | [_] => rfl
  | x :: y :: rest => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    exact congrArg (f x :: ·) (dropLast_map f (y :: rest))

private theorem nonEmptyPrefixes_dropLast_iff : ∀ (p q : Arm64.FsPath),
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast ↔ q ≠ [] ∧ q <+: p ∧ q.length < p.length
  | [], _ => by simp [Arm64.FsPath.nonEmptyPrefixes]
  | [_], q => by
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map_nil, List.dropLast_singleton,
      List.not_mem_nil, false_iff]
    rintro ⟨hq, _, hlt⟩; cases q <;> simp at hq hlt
  | s :: t :: rest, q => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    rw [Arm64.FsPath.nonEmptyPrefixes, List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map]
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q', hq', rfl⟩)
      · exact ⟨by simp, ⟨t :: rest, rfl⟩, by simp⟩
      · obtain ⟨_, ⟨suf, hsuf⟩, hlt⟩ := (nonEmptyPrefixes_dropLast_iff (t :: rest) q').mp hq'
        exact ⟨by simp, ⟨suf, by simp [← hsuf]⟩, by simp at hlt ⊢; omega⟩
    · rintro ⟨hq, ⟨suf, hsuf⟩, hlt⟩
      rcases q with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact absurd rfl hq
      · injection hsuf with hx _; exact Or.inl (by rw [hx])
      · injection hsuf with hx hrest
        exact Or.inr ⟨y :: ys, (nonEmptyPrefixes_dropLast_iff (t :: rest) (y :: ys)).mpr
          ⟨by simp, ⟨suf, hrest⟩, by simp at hlt ⊢; omega⟩, by rw [hx]⟩

private def fileStep (a : Arm64.FsState) (kv : String × HwBytes) : Arm64.FsState :=
  (setDirs (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath kv.1)).dropLast a).setFile
    kv.1 (some (.file kv.2))

private theorem fileStep_entries (kv : String × HwBytes) (a : Arm64.FsState) (q : Arm64.FsPath) :
    (fileStep a kv).entries q =
      if q = Arm64.normalizePath kv.1 then some (.file kv.2)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath kv.1)).dropLast then some .dir
      else a.entries q := by
  change (if q == Arm64.normalizePath kv.1 then some (.file kv.2)
    else (setDirs (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath kv.1)).dropLast a).entries q) = _
  rw [setDirs_entries]; by_cases hq : q = Arm64.normalizePath kv.1 <;> simp [hq]

private theorem empty_fs_entries_ne_nil (q : Arm64.FsPath) (hq : q ≠ []) :
    ({} : Arm64.FsState).entries q = none := by
  show (if q.isEmpty then some Arm64.FsEntry.dir else none) = none
  simp [List.isEmpty_eq_false_iff.mpr hq]

private theorem filesFold_entries_vs_empty (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (hq : q ≠ []) :
    ∀ a : Arm64.FsState,
      (filesFold files a).entries q =
        match (filesFold files {}).entries q with
        | some e => some e
        | none => a.entries q := by
  induction files with
  | nil => intro a; simp only [filesFold, List.foldl_nil, empty_fs_entries_ne_nil q hq]
  | cons kv rest ih =>
    intro a
    change (filesFold rest (fileStep a kv)).entries q =
      match (filesFold rest (fileStep {} kv)).entries q with | some e => some e | none => a.entries q
    rw [ih (fileStep a kv), ih (fileStep {} kv)]
    cases (filesFold rest {}).entries q with
    | some _ => rfl
    | none => rw [fileStep_entries, fileStep_entries, empty_fs_entries_ne_nil q hq]; split_ifs <;> rfl

private theorem filesFold_dir_exists_strict_ext (files : List (String × HwBytes))
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold files {}).entries q = some .dir) :
    ∃ f ∈ files, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      a.entries q ≠ some .dir → (filesFold l a).entries q = some .dir →
      ∃ f ∈ l, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
    intro l; induction l with
    | nil => exact fun _ ha h => absurd h ha
    | cons kv rest ih =>
      intro a ha h; change (filesFold rest (fileStep a kv)).entries q = some .dir at h
      by_cases hstep : (fileStep a kv).entries q = some .dir
      · rw [fileStep_entries] at hstep; split_ifs at hstep with _ h2
        · cases hstep
        · obtain ⟨_, hpre, hlt⟩ := (nonEmptyPrefixes_dropLast_iff _ q).mp h2
          exact ⟨kv, List.mem_cons_self .., hpre, hlt⟩
        · exact absurd hstep ha
      · obtain ⟨f, hf, hpre, hlt⟩ := ih _ hstep h; exact ⟨f, List.mem_cons_of_mem _ hf, hpre, hlt⟩
  exact hgen files {} (by rw [empty_fs_entries_ne_nil q hq]; simp) hdir

private theorem filesFold_maximal_is_file (files : List (String × HwBytes)) {q : Arm64.FsPath}
    (hmem : ∃ f ∈ files, Arm64.normalizePath f.1 = q)
    (hnoext : ∀ g ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs, (filesFold files {}).entries q = some (.file bs) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      ((∃ bs, a.entries q = some (.file bs)) ∨ ∃ f ∈ l, Arm64.normalizePath f.1 = q) →
      (∀ g ∈ l, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) →
      ∃ bs, (filesFold l a).entries q = some (.file bs) := by
    intro l; induction l with
    | nil => rintro _ (h | ⟨_, hf, _⟩) _; exact h; cases hf
    | cons kv rest ih =>
      intro a ha hno; change ∃ bs, (filesFold rest (fileStep a kv)).entries q = some (.file bs)
      have hst : (fileStep a kv).entries q =
          if q = Arm64.normalizePath kv.1 then some (.file kv.2) else a.entries q := by
        rw [fileStep_entries]; simp [hno kv (List.mem_cons_self ..)]
      refine ih _ ?_ (fun g hg => hno g (List.mem_cons_of_mem _ hg))
      by_cases hqp : q = Arm64.normalizePath kv.1
      · exact Or.inl ⟨kv.2, by rw [hst]; simp [hqp]⟩
      · rcases ha with ⟨bs0, hbs0⟩ | ⟨f, hf, hfq⟩
        · exact Or.inl ⟨bs0, by rw [hst]; simp [hqp, hbs0]⟩
        · exact (List.mem_cons.mp hf).elim (fun h => absurd (h ▸ hfq).symm hqp) (fun hf' => .inr ⟨f, hf', hfq⟩)
  exact hgen files {} (Or.inr hmem) hnoext

private theorem exists_longest_mem {α : Type} (P : α → Prop) (sz : α → Nat) :
    ∀ {l : List α}, (∃ x ∈ l, P x) → ∃ m ∈ l, P m ∧ ∀ y ∈ l, P y → sz y ≤ sz m
  | [], ⟨_, h, _⟩ => nomatch h
  | x :: xs, hex => by
    by_cases hxs : ∃ y ∈ xs, P y
    · obtain ⟨m, hm, hPm, hmax⟩ := exists_longest_mem P sz hxs
      by_cases hx : P x ∧ sz m < sz x
      · exact ⟨x, List.mem_cons_self .., hx.1, fun y hy hPy =>
          (List.mem_cons.mp hy).elim (fun h => h ▸ Nat.le_refl _)
            (fun h => Nat.le_trans (hmax y h hPy) (Nat.le_of_lt hx.2))⟩
      · exact ⟨m, List.mem_cons_of_mem _ hm, hPm, fun y hy hPy =>
          (List.mem_cons.mp hy).elim (fun h => by subst h; by_contra hgt; exact hx ⟨hPy, by omega⟩)
            (hmax y · hPy)⟩
    · obtain ⟨y, hy, hPy⟩ := hex
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨y, List.mem_cons_self .., hPy, fun z hz hPz =>
          (List.mem_cons.mp hz).elim (fun h => h ▸ Nat.le_refl _)
            (fun h => absurd ⟨z, h, hPz⟩ hxs)⟩
      · exact absurd ⟨y, hy', hPy⟩ hxs

private theorem exists_filesOf_below_of_entries_dir {files : List (String × HwBytes)}
    (hvis : FilesVisibleKg files) {q : Arm64.FsPath}
    (hq : q ≠ []) (hdir : (filesFold files {}).entries q = some .dir) :
    ∃ p' bs, q <+: Arm64.normalizePath p' ∧ q.length < (Arm64.normalizePath p').length ∧
      filesOf files p' = some bs := by
  obtain ⟨fm, hfm_mem, ⟨hfm_pre, hfm_lt⟩, hfm_max⟩ := exists_longest_mem
    (fun f : String × HwBytes => q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length)
    (fun f => (Arm64.normalizePath f.1).length) (filesFold_dir_exists_strict_ext files hq hdir)
  have hnoext : ∀ g ∈ files,
      Arm64.normalizePath fm.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast := by
    intro g hg hdrop
    obtain ⟨_, hpg, hltg⟩ := (nonEmptyPrefixes_dropLast_iff _ _).mp hdrop
    have hle := hfm_max g hg ⟨List.IsPrefix.trans hfm_pre hpg, by omega⟩; omega
  obtain ⟨bs, hbs⟩ := filesFold_maximal_is_file files ⟨fm, hfm_mem, rfl⟩ hnoext
  have hfm_vis := hvis fm hfm_mem
  refine ⟨fm.1, bs, hfm_pre, hfm_lt, ?_⟩
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hfm_vis.2.1, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry,
    List.isEmpty_eq_false_iff.mpr hfm_vis.1, Bool.false_eq_true]
  change (match (filesFold files {}).entries (Arm64.normalizePath fm.1) with
    | some (.file bs) => some bs | _ => none) = some bs
  rw [hbs]

private theorem dirsFold_entries {dirs : List String}
    (hp : ∀ d ∈ dirs, ∀ pref ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d),
      pref ∈ dirs.map Arm64.normalizePath)
    (hself : ∀ d ∈ dirs, Arm64.normalizePath d ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d))
    (q : Arm64.FsPath) :
    (dirsFold dirs {}).entries q =
      if q = [] ∨ q ∈ dirs.map Arm64.normalizePath then some .dir else none := by
  have hfold : ∀ (ds : List String) (a : Arm64.FsState),
      (dirsFold ds a).entries q =
        if ∃ d ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else a.entries q := by
    intro ds; induction ds with
    | nil => intro a; simp [dirsFold]
    | cons d ds ih =>
      intro a; simp only [dirsFold, List.foldl_cons] at ih ⊢; rw [ih, setDirs_entries]
      by_cases h1 : ∃ d' ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · simp [h1]
      · by_cases h0 : q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) <;> simp [h1, h0]
  rw [hfold]
  have hiff : (∃ d ∈ dirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ↔
      q ∈ dirs.map Arm64.normalizePath :=
    ⟨fun ⟨d, hd, hq'⟩ => hp d hd q hq',
     fun hq' => let ⟨d, hd, heq⟩ := List.mem_map.mp hq'; ⟨d, hd, heq ▸ hself d hd⟩⟩
  by_cases hm : q ∈ dirs.map Arm64.normalizePath
  · simp only [hiff.mpr hm, hm, or_true, ↓reduceIte]
  · simp only [show ¬ ∃ d ∈ dirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) from
      fun h => hm (hiff.mp h), hm, or_false, ↓reduceIte]
    show (if q.isEmpty then some Arm64.FsEntry.dir else none) =
      if q = [] then some Arm64.FsEntry.dir else none
    cases q <;> rfl

private theorem filesOf_eq_fileOfEntry_filesFold (files : List (String × HwBytes)) (p : String)
    (hnstd : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath)
    (hne : Arm64.normalizePath p ≠ []) :
    filesOf files p =
      match (filesFold files {}).entries (Arm64.normalizePath p) with
      | some (.file bs) => some bs
      | _ => none := by
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hnstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry,
    List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true]; rfl

private theorem filesFold_not_file_of_forall_ne (l : List (String × HwBytes)) (q : Arm64.FsPath)
    (hne_l : ∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) :
    ∀ bs, (filesFold l {}).entries q ≠ some (.file bs) := by
  have hgen : ∀ l : List (String × HwBytes), (∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) →
      ∀ a : Arm64.FsState, (∀ bs0, a.entries q ≠ some (.file bs0)) →
        ∀ bs1, (filesFold l a).entries q ≠ some (.file bs1) := by
    intro l; induction l with
    | nil => exact fun _ _ ha => ha
    | cons kv rest ih =>
      intro hne' a ha
      refine ih (fun x hx => hne' x (List.mem_cons_of_mem _ hx)) (fileStep a kv) fun bs0 => ?_
      rw [fileStep_entries, ite_eq_right (fun h => absurd h.symm (hne' kv (List.mem_cons_self ..)))]
      split_ifs; · intro hc; cases hc
      · exact ha bs0
  refine hgen l hne_l {} fun bs0 => ?_
  show (if q.isEmpty then some Arm64.FsEntry.dir else none) ≠ some (Arm64.FsEntry.file bs0)
  split <;> simp

private theorem norm_baseKeysFile_not_mem_stdio (id : BitVec 32) :
    Arm64.normalizePath (baseKeysFile id) ∉ stdioPaths.map Arm64.normalizePath := fun hm => by
  have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
  have := h1 _ hm; rw [norm_baseKeysFile] at this; simp at this

theorem fsReadEquiv_of_dirReadEquiv_dirs
    {dirs : List String} {ref i : Inputs}
    (hdirs_cases : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (href_dirs : ref.dirs = dirs) (hi_dirs : i.dirs = dirs)
    (hreg : RegularFileList ref.files)
    (hpref_in : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ dirs.map Arm64.normalizePath)
    (hvis : FilesVisibleKg i.files)
    (hdeq : DirReadEquiv (filesOf ref.files) (filesOf i.files)) :
    FsReadEquiv
      (Arm64.Process.initFsState (cliProcessInputs ref))
      (Arm64.Process.initFsState (cliProcessInputs i)) := by
  have ⟨hdirs_fold, hlr_in_dirs, hdirs_len_or_pub, hstd_not_dirs⟩ :
      (∀ q : Arm64.FsPath, (dirsFold dirs {}).entries q =
        if q = [] ∨ q ∈ dirs.map Arm64.normalizePath then some .dir else none) ∧
      ["last-resort-kyber-pre-keys"] ∈ dirs.map Arm64.normalizePath ∧
      (∀ q ∈ dirs.map Arm64.normalizePath, q.length = 1 ∨ q.head? = some "public") ∧
      (∀ q ∈ stdioPaths.map Arm64.normalizePath, q ∉ dirs.map Arm64.normalizePath) := by
    rcases hdirs_cases with rfl | rfl <;> exact ⟨dirsFold_entries (by decide) (by decide), by decide, by decide, by decide⟩
  have href_not_dir : ∀ {q : Arm64.FsPath}, q ≠ [] → q ∉ dirs.map Arm64.normalizePath →
      (filesFold ref.files {}).entries q ≠ some .dir := fun hq hnd hdir =>
    let ⟨f, hf, hpre, hlt⟩ := filesFold_dir_exists_strict_ext ref.files hq hdir
    hnd (hpref_in f hf _ ((nonEmptyPrefixes_dropLast_iff _ _).mpr ⟨hq, hpre, hlt⟩))
  have hno_extra_dir_i : ∀ q : Arm64.FsPath, q ≠ [] →
      q ∉ dirs.map Arm64.normalizePath → q.head? ≠ some "public" →
      (filesFold i.files {}).entries q ≠ some .dir := by
    intro q hq hnd hnpub hdir
    obtain ⟨p', bs', hpre', hlt', hfo_i⟩ := exists_filesOf_below_of_entries_dir hvis hq hdir
    have hnpub' : isPublicPath p' = false := by
      rcases q with _ | ⟨q0, qs⟩; · exact absurd rfl hq
      rcases hpre' with ⟨suf, hsuf⟩
      exact isPublicPath_false_of_head_ne (by rw [← hsuf]; rfl) (fun h => hnpub (by simp [h]))
    have hnbk' : ¬ isBaseKeysPath p' := fun ⟨id, heq⟩ => by
      have hnp := heq.trans (norm_baseKeysFile id); rw [hnp] at hpre' hlt'
      rcases q with _ | ⟨q0, _ | ⟨_, _⟩⟩
      · exact absurd rfl hq
      · rcases hpre' with ⟨_, hsuf⟩; simp only [List.cons_append, List.cons.injEq] at hsuf
        exact hnd (hsuf.1 ▸ hlr_in_dirs)
      · simp at hlt'
    obtain ⟨f, hf, hfp, _⟩ := Symbolic.Swarm.CREF.Cli.mem_of_filesOf_eq_some hreg
      ((hdeq.1 p' hnpub' hnbk').trans hfo_i)
    exact hnd (hpref_in f hf q (by rw [hfp]; exact (nonEmptyPrefixes_dropLast_iff _ _).mpr ⟨hq, hpre', hlt'⟩))
  have hnone_of : ∀ (fs : List (String × HwBytes)) (q : Arm64.FsPath),
      (filesFold fs {}).entries q ≠ some .dir → (∀ bs, (filesFold fs {}).entries q ≠ some (.file bs)) →
      (filesFold fs {}).entries q = none := fun fs q hnd hnf => by
    cases h : (filesFold fs {}).entries q with
    | none => rfl | some e => cases e with | dir => exact absurd h hnd | file bs => exact absurd h (hnf bs)
  constructor
  · intro p hnpub hnbk
    rw [initFsState_cliProcessInputs_files, initFsState_cliProcessInputs_files, href_dirs, hi_dirs]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true; · simp [hemp]
    have hne : Arm64.normalizePath p ≠ [] := fun h => hemp (by simp [h])
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_entries_vs_empty ref.files _ hne, filesFold_entries_vs_empty i.files _ hne]
    have hnpub_hd : (Arm64.normalizePath p).head? ≠ some "public" := by
      unfold isPublicPath at hnpub; cases hnp : Arm64.normalizePath p with
      | nil => simp | cons _ _ => rw [hnp] at hnpub; rintro h; cases Option.some.inj h; simp at hnpub
    by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
    · have hnd := hstd_not_dirs _ hstd
      rw [hnone_of ref.files _ (href_not_dir hne hnd)
            (filesFold_not_file_of_forall_ne ref.files _ fun f hf he => (hreg f hf).2.1 (he ▸ hstd)),
          hnone_of i.files _ (hno_extra_dir_i _ hne hnd hnpub_hd)
            (filesFold_not_file_of_forall_ne i.files _ fun f hf he => (hvis f hf).2.1 (he ▸ hstd))]
    · have hfo_eq := hdeq.1 p hnpub hnbk
      rw [filesOf_eq_fileOfEntry_filesFold ref.files p hstd hne,
          filesOf_eq_fileOfEntry_filesFold i.files p hstd hne] at hfo_eq
      rcases href_e : (filesFold ref.files {}).entries (Arm64.normalizePath p) with _ | (bs1 | _) <;>
        rcases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath p) with _ | (bs2 | _) <;>
        rw [href_e, hi_e] at hfo_eq <;> try (cases hfo_eq; done)
      · have hpd : Arm64.normalizePath p ∈ dirs.map Arm64.normalizePath :=
          by_contra fun hnd => hno_extra_dir_i _ hne hnd hnpub_hd hi_e
        rw [hdirs_fold]; simp [hpd]
      · injection hfo_eq with hbs; subst hbs; rfl
      · have hpd : Arm64.normalizePath p ∈ dirs.map Arm64.normalizePath :=
          by_contra fun hnd => href_not_dir hne hnd href_e
        rw [hdirs_fold]; simp [hpd]
  · intro id
    have hbk_norm := norm_baseKeysFile id
    have hne : Arm64.normalizePath (baseKeysFile id) ≠ [] := by rw [hbk_norm]; simp
    have hnd : Arm64.normalizePath (baseKeysFile id) ∉ dirs.map Arm64.normalizePath := fun hm => by
      rcases hdirs_len_or_pub _ hm with h1 | h2 <;> (rw [hbk_norm] at *; simp at *)
    have hnpub_hd : (Arm64.normalizePath (baseKeysFile id)).head? ≠ some "public" := by
      rw [hbk_norm]; simp
    have hstd := norm_baseKeysFile_not_mem_stdio id
    rw [initFsState_cliProcessInputs_files, initFsState_cliProcessInputs_files, href_dirs, hi_dirs]
    simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_entries_vs_empty ref.files _ hne,
        filesFold_entries_vs_empty i.files _ hne, hdirs_fold]
    simp only [hne, hnd, or_self, ↓reduceIte]
    have hget := hdeq.2 id
    rw [filesOf_eq_fileOfEntry_filesFold ref.files _ hstd hne,
        filesOf_eq_fileOfEntry_filesFold i.files _ hstd hne] at hget
    rcases href_e : (filesFold ref.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
      _ | (bs1 | _) <;>
    rcases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
      _ | (bs2 | _) <;>
    rw [href_e, hi_e] at hget <;>
    first
    | exact absurd href_e (href_not_dir hne hnd)
    | exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
    | exact Or.inl rfl
    | exact Or.inl (by simpa using hget)
    | exact Or.inr ⟨Or.inl rfl, Or.inr (by simpa using hget.symm)⟩
    | exact Or.inr ⟨Or.inr (by simpa using hget), Or.inl rfl⟩

/-! ## 3. `RegularFileList`, `DirReadEquiv`, & `IsFsTwin` Bridges -/

theorem reachablePqxdhSessionWithAddrs_of_for
    {W : PEParams} {aA aB : Address} {me : CryptoVerification.E2E.LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (h : ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.UntrustedSpecs.SignalSession.ReachablePqxdhSessionWithAddrs W
      (LibsignalBinary.UntrustedSpecs.Cli.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.UntrustedSpecs.Cli.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA)
      me x g := by
  induction h with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

theorem textBytes_validCliAddress_le_fileCap {a : Address} (ha : ValidCliAddress a) :
    (textBytes a.text).length ≤ fileCapBytes := by
  rw [LibsignalBinary.UntrustedSpecs.Cli.textBytes_validCliAddress ha]
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.UntrustedSpecs.Cli.validCliAddress_text_length ha).2
  unfold fileCapBytes; omega

theorem addrOfParty_eq_addrOfPair {ks : KeygenSetup} {p : Participant} {st : PqParty}
    (hp : st.party = partyTagOf ks p) :
    addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr p ∧
    addrOfParty ks.aliceAddr ks.bobAddr st.party.other =
      peerOfPair ks.alice ks.aliceAddr ks.bobAddr p := by
  rw [hp]; unfold partyTagOf addrOfPair peerOfPair; split_ifs <;> exact ⟨rfl, rfl⟩

theorem wfPqFor_of_partyInvFor_cap {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot}
    (hP : PartyInvFor interp realPEParams ks accepted p st d)
    (hbnd : FilesBoundedKg d) :
    PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st := by
  obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair hP.party_eq
  refine Symbolic.Proofs.Keygen.SlotEnv.wfPqFor_of_partyInvFor hwf hP hbnd ?_
  rw [← hmy_eq, ← hpr_eq]
  have hmy_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party) := by
    cases st.party
    · exact hwf.2.1.1
    · exact hwf.2.1.2.1
  have hcap :=
    LibsignalBinary.UntrustedSpecs.SignalSession.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      realPEParams (addrOfParty ks.aliceAddr ks.bobAddr st.party)
      (addrOfParty ks.aliceAddr ks.bobAddr st.party.other)
      (textBytes_validCliAddress_le_fileCap hmy_valid)
      (LibsignalBinary.UntrustedSpecs.Cli.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse ks.aliceAddr ks.bobAddr)
      (LibsignalBinary.UntrustedSpecs.Cli.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse ks.bobAddr ks.aliceAddr) st
      (fun x g hsess => by
        obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _⟩ := hP.session_reach x g hsess
        exact ⟨g₀, reachablePqxdhSessionWithAddrs_of_for hR₀, hs₀⟩)
  intro f hf hnbk; apply hcap f _ hnbk
  unfold encodeDirForAddrs at hf
  unfold LibsignalBinary.UntrustedSpecs.SignalSession.encodeDirWithAddrs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf ⊢
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | ⟨_, ⟨⟨i, k, seen⟩, hmem, rfl⟩, hl⟩
  · exact Or.inl (by rw [Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes])
  case inr.inr.inr.inr.inr.inr.inr.inr =>
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, ⟨(i, k, seen), hmem, rfl⟩, ?_⟩)))))))
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact List.mem_cons_self ..
    · split_ifs at hl'; · cases hl'
      rw [List.mem_singleton.mp hl']; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  all_goals repeat (first | left; rfl | left; exact h | right)

private theorem encodeDirFor_norm_cases (W : PEParams) (aA aB : Address) {st : PqParty}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {f : String × HwBytes} (hf : f ∈ encodeDirFor W aA aB st) :
    Arm64.normalizePath f.1 ∈ ([["address"], ["identity-key-pair"], ["registration-id"]] : List Arm64.FsPath) ∨
    ∃ d ∈ (["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
      "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"] : List String),
      ∃ s, Arm64.normalizePath f.1 = [d, s] := by
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ |
      ⟨⟨i, _⟩, _, rfl⟩ | ⟨_, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩ <;>
    try exact Or.inl (by dsimp only; decide)
  · cases hp : st.peerId <;> simp [hp] at h; subst h
    exact Or.inr ⟨"identities", by decide, _, normalizePath_identityFile_of_valid hpeer⟩
  · cases hs : st.session <;> simp [hs] at h; subst h
    exact Or.inr ⟨"sessions", by decide, _, normalizePath_sessionFile_of_valid hpeer⟩
  · exact Or.inr ⟨"signed-pre-keys", by decide, _, norm_signedPreKeyFile i⟩
  · exact Or.inr ⟨"one-time-pre-keys", by decide, _, norm_oneTimePreKeyFile i⟩
  · exact Or.inr ⟨"one-time-kyber-pre-keys", by decide, _, norm_oneTimeKyberPreKeyFile i⟩
  · rcases List.mem_cons.mp hl with rfl | hl'
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by decide, _, norm_lastResortKyberPreKeyFile i⟩
    · rw [List.mem_singleton.mp hl']
      exact Or.inr ⟨"last-resort-kyber-pre-keys", by decide, _, norm_baseKeysFile i⟩

theorem regularFileList_encodeDirFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) :
    RegularFileList (encodeDirFor W aA aB st) ∧
    ∀ f ∈ encodeDirFor W aA aB st,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath := by
  have h1 : ∀ f ∈ encodeDirFor W aA aB st,
      RegularFileList [f] ∧
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath := fun f hf => by
    rcases encodeDirFor_norm_cases W aA aB hpeer hf with hroot | ⟨d, hd, s, hnp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hroot
      rcases hroot with hnp | hnp | hnp <;>
        exact ⟨fun g hg => by
            rw [List.mem_singleton.mp hg, hnp]; exact ⟨by decide, by decide, by decide, by simp [Arm64.FsPath.nonEmptyPrefixes]⟩,
          fun pref hp => by rw [hnp] at hp; simp [Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · have htop : d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs ∧ [d] ∈ partyDirs.map Arm64.normalizePath := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      refine ⟨regularFile_two hnp htop.1, fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp only [Arm64.FsPath.nonEmptyPrefixes, List.map_cons, List.map_nil,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.mem_singleton] at hpr
      exact hpr ▸ htop.2
  exact ⟨fun f hf => (h1 f hf).1 f (List.mem_singleton.mpr rfl), fun f hf => (h1 f hf).2⟩

theorem regularFileList_coins (bs : HwBytes) :
    RegularFileList [(coinsFile, bs)] ∧
    ∀ f ∈ [(coinsFile, bs)],
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath :=
  ⟨regularFile_root (by decide) (by decide) (by decide) (by decide),
   fun _ hf _ hp => by
     rw [List.mem_singleton.mp hf] at hp
     exact (List.not_mem_nil ((by decide :
       (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath coinsFile)).dropLast = []) ▸ hp)).elim⟩

private theorem regularFileList_of_bundle_paths {files : List (String × HwBytes)}
    (h1 : ∀ f ∈ files, ∃ nm, Arm64.normalizePath f.1 = [bundleDir, nm]) :
    RegularFileList files ∧
    (∀ f ∈ files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ∈ (partyDirs ++ [bundleDir]).map Arm64.normalizePath) ∧
    (∀ id : BitVec 32, filesOf files (baseKeysFile id) = none) := by
  have hreg : RegularFileList files := fun f hf =>
    let ⟨_, hnp⟩ := h1 f hf; regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  refine ⟨hreg, fun f hf pref hp => ?_, fun id => filesOf_eq_none_of_forall_ne hreg fun f hf heq => ?_⟩
  · obtain ⟨_, hnp⟩ := h1 f hf; rw [hnp] at hp
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map_cons, List.map_nil,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.mem_singleton] at hp
    subst hp; decide
  · obtain ⟨_, hnp⟩ := h1 f hf; rw [norm_baseKeysFile, hnp] at heq
    exact absurd (List.cons.inj heq).1 (by decide)

theorem regularFileList_of_bundleFilesFlat {files : List (String × HwBytes)}
    (hflat : BundleFilesFlatRaw files) :
    RegularFileList files ∧
    (∀ f ∈ files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ∈ (partyDirs ++ [bundleDir]).map Arm64.normalizePath) ∧
    (∀ id : BitVec 32, filesOf files (baseKeysFile id) = none) :=
  regularFileList_of_bundle_paths fun f hf => (hflat f hf).1

theorem regularFileList_bundleFromPublic (d : DirectorySnapshot)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    RegularFileList (bundleFromPublic d kpkChoice opkChoice) ∧
    (∀ f ∈ bundleFromPublic d kpkChoice opkChoice,
      ∃ nm, Arm64.normalizePath f.1 = [bundleDir, nm]) ∧
    ∀ id : BitVec 32, filesOf (bundleFromPublic d kpkChoice opkChoice) (baseKeysFile id) = none := by
  have h1 : ∀ f ∈ bundleFromPublic d kpkChoice opkChoice,
      ∃ nm, Arm64.normalizePath f.1 = [bundleDir, nm] := fun f hf => by
    unfold bundleFromPublic at hf
    rcases List.mem_append.mp hf with hbase | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
      rcases hbase with rfl | rfl | rfl | rfl
      · exact ⟨"identity-key", by dsimp only; decide⟩
      · exact ⟨"registration-id", by dsimp only; decide⟩
      · exact ⟨"signed-pre-key", by dsimp only; decide⟩
      · exact ⟨"kyber-pre-key", by dsimp only; decide⟩
    · cases opkChoice with
      | none => cases htail
      | some _ => rw [List.mem_singleton.mp htail]; exact ⟨"one-time-pre-key", by dsimp only; decide⟩
  have hbp := regularFileList_of_bundle_paths h1
  exact ⟨hbp.1, h1, hbp.2.2⟩

theorem regularFileList_encodeDirForAddrs (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) :=
  Symbolic.Proofs.Keygen.PqPartyInvN.regularFileList_encodeDirForAddrs W myAddr hpeer st

theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs
    (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    DirReadEquiv
      (filesOf (encodeDirFor W aA aB st))
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)) := by
  have hreg2 := regularFileList_encodeDirForAddrs W (addrOfParty aA aB st.party) hpeer st
  cases hseen : seen with
  | cons _ _ =>
    have heq : encodeDirFor W aA aB st =
        encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]; rfl
    rw [heq]; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | nil =>
    have heq : encodeDirFor W aA aB st =
        encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st ++
          [(baseKeysFile 1#32, [])] := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
      simp [baseKeysBytes, List.append_assoc]; rfl
    have hreg_bk : RegularFileList [(baseKeysFile 1#32, [])] :=
      regularFile_two (norm_baseKeysFile 1#32) (by decide)
    rw [heq]; constructor
    · intro p _ hnbk
      rw [filesOf_append_of_regular hreg2 hreg_bk p,
        filesOf_eq_none_of_forall_ne hreg_bk (fun f hf heq_p => hnbk ⟨1#32, by rw [List.mem_singleton.mp hf] at heq_p; exact heq_p⟩),
        Option.none_or]
    · intro i
      rw [filesOf_append_of_regular hreg2 hreg_bk (baseKeysFile i)]
      have hnone2 : filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
          (addrOfParty aA aB st.party.other) st) (baseKeysFile i) = none := by
        refine filesOf_eq_none_of_forall_ne hreg2 fun f hf heq_p => ?_
        have hhd_i : (Arm64.normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" := by
          rw [norm_baseKeysFile]; rfl
        have hhd_f := heq_p ▸ hhd_i
        unfold encodeDirForAddrs at hf; rw [hklr, hseen] at hf
        simp only [List.isEmpty_nil, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | h | h | ⟨⟨j, _⟩, _, rfl⟩ | ⟨⟨j, _⟩, _, rfl⟩ |
            ⟨⟨j, _⟩, _, rfl⟩ | rfl <;>
          try (dsimp only at hhd_f; exact absurd hhd_f (by decide))
        · cases hp' : st.peerId <;> simp [hp'] at h; subst h; simp [normalizePath_identityFile_of_valid hpeer] at hhd_f
        · cases hs : st.session <;> simp [hs] at h; subst h; simp [normalizePath_sessionFile_of_valid hpeer] at hhd_f
        · simp [norm_signedPreKeyFile] at hhd_f
        · simp [norm_oneTimePreKeyFile] at hhd_f
        · simp [norm_oneTimeKyberPreKeyFile] at hhd_f
        · exact Symbolic.Swarm.CREF.Cli.baseKeysFile_norm_ne_lr 1#32 i heq_p.symm
      rw [hnone2]
      by_cases hi : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile 1#32)
      · rw [filesOf_eq_optFold hreg_bk]; simp [hi]
      · rw [filesOf_eq_none_of_forall_ne hreg_bk (fun f hf heq_p => hi (by rw [List.mem_singleton.mp hf] at heq_p; exact heq_p))]; rfl

section PqInputsBridge
variable (W : PEParams) (aA aB : Address) {st : PqParty} {d : DirectorySnapshot}
  {c : CliCallKg} {i : Inputs} {k : PqKyberKey}
  {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
  (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
  (hklr : st.kyberLastResort = [(1#32, k, seen)])
  (hdeq_d : DirReadEquiv d
    (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
      (addrOfParty aA aB st.party.other) st)))
  (hin : InputsForKg c d i)
include hpeer hklr hdeq_d hin

theorem dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg
    {cmd : Cmd} {refExtra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hcmd_eq : c.cmd = cmd) (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = bundleDir)
    (hstdin_eq : c.stdin = stdin) (hcoins_eq : c.coins = coins)
    (hreg_refExtra : RegularFileList refExtra)
    (hpref_refExtra : ∀ f ∈ refExtra,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ (pqInputsFor W aA aB st cmd refExtra coins stdin).dirs.map Arm64.normalizePath)
    (hreg_cbun : RegularFileList c.bundle)
    (hbun_eq : filesOf c.bundle = filesOf refExtra)
    (hbun_bk_none : ∀ id : BitVec 32, filesOf refExtra (baseKeysFile id) = none) :
    DirReadEquiv (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files) (filesOf i.files) ∧
    IsFsTwin (pqInputsFor W aA aB st cmd refExtra coins stdin) i := by
  let ref := pqInputsFor W aA aB st cmd refExtra coins stdin
  have hval : InputsFsValid i := Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hin hdir_init
  have hargv : i.argv = ref.argv := by rw [hin.1, hcmd_eq]; rfl
  have hstdin : i.stdin = ref.stdin := by rw [hin.2.2.1, hstdin_eq]; rfl
  have hdirs_cases : ref.dirs = partyDirs ∨ ref.dirs = partyDirs ++ [bundleDir] := by
    dsimp only [ref, pqInputsFor]
    cases hc : cmd with
    | init peer dir => exact Or.inr (by rw [hdir_init peer dir (hcmd_eq.trans hc)])
    | keygen _ _ | send _ | recv _ => exact Or.inl (by simp)
  have hi_dirs : i.dirs = ref.dirs := by rw [hin.2.1, hcmd_eq]; rfl
  obtain ⟨hreg_ed, hpref_ed⟩ := regularFileList_encodeDirFor W aA aB st hpeer
  obtain ⟨hreg_c, hpref_c⟩ := regularFileList_coins coins
  have hreg_ref : RegularFileList ref.files := (hreg_ed.append hreg_refExtra).append hreg_c
  have hpref_sub : ∀ q ∈ partyDirs.map Arm64.normalizePath, q ∈ ref.dirs.map Arm64.normalizePath := fun q hq =>
    hdirs_cases.elim (· ▸ hq) (fun h => by rw [h, List.map_append]; exact List.mem_append_left _ hq)
  have hpref_ref : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ ref.dirs.map Arm64.normalizePath := fun f hf pref hp => by
    simp only [ref, pqInputsFor, List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact hpref_sub pref (hpref_ed f h1 pref hp)
    · exact hpref_refExtra f h2 pref hp
    · exact hpref_sub pref (hpref_c f h3 pref hp)
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  have hdeq_files : DirReadEquiv (filesOf ref.files) (filesOf i.files) := by
    have href_fo : ∀ p, filesOf ref.files p =
        (filesOf [(coinsFile, coins)] p).or ((filesOf refExtra p).or (filesOf (encodeDirFor W aA aB st) p)) := fun p => by
      change filesOf (encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) p = _
      rw [filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
          filesOf_append_of_regular hreg_ed hreg_refExtra p]
    have hi_fo : ∀ p, p ∉ stdioPaths → filesOf i.files p =
        (filesOf [(coinsFile, coins)] p).or ((filesOf refExtra p).or (d p)) := fun p hp => by
      rw [hin.2.2.2.1 p hp]; unfold DY.Libsignal.Composed.Refinement.Keygen.CliCallKg.extra
      rw [hcoins_eq, filesOf_append_of_regular hreg_cbun hreg_c p, hbun_eq]
      cases filesOf [(coinsFile, coins)] p <;> cases filesOf refExtra p <;> rfl
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ stdioPaths
      · simp [filesOf, CryptoVerification.SignalSession.fsView, List.mem_map_of_mem hstd]
      · rw [href_fo p, hi_fo p hstd, hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : baseKeysFile id ∉ stdioPaths := fun hm =>
        norm_baseKeysFile_not_mem_stdio id (List.mem_map_of_mem hm)
      have hcoins_none : filesOf [(coinsFile, coins)] (baseKeysFile id) = none :=
        filesOf_eq_none_of_forall_ne hreg_c fun f hf heq => by
          rw [List.mem_singleton.mp hf, norm_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide] at heq
          simp at heq
      rw [href_fo, hi_fo _ hstd, hcoins_none, hbun_bk_none id, Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hdeq_files, hval, hargv, hstdin,
    fsReadEquiv_of_dirReadEquiv_dirs hdirs_cases rfl hi_dirs hreg_ref hpref_ref hin.2.2.2.2 hdeq_files⟩

theorem isFsTwin_pqInputsFor_of_inputsForKg
    {cmd : Cmd} {refExtra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hcmd_eq : c.cmd = cmd) (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = bundleDir)
    (hstdin_eq : c.stdin = stdin) (hcoins_eq : c.coins = coins)
    (hreg_refExtra : RegularFileList refExtra)
    (hpref_refExtra : ∀ f ∈ refExtra,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ (pqInputsFor W aA aB st cmd refExtra coins stdin).dirs.map Arm64.normalizePath)
    (hreg_cbun : RegularFileList c.bundle)
    (hbun_eq : filesOf c.bundle = filesOf refExtra)
    (hbun_bk_none : ∀ id : BitVec 32, filesOf refExtra (baseKeysFile id) = none) :
    IsFsTwin (pqInputsFor W aA aB st cmd refExtra coins stdin) i :=
  (dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg W aA aB hpeer hklr hdeq_d hin hcmd_eq
    hdir_init hstdin_eq hcoins_eq hreg_refExtra hpref_refExtra hreg_cbun hbun_eq hbun_bk_none).2

private theorem dirReadEquiv_and_isFsTwin_noExtra
    {cmd : Cmd} {coins stdin : HwBytes} (hcmd : c.cmd = cmd)
    (hnot_init : ∀ peer dir, cmd ≠ .init peer dir)
    (hbun : c.bundle = []) (hstdin : c.stdin = stdin) (hcoins : c.coins = coins) :
    DirReadEquiv (filesOf (pqInputsFor W aA aB st cmd [] coins stdin).files) (filesOf i.files) ∧
    IsFsTwin (pqInputsFor W aA aB st cmd [] coins stdin) i :=
  dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg W aA aB hpeer hklr hdeq_d hin
    (cmd := cmd) (refExtra := []) (coins := coins) (stdin := stdin) hcmd
    (fun peer dir hc => (hnot_init peer dir (hcmd.symm.trans hc)).elim) hstdin hcoins
    (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) (hbun ▸ by rintro _ ⟨⟩) (by rw [hbun])
    (fun _ => filesOf_eq_none_of_forall_ne (by rintro _ ⟨⟩) (by rintro _ ⟨⟩))

theorem isFsTwin_pqInputsFor_noExtra
    {cmd : Cmd} {coins stdin : HwBytes} (hcmd : c.cmd = cmd)
    (hnot_init : ∀ peer dir, cmd ≠ .init peer dir)
    (hbun : c.bundle = []) (hstdin : c.stdin = stdin) (hcoins : c.coins = coins) :
    IsFsTwin (pqInputsFor W aA aB st cmd [] coins stdin) i :=
  (dirReadEquiv_and_isFsTwin_noExtra W aA aB hpeer hklr hdeq_d hin hcmd hnot_init hbun hstdin hcoins).2

/-- Specialized `DirReadEquiv ∧ FsReadEquiv` for `pqSendInputsFor` (`c.bundle = []`). -/
theorem fsReadEquiv_pqSendInputsFor_of_inputsForKg
    {pt : HwBytes} {sc : List.Vector (BitVec 8) 64}
    (hcmd : c.cmd = .send (addrOfParty aA aB st.party.other))
    (hbun : c.bundle = []) (hstdin : c.stdin = pt) (hcoins : c.coins = sc.toList) :
    let ref := pqSendInputsFor W aA aB st pt sc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv
      (Arm64.Process.initFsState (cliProcessInputs ref))
      (Arm64.Process.initFsState (cliProcessInputs i)) :=
  let h := dirReadEquiv_and_isFsTwin_noExtra W aA aB hpeer hklr hdeq_d hin hcmd
    (fun _ _ h => nomatch h) hbun hstdin hcoins
  ⟨h.1, h.2.2.2.2⟩

/-- Specialized `DirReadEquiv ∧ FsReadEquiv` for `pqRecvInputsFor` (`c.bundle = []`). -/
theorem fsReadEquiv_pqRecvInputsFor_of_inputsForKg
    {wire : HwBytes} {rc : BitVec 256}
    (hcmd : c.cmd = .recv (addrOfParty aA aB st.party.other))
    (hbun : c.bundle = []) (hstdin : c.stdin = wire)
    (hcoins : c.coins = CryptoGames.HMAC.keyToBytes32 rc) :
    let ref := pqRecvInputsFor W aA aB st wire rc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv
      (Arm64.Process.initFsState (cliProcessInputs ref))
      (Arm64.Process.initFsState (cliProcessInputs i)) :=
  let h := dirReadEquiv_and_isFsTwin_noExtra W aA aB hpeer hklr hdeq_d hin hcmd
    (fun _ _ h => nomatch h) hbun hstdin hcoins
  ⟨h.1, h.2.2.2.2⟩

end PqInputsBridge

/-! ## 4. `scrubDir` Preservation Across Reject, Accept, & No-Match Pre-Key -/

theorem peerId_eq_of_trusts {st : PqParty} {pk remote : IdentityKey}
    (hp : st.peerId = some pk) (ht : st.trusts remote = true) :
    remote = pk := by
  unfold PqParty.trusts at ht; rw [hp] at ht
  exact (beq_iff_eq.mp (by simpa using ht)).symm

private theorem filesOf_encodeDirFor_none_of_scrubbed (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) {p : String}
    (hp : samePath p coinsFile = true ∨ (Arm64.normalizePath p).head? = some bundleDir) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  refine filesOf_eq_none_of_forall_ne (regularFileList_encodeDirFor W aA aB st hpeer).1 fun f hf heq => ?_
  rcases hp with hsc | hsb
  · have hpc : Arm64.normalizePath p = ["coins"] := (beq_iff_eq.mp hsc).trans (by decide)
    rw [hpc] at heq
    rcases encodeDirFor_norm_cases W aA aB hpeer hf with hroot | ⟨_, _, _, hnp⟩
    · rw [← heq] at hroot; exact absurd hroot (by decide)
    · rw [hnp] at heq; cases heq
  · have hhd : (Arm64.normalizePath f.1).head? = some bundleDir := heq ▸ hsb
    rcases encodeDirFor_norm_cases W aA aB hpeer hf with hroot | ⟨d, hd, _, hnp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hroot
      rcases hroot with hnp | hnp | hnp <;> (rw [hnp] at hhd; exact absurd hhd (by decide))
    · rw [hnp] at hhd; cases Option.some.inj hhd; exact absurd hd (by decide)

private theorem filesOf_eq_none_of_not_samePath_coins {bs : HwBytes} {p : String}
    (h : samePath p coinsFile = false) : filesOf [(coinsFile, bs)] p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_coins bs).1 fun _ hf heq =>
    absurd (beq_iff_eq.mpr (List.mem_singleton.mp hf ▸ heq)) (by simpa [samePath] using h)

private theorem filesOf_bundle_none_of_head_ne {files : List (String × HwBytes)}
    (hreg : RegularFileList files)
    (hhead : ∀ f ∈ files, (Arm64.normalizePath f.1).head? = some bundleDir)
    {p : String} (hp : (Arm64.normalizePath p).head? ≠ some bundleDir) :
    filesOf files p = none :=
  filesOf_eq_none_of_forall_ne hreg fun f hf heq => hp (heq ▸ hhead f hf)

private theorem head_of_isPublicPath {p : String} (hpub : isPublicPath p = true) :
    (Arm64.normalizePath p).head? = some "public" := by
  unfold isPublicPath at hpub; split at hpub
  · rename_i heq; rw [heq]; rfl
  · cases hpub

private theorem scrubDir_public_eq_of_outcome
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    (hin : InputsForKg c d i) (hreg_cbun : RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hpub_out : ∀ path, isPublicPath path = true → files path = filesOf i.files path) :
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  intro path hpub
  have hhd := head_of_isPublicPath hpub
  have hsc : samePath path coinsFile = false := beq_false_of_ne fun heq => by
    have := congrArg List.head? (heq.trans (by decide : Arm64.normalizePath coinsFile = ["coins"]))
    rw [hhd] at this; exact absurd (Option.some.inj this) (by decide)
  have hsb : ((Arm64.normalizePath path).head? == some bundleDir) = false := by rw [hhd]; rfl
  have hstd : path ∉ stdioPaths := fun hm =>
    (by decide : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.head? ≠ some "public")
      _ (List.mem_map_of_mem hm) hhd
  unfold scrubDir; simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hpub_out path hpub, hin.2.2.2.1 path hstd]
  unfold DY.Libsignal.Composed.Refinement.Keygen.CliCallKg.extra
  rw [filesOf_append_of_regular hreg_cbun (regularFileList_coins c.coins).1 path,
      filesOf_eq_none_of_not_samePath_coins hsc,
      filesOf_bundle_none_of_head_ne hreg_cbun hhead_cbun (by rw [hhd]; decide),
      Option.none_or, Option.none_or]

private theorem filesOf_pqInputsFor_clean
    (W : PEParams) (aA aB : Address) {st : PqParty} (cmd : Cmd)
    {refExtra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hreg_ed : RegularFileList (encodeDirFor W aA aB st))
    (hreg_refExtra : RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    {p : String} (hsc : samePath p coinsFile = false)
    (hsb : (Arm64.normalizePath p).head? ≠ some bundleDir) :
    filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files p =
      filesOf (encodeDirFor W aA aB st) p := by
  change filesOf (encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) p = _
  rw [filesOf_append_of_regular (hreg_ed.append hreg_refExtra) (regularFileList_coins coins).1 p,
      filesOf_append_of_regular hreg_ed hreg_refExtra p,
      filesOf_eq_none_of_not_samePath_coins hsc,
      filesOf_bundle_none_of_head_ne hreg_refExtra hhead_refExtra hsb,
      Option.none_or, Option.none_or]

private theorem dirReadEquiv_scrubDir_encodeDirFor
    (W : PEParams) (aA aB : Address) {st' : PqParty}
    {refOut files : DirectorySnapshot}
    (hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other))
    (hdeq_out : DirReadEquiv refOut files)
    (hclean : ∀ p, samePath p coinsFile = false →
      (Arm64.normalizePath p).head? ≠ some bundleDir →
      refOut p = filesOf (encodeDirFor W aA aB st') p) :
    DirReadEquiv (scrubDir files) (filesOf (encodeDirFor W aA aB st')) := by
  constructor
  · intro p hnpub hnbk; unfold scrubDir
    by_cases hsc : samePath p coinsFile = true
    · simp only [hsc, Bool.true_or, ↓reduceIte]
      exact (filesOf_encodeDirFor_none_of_scrubbed W aA aB st' hpeer' (.inl hsc)).symm
    · have hscF := Bool.eq_false_iff.mpr hsc
      by_cases hsb : ((Arm64.normalizePath p).head? == some bundleDir) = true
      · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
        exact (filesOf_encodeDirFor_none_of_scrubbed W aA aB st' hpeer' (.inr (beq_iff_eq.mp hsb))).symm
      · have hsbF := Bool.eq_false_iff.mpr hsb
        simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [← hdeq_out.1 p hnpub hnbk, hclean p hscF (beq_eq_false_iff_ne.mp hsbF)]
  · intro id
    have hscF : samePath (baseKeysFile id) coinsFile = false := by
      unfold samePath; rw [norm_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
    have hsbF : ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
      rw [norm_baseKeysFile]; rfl
    unfold scrubDir; simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [← hdeq_out.2 id, hclean _ hscF (beq_eq_false_iff_ne.mp hsbF)]

theorem scrubDir_after_reject
    (W : PEParams) (aA aB : Address) {st : PqParty}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs} {cmd : Cmd}
    {refExtra : List (String × HwBytes)} {coins stdin : HwBytes} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hreg_refExtra : RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_cbun : RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files)
      (filesOf i.files)
      (.exited c₁ [] (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files))
      (.exited code out files)) :
    code = c₁ ∧ DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, _, hdeq_out, hpub_out⟩ := hodeq
  have hdeq_scrub := dirReadEquiv_scrubDir_encodeDirFor W aA aB hpeer hdeq_out fun _ hsc hsb =>
    filesOf_pqInputsFor_clean W aA aB cmd (regularFileList_encodeDirFor W aA aB st hpeer).1
      hreg_refExtra hhead_refExtra hsc hsb
  exact ⟨hcode.symm,
    dirReadEquiv_trans (dirReadEquiv_trans hdeq_scrub
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st hpeer hklr)) (dirReadEquiv_symm hdeq_d),
    scrubDir_public_eq_of_outcome hin hreg_cbun hhead_cbun fun p hp => (hpub_out p hp).2⟩

theorem scrubDir_after_reject_noExtra
    (W : PEParams) (aA aB : Address) {st : PqParty}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs} {cmd : Cmd}
    {coins stdin : HwBytes} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hbun : c.bundle = [])
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor W aA aB st cmd [] coins stdin).files)
      (filesOf i.files)
      (.exited c₁ [] (filesOf (pqInputsFor W aA aB st cmd [] coins stdin).files))
      (.exited code out files)) :
    code = c₁ ∧ DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path :=
  scrubDir_after_reject W aA aB hpeer hklr hdeq_d hin (fun _ h => by cases h) (fun _ h => by cases h)
    (hbun ▸ fun _ h => by cases h) (hbun ▸ fun _ h => by cases h) hodeq

private theorem filesOf_pqInputsFor_append_clean
    (W : PEParams) (aA aB : Address) {st st' : PqParty} (cmd : Cmd)
    {refExtra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hreg_ed : RegularFileList (encodeDirFor W aA aB st))
    (hreg_ed' : RegularFileList (encodeDirFor W aA aB st'))
    (hsame_paths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1)
    (hreg_refExtra : RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    {p : String} (hsc : samePath p coinsFile = false)
    (hsb : (Arm64.normalizePath p).head? ≠ some bundleDir) :
    filesOf ((pqInputsFor W aA aB st cmd refExtra coins stdin).files ++ encodeDirFor W aA aB st') p =
      filesOf (encodeDirFor W aA aB st') p := by
  change filesOf ((encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) ++ encodeDirFor W aA aB st') p = _
  rw [filesOf_append_of_regular ((hreg_ed.append hreg_refExtra).append (regularFileList_coins coins).1) hreg_ed' p]
  change (filesOf (encodeDirFor W aA aB st') p).or
    (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files p) = _
  rw [filesOf_pqInputsFor_clean W aA aB cmd hreg_ed hreg_refExtra hhead_refExtra hsc hsb]
  cases h' : filesOf (encodeDirFor W aA aB st') p with
  | some _ => rfl
  | none =>
    refine filesOf_eq_none_of_forall_ne hreg_ed fun f hf heq => ?_
    obtain ⟨g, hg, hfg⟩ := hsame_paths f hf
    have hsome := pFold_isSome_of_mem hg (heq.trans hfg)
    unfold pFold at hsome; rw [← filesOf_eq_optFold hreg_ed' p, h'] at hsome; cases hsome

section ScrubAfterOk
variable (W : PEParams) (aA aB : Address) {st st' : PqParty}
  {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
  {expOut : HwBytes} {code : Nat} {out : HwBytes}
  {k' : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
  (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
  (hparty_eq : st'.party = st.party) (hklr' : st'.kyberLastResort = [(1#32, k', seen')])
  (hsame_paths : ∀ f ∈ encodeDirFor W aA aB st,
    ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1)
  (hin : InputsForKg c d i)
include hpeer hparty_eq hklr' hsame_paths hin

theorem scrubDir_after_ok {cmd : Cmd} {refExtra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hreg_refExtra : RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_cbun : RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files)
      (filesOf i.files)
      (.exited 0 expOut (filesOf ((pqInputsFor W aA aB st cmd refExtra coins stdin).files ++ encodeDirFor W aA aB st')))
      (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := hparty_eq.symm ▸ hpeer
  have hdeq_scrub := dirReadEquiv_scrubDir_encodeDirFor W aA aB hpeer' hdeq_out fun _ hsc hsb =>
    filesOf_pqInputsFor_append_clean W aA aB cmd (regularFileList_encodeDirFor W aA aB st hpeer).1
      (regularFileList_encodeDirFor W aA aB st' hpeer').1 hsame_paths hreg_refExtra hhead_refExtra hsc hsb
  exact ⟨hcode.symm, hout.symm,
    dirReadEquiv_trans hdeq_scrub (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st' hpeer' hklr'),
    scrubDir_public_eq_of_outcome hin hreg_cbun hhead_cbun fun p hp => (hpub_out p hp).2⟩

theorem scrubDir_after_ok_noExtra {cmd : Cmd} {coins stdin : HwBytes} (hbun : c.bundle = [])
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor W aA aB st cmd [] coins stdin).files)
      (filesOf i.files)
      (.exited 0 expOut (filesOf ((pqInputsFor W aA aB st cmd [] coins stdin).files ++ encodeDirFor W aA aB st')))
      (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path :=
  scrubDir_after_ok W aA aB hpeer hparty_eq hklr' hsame_paths hin (fun _ h => by cases h)
    (fun _ h => by cases h) (hbun ▸ fun _ h => by cases h) (hbun ▸ fun _ h => by cases h) hodeq

theorem scrubDir_after_nomatch_ok {body : HwBytes} {rc : BitVec 256} {o₁ : Outcome}
    (hbun : c.bundle = [])
    (hagree : Outcome.AgreeExcept (sessionFile (addrOfParty aA aB st.party.other)) o₁
      (.exited 0 expOut (filesOf ((pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files ++ encodeDirFor W aA aB st'))))
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files) o₁ (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    ∃ d₀ : DirectorySnapshot,
      (∀ q, samePath q (sessionFile (addrOfParty aA aB st.party.other)) = false → scrubDir files q = d₀ q) ∧
      DirReadEquiv d₀ (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
      ∀ path, isPublicPath path = true → d₀ path = d path := by
  cases o₁ with
  | aborted => cases hagree
  | exited c₁ out₁ fs₁ =>
    obtain ⟨rfl, rfl, hfs₁⟩ := hagree
    obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
    have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := hparty_eq.symm ▸ hpeer
    let sp := sessionFile (addrOfParty aA aB st.party.other)
    let d₀ : DirectorySnapshot := fun p =>
      if samePath p sp then filesOf (encodeDirFor W aA aB st') p else scrubDir files p
    have hsp_np := normalizePath_sessionFile_of_valid hpeer
    have hfs_eq : ∀ p, samePath p sp = false →
        fs₁ p = filesOf ((pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files ++ encodeDirFor W aA aB st') p :=
      fun p hsp => hfs₁ p (beq_eq_false_iff_ne.mp hsp)
    have hclean := fun p hsc hsb => filesOf_pqInputsFor_append_clean W aA aB
      (.recv (addrOfParty aA aB st.party.other))
      (stdin := wirePrekey :: body) (coins := CryptoGames.HMAC.keyToBytes32 rc)
      (regularFileList_encodeDirFor W aA aB st hpeer).1
      (regularFileList_encodeDirFor W aA aB st' hpeer').1 hsame_paths
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim) (p := p) hsc hsb
    have hdeq_d₀ : DirReadEquiv d₀ (filesOf (encodeDirFor W aA aB st')) := by
      let ref' : DirectorySnapshot := fun p =>
        if samePath p sp then filesOf (encodeDirFor W aA aB st') p else fs₁ p
      have hdeq_ref : DirReadEquiv ref' (fun p => if samePath p sp then filesOf (encodeDirFor W aA aB st') p else files p) :=
        ⟨fun p hnpub hnbk => by dsimp only [ref']; split_ifs <;> first | rfl | exact hdeq_out.1 p hnpub hnbk,
         fun id => by
           have hne : Arm64.normalizePath (baseKeysFile id) ≠ Arm64.normalizePath sp := by rw [norm_baseKeysFile, hsp_np]; simp
           simp only [ref', samePath, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hdeq_out.2 id⟩
      have hd₀_scrub : d₀ = scrubDir (fun p => if samePath p sp then filesOf (encodeDirFor W aA aB st') p else files p) := by
        funext p; dsimp only [d₀]; unfold scrubDir
        by_cases hsp : samePath p sp = true
        · simp only [hsp, ↓reduceIte]
          have hscF : samePath p coinsFile = false := beq_false_of_ne fun heq => by
            have := (beq_iff_eq.mp hsp).symm.trans (heq.trans (by decide : Arm64.normalizePath coinsFile = ["coins"]))
            rw [hsp_np] at this; exact absurd (List.cons.inj this).1 (by decide)
          have hsbF : ((Arm64.normalizePath p).head? == some bundleDir) = false := by
            rw [beq_iff_eq.mp hsp, hsp_np]; rfl
          simp [hscF, hsbF]
        · simp [hsp]
      rw [hd₀_scrub]
      refine dirReadEquiv_scrubDir_encodeDirFor W aA aB hpeer' hdeq_ref fun p hsc hsb => ?_
      dsimp only [ref']; by_cases hsp : samePath p sp = true
      · simp [hsp]
      · have hspF := Bool.eq_false_iff.mpr hsp; simp only [hspF, Bool.false_eq_true, ↓reduceIte]
        rw [hfs_eq p hspF]; exact hclean p hsc hsb
    refine ⟨hcode.symm, hout.symm, d₀,
      fun q hq => by dsimp only [d₀, sp]; simp only [hq, Bool.false_eq_true, ↓reduceIte],
      dirReadEquiv_trans hdeq_d₀ (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st' hpeer' hklr'),
      fun path hpub => ?_⟩
    have hspF : samePath path sp = false := beq_false_of_ne fun heq => by
      have := congrArg List.head? heq; rw [head_of_isPublicPath hpub, hsp_np] at this
      exact absurd (Option.some.inj this) (by decide)
    dsimp only [d₀]; simp only [hspF, Bool.false_eq_true, ↓reduceIte]
    exact scrubDir_public_eq_of_outcome hin (by rw [hbun]; exact fun _ h => (List.not_mem_nil h).elim)
      (by rw [hbun]; exact fun _ h => (List.not_mem_nil h).elim) (fun p hp => (hpub_out p hp).2) path hpub

end ScrubAfterOk

theorem same_paths_of_session_update (W : PEParams) (aA aB : Address) (st st' : PqParty)
    (hp : st'.party = st.party) (hpid : st'.peerId = st.peerId)
    (hsess : st.session = none ∨ st'.session.isSome = true)
    (hsig : st'.signed.map Prod.fst = st.signed.map Prod.fst)
    (hot : st'.oneTime.map Prod.fst = st.oneTime.map Prod.fst)
    (hkot : st'.kyberOneTime.map Prod.fst = st.kyberOneTime.map Prod.fst)
    (hklr : st'.kyberLastResort.map Prod.fst = st.kyberLastResort.map Prod.fst) :
    ∀ f ∈ encodeDirFor W aA aB st,
      ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1 := by
  have hfst : ∀ {α : Type} {l₁ l₂ : List (BitVec 32 × α)} {j : BitVec 32} {v : α},
      l₂.map Prod.fst = l₁.map Prod.fst → (j, v) ∈ l₁ → ∃ v', (j, v') ∈ l₂ := fun heq hm => by
    obtain ⟨⟨_, v'⟩, hm', hj⟩ := List.mem_map.mp (heq ▸ List.mem_map.mpr ⟨_, hm, rfl⟩)
    dsimp only at hj; subst hj; exact ⟨v', hm'⟩
  intro f hf; unfold encodeDirFor at hf ⊢
  simp only [hp, hpid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatten, or_assoc] at hf ⊢
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨j, k⟩, hm, rfl⟩ | ⟨⟨j, k⟩, hm, rfl⟩ |
      ⟨⟨j, k⟩, hm, rfl⟩ | ⟨_, ⟨⟨j, k, s⟩, hm, rfl⟩, hl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨f, by tauto, rfl⟩
  · cases hs0 : st.session <;> simp [hs0] at h
    rcases hsess with h0 | h1; · rw [hs0] at h0; cases h0
    cases hs' : st'.session with
    | none => simp [hs'] at h1
    | some _ => exact ⟨_, by simp only [List.mem_singleton]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [h]⟩
  · obtain ⟨k', hm'⟩ := hfst hsig hm
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j, k'), hm', rfl⟩))))), rfl⟩
  · obtain ⟨k', hm'⟩ := hfst hot hm
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j, k'), hm', rfl⟩)))))), rfl⟩
  · obtain ⟨k', hm'⟩ := hfst hkot hm
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j, k'), hm', rfl⟩))))))), rfl⟩
  · obtain ⟨⟨k', s'⟩, hm'⟩ := hfst hklr hm
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ⟨(j, k', s'), hm', rfl⟩, List.mem_cons_self ..⟩))))))), rfl⟩
    · rw [List.mem_singleton.mp hl']
      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ⟨(j, k', s'), hm', rfl⟩, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩))))))), rfl⟩

/-! ## 5. `PartyInvFor`, `PqBobInvFor`, & Pre-Key Promotion Helpers -/

@[expose] def dummyUnreachedPrimsKg : UnreachedPqxdhPrimitives where
  sigPkGen _ := []
  sigSign _ _ _ := []
  scalarMul _ _ := []
  scalarAdd _ _ := []
  kemKeyGen _ := ([], [])
  pow8 _ := []
  isValidDhTriple _ _ _ := false

theorem partyInvFor_records_eq {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg}
    {p : Participant} {st : PqParty} (h : PartyInvFor interp P ks accepted p st (t.dirs p)) :
    t.records ks p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g :=
  Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf h

theorem partyInvFor_update_session {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d d' : DirectorySnapshot} {k : IdentityKey} {x : RecordExtras}
    {g' : GhostState HwBytes}
    (hinv : PartyInvFor interp P ks accepted p st d) (ht : st.trusts k = true)
    (hreach : (∃ g₀, ReachablePqxdhSessionFor P ks.aliceAddr ks.bobAddr st.me x g₀ ∧
        g₀.party = g'.party ∧ g₀.session = g'.session) ∧ g'.party = st.party)
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      { st with peerId := some k, session := some (x, g') })))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvFor interp P ks accepted p { st with peerId := some k, session := some (x, g') } d' := by
  have hpeer : some k = st.peerId := by
    unfold PqParty.trusts at ht; rw [hinv.peerId_eq] at ht
    simp only [decide_eq_true_eq] at ht; rw [hinv.peerId_eq, ht]
  refine ⟨hinv.party_eq, hinv.me_eq, hpeer.trans hinv.peerId_eq, hinv.signed_eq, hinv.oneTime_len,
    hinv.oneTime_entries, hinv.kyberOneTime_len, hinv.kyberOneTime_entries, hinv.kyberLastResort_inv,
    ?_, hdeq, ?_⟩
  · intro x₁ g₁ hs₁; rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl⟩; exact hreach
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := hinv.public_matches; rw [hc] at hpm
    exact (partyPublicMatches_of_agree_public hpub).mpr hpm

theorem partyInvFor_of_pqInitModel {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {X : UnreachedPqxdhPrimitives}
    {b : PreKeyBundleFields} {tape : List.Vector (BitVec 8) initiateTapeLen} {out : HwBytes}
    (hinv : PartyInvFor interp realPEParams ks accepted p st d)
    (hmod : pqInitModelFor X realPEParams st b tape = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs realPEParams
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    out = [] ∧ PartyInvFor interp realPEParams ks accepted p st' d' := by
  unfold pqInitModelFor pqInitModel at hmod
  cases ht : st.trusts ⟨⟨b.idPub⟩⟩
  · simp [ht] at hmod
  · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
    cases hi : CryptoVerification.E2E.initiateState X realPEParams st.party st.me b tape with
    | none => rw [hi] at hmod; cases hmod
    | some xg =>
      rcases xg with ⟨x, g⟩; rw [hi] at hmod
      rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
      have hgp : g.party = st.party := by
        unfold CryptoVerification.E2E.initiateState at hi
        split at hi <;> [cases hi; (dsimp only at hi; split at hi <;> [cases hi;
          (rcases Option.some.inj hi with ⟨_, rfl⟩; rfl)])]
      exact ⟨rfl, partyInvFor_update_session hinv ht
        ⟨⟨g, ReachablePqxdhSessionFor.initiate X st.party st.me b tape x g hi, rfl, rfl⟩, hgp⟩
        hdeq hpub⟩

/-- Shared `bobDir` one-time key monotonicity across any non-prekey-consuming Bob/Alice step
(replaces the duplicated 154L `bobDir_of_{send,recv}_step_same_keys` proofs in `SlotSend` and `SlotRecvW`). -/
theorem bobDir_of_step_same_keys
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg} {out : HwBytes}
    {files : DirectorySnapshot} {st : PqParty} {peerId' : Option IdentityKey}
    {x : RecordExtras} {g' : GhostState HwBytes}
    (hbo : BobCallAllowedKg ks t c) (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hP_bob : c.party = ks.bob → PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob))
    (hdeq' : c.party = ks.bob →
      DirReadEquiv (scrubDir files)
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          { st with peerId := peerId', session := some (x, g') })))
    {stB : PqParty}
    (hB' : PqBobInvFor interp realPEParams ks accepted (t.after ks c 0 out files).bobOff
      stB ((t.after ks c 0 out files).dirs ks.bob)) :
    (∀ kidx, kidx < ks.nB →
      (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      ∃ stB₀, PqBobInvFor interp realPEParams ks accepted t.bobOff stB₀ (t.dirs ks.bob) ∧
        ∃ ky₀, stB₀.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
    (∀ oidx, oidx < ks.nB →
      (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      ∃ stB₀, PqBobInvFor interp realPEParams ks accepted t.bobOff stB₀ (t.dirs ks.bob) ∧
        ∃ sk₀, stB₀.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) := by
  have hbo_after : (t.after ks c 0 out files).bobOff = t.bobOff := by
    unfold CliTurnKg.after; simp [hnot_nm]
  by_cases hcb : c.party = ks.bob
  · have hboF : t.bobOff = false := by
      cases hb : t.bobOff
      · rfl
      · exact absurd hcb (hbo hb)
    have hP₀ := hP_bob hcb; have hdeq₀ := hdeq' hcb
    rw [hbo_after, hboF] at hB'
    unfold PqBobInvFor at hB'; simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hcb] at hB'
    have hB₀ : PqBobInvFor interp realPEParams ks accepted t.bobOff st (t.dirs ks.bob) := by
      rw [hboF]; unfold PqBobInvFor; simp only [Bool.false_eq_true, ↓reduceIte]; exact hP₀
    have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
    let myB := addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    let peerB := peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    let st' : PqParty := { st with peerId := peerId', session := some (x, g') }
    have hdeq_stB_st' : DirReadEquiv (filesOf (encodeDirForAddrs realPEParams myB peerB stB))
        (filesOf (encodeDirForAddrs realPEParams myB peerB st')) :=
      dirReadEquiv_trans (dirReadEquiv_symm hB'.dir_read_equiv) hdeq₀
    obtain ⟨hsigB, hotB, hkotB, hklrB⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hB'
    obtain ⟨hsig0, hot0, hkot0, hklr0⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hP₀
    have hndB := encodeDirForAddrs_norm_nodup realPEParams myB hpeer stB hsigB hotB hkotB hklrB
    have hnd' := encodeDirForAddrs_norm_nodup realPEParams myB hpeer st' hsig0 hot0 hkot0 hklr0
    have hregB := regularFileList_encodeDirForAddrs realPEParams myB hpeer stB
    have hreg' := regularFileList_encodeDirForAddrs realPEParams myB hpeer st'
    have hslot_ne : ∀ (path : String) (dir : String) (bs : HwBytes),
        (Arm64.normalizePath path).head? = some dir →
        dir ≠ "public" → dir ≠ "last-resort-kyber-pre-keys" → bs ≠ [] →
        (path, bs) ∈ encodeDirForAddrs realPEParams myB peerB stB →
        (path, []) ∈ encodeDirForAddrs realPEParams myB peerB st' → False :=
      fun path _ bs hhd hnp hnb hne hmemB hmem' => by
        have hfo_eq := hdeq_stB_st'.1 path (isPublicPath_false_of_head_ne hhd hnp)
          (not_isBaseKeysPath_of_head_ne hhd hnb)
        rw [filesOf_eq_some_of_mem_nodup hregB hndB hmemB rfl,
            filesOf_eq_some_of_mem_nodup hreg' hnd' hmem' rfl] at hfo_eq
        exact hne (Option.some.inj hfo_eq)
    constructor
    · intro kidx hkidx ⟨ky, hky⟩; refine ⟨st, hB₀, ?_⟩
      have hkot0_e := hP₀.kyberOneTime_entries
      simp only [coinsOfParty, Ne.symm hwf.1, ↓reduceIte] at hkot0_e
      exact (hkot0_e kidx hkidx).elim (⟨_, ·⟩) fun hnone0 =>
        (hslot_ne (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2))) "one-time-kyber-pre-keys"
          (kyberRecordBytes (BitVec.ofNat 32 (kidx + 2)) ky)
          (by rw [norm_oneTimeKyberPreKeyFile]; rfl) (by decide) (by decide)
          (Symbolic.Proofs.Keygen.PqPartyInvN.kyberRecordBytes_ne_nil _ _)
          (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, List.mem_of_getElem? hky, rfl⟩))
          (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, List.mem_of_getElem? hnone0, rfl⟩))).elim
    · intro oidx hoidx ⟨sk, hsk⟩; refine ⟨st, hB₀, ?_⟩
      have hot0_e := hP₀.oneTime_entries
      simp only [coinsOfParty, Ne.symm hwf.1, ↓reduceIte] at hot0_e
      exact (hot0_e oidx hoidx).elim (⟨_, ·⟩) fun hnone0 =>
        (hslot_ne (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1))) "one-time-pre-keys"
          (oneTimeRecordBytes realPEParams.C (BitVec.ofNat 32 (oidx + 1)) sk)
          (by rw [norm_oneTimePreKeyFile]; rfl) (by decide) (by decide)
          (Symbolic.Swarm.CREF.Cli.oneTimeRecordBytes_ne_nil realPEParams.C _ sk)
          (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.mem_of_getElem? hsk, rfl⟩)))
          (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.mem_of_getElem? hnone0, rfl⟩)))).elim
  · have hB₀ : PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) := by
      rw [hbo_after] at hB'; simpa [CliTurnKg.after, Ne.symm hcb] using hB'
    exact ⟨fun _ _ h => ⟨stB, hB₀, h⟩, fun _ _ h => ⟨stB, hB₀, h⟩⟩

theorem not_eligible_of_not_pqFieldsMatch
    {W : PEParams} {aA aB : Address} {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {body : HwBytes} {q : PreKeyFields} {m : PreKeyMessageFields}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (hq : parsePreKey body = some q) (hpre : preKeyOfBody? body = some m)
    (hnomatch : ¬ PqSessionMatches x g m) :
    ¬ EligibleForSessionPromotion (encodeRecordUnderExtras (fun _ => x) g) (wirePrekey :: body) := by
  intro ⟨rr, p, hrec_eq, _, hp_wire, habk⟩
  have hp_q : parsePreKeyWire (wirePrekey :: body) = some q := by
    rw [DY.Libsignal.Composed.Refinement.Cli.ParD3.parsePreKeyWire_wirePrekey_cons]; exact hq
  cases Option.some.inj (hp_q.symm.trans hp_wire)
  have hlen31 := (hwf.1 x g hsess).2.2
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩).length < 2 ^ 63 := by rw [← henc]; omega
  have hrb := Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
    (Symbolic.Swarm.CREF.Cli.pqSession x g) hlt63
  have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (hrec_eq.symm.trans (henc.trans hrb.symm))
  have habk_eq : rr.current.aliceBaseKey = x.aliceBaseKey := congrArg (fun r => r.current.aliceBaseKey) hnp
  have hver4 : g.session.sessionVersion = 4#32 :=
    (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).1.1
  have hqv4 : q.version = 4 := by
    obtain ⟨q₁, hq₁, hv4, _⟩ := DY.Libsignal.Composed.Refinement.Cli.ParD3.preKeyOfBody?_some_inv hpre
    cases Option.some.inj (hq.symm.trans hq₁); exact hv4
  exact hnomatch ((DY.Libsignal.Composed.Refinement.Cli.ParD3.pqFieldsMatch_iff_pqSessionMatches
    x g hq hpre).mp ⟨habk_eq.symm.trans habk, by rw [hver4, hqv4]; rfl⟩)

theorem not_preKeyNoMatchKg_of_records_none {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    (hrec : t.records ks ks.bob = none) : ¬ PreKeyNoMatchKg ks t c := by
  rintro ⟨_, _, _, rec, hrec', _⟩; rw [hrec] at hrec'; cases hrec'

theorem after_bobOff_of_not_preKeyNoMatchKg {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    (hnm : ¬ PreKeyNoMatchKg ks t c) (code : Nat) (out : HwBytes) (files : DirectorySnapshot) :
    (t.after ks c code out files).bobOff = t.bobOff := by
  unfold CliTurnKg.after; simp only [hnm, and_false, decide_false, Bool.or_false]

end Symbolic.Proofs.DyWP.FsBootEnv
