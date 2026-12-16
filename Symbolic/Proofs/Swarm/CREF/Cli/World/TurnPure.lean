/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj

/-!
# CLI Turn Path Scrubbing and `clearSession` Transitions

Proves that `scrub` preserves session and one-time-prekey paths, `CliTurn.clearSession` erases the
target participant's record in `PureCRel` without altering `COpkRelC`, and `leakRecords` agrees with
`records` on the active caller under `ValidCall`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

theorem pureCRecRelH_single {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {p : Participant} {b : HwBytes}
    (h : PureCRecRelH interp r S g ms p b) (hs : SingleSession b) :
    PureCRecRel interp r S g ms p b := by
  rcases h with h | ⟨rr, rfl, hne, _⟩
  · exact h
  · obtain ⟨rr', heq, hp'⟩ := hs
    have hprev := congrArg RecordRec.previous (TR.recordBytes_injective heq)
    simp only [TR.normPending, hp'] at hprev
    exact absurd hprev hne

theorem pureCRecRelH_mono {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {p : Participant} {b : HwBytes}
    (hstep : ∀ c, PureCRecRel interp r S g ms p c → PureCRecRel interp r S g ms' p c)
    (h : PureCRecRelH interp r S g ms p b) :
    PureCRecRelH interp r S g ms' p b :=
  h.elim (fun h1 => .inl (hstep b h1)) (fun ⟨rr, h1, h2, hc⟩ => .inr ⟨rr, h1, h2, hstep _ hc⟩)

section PureCRelProjections
variable {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {who : List Participant} {ok : Nat → Bool}
  {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
  {acc : List MachineEvent} {g : Ghost} {ms : List Move}

theorem _root_.Symbolic.Swarm.CREF.PureCRel.recs
    (h : PureCRel interp r S who ok records sent accepted acc)
    (hc : Clean interp r S who ok g ms acc) :
    ∀ p b, records p = some b →
      (p = r.alice ∨ p = r.bob) ∧ b ≠ [] ∧ PureCRecRelH interp r S g ms p b :=
  (h.clean g ms hc).1.1

theorem _root_.Symbolic.Swarm.CREF.PureCRel.book
    (h : PureCRel interp r S who ok records sent accepted acc)
    (hc : Clean interp r S who ok g ms acc) :
    CBook interp r S g ms sent accepted acc :=
  (h.clean g ms hc).1.2.1

theorem _root_.Symbolic.Swarm.CREF.PureCRel.hist
    (h : PureCRel interp r S who ok records sent accepted acc)
    (hc : Clean interp r S who ok g ms acc) :
    CHist interp r S g ms :=
  (h.clean g ms hc).1.2.2.1

theorem _root_.Symbolic.Swarm.CREF.PureCRel.bks
    (h : PureCRel interp r S who ok records sent accepted acc)
    (hc : Clean interp r S who ok g ms acc) :
    BobRecordBaseKeyInSession interp r S g ms records :=
  (h.clean g ms hc).2

end PureCRelProjections

theorem pureBobKyberNone_empty (r : ProtocolSetup) : PureBobKyberNone r (fun _ => none) :=
  fun _ h => nomatch h

private theorem erase_some {α : Type} {f : Participant → Option α} {p q : Participant} {a : α}
    (h : (if q = p then none else f q) = some a) : f q = some a := by
  split at h <;> first | cases h | exact h

theorem pureCRel_eraseRecord {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {acc : List MachineEvent} (p : Participant)
    (h : PureCRel interp r S who ok records sent accepted acc) :
    PureCRel interp r S who ok (fun q => if q = p then none else records q) sent accepted acc where
  oooAll := fun q b hqb => h.oooAll q b (erase_some hqb)
  sendsFit := h.sendsFit
  bka := fun rr hrec => h.bka rr (erase_some hrec)
  bkn := fun rr hrec => h.bkn rr (erase_some hrec)
  clean := fun g ms hc =>
    let ⟨h1, h2⟩ := h.clean g ms hc
    ⟨⟨fun q b hqb => h1.1 q b (erase_some hqb), h1.2⟩, fun rr hrec => h2 rr (erase_some hrec)⟩

end

section

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (filesOf fsView identityFile signedPreKeyFile
  oneTimePreKeyFile lastResortKyberPreKeyFile baseKeysFile)
open DY.Libsignal.Composed.Refinement.Cli (CliTurn initDirs commonFiles bobPreKeyFiles
  sessionPathOf peerOf peerNameOf)

set_option linter.auxLemma false in
private theorem splitSlash_go_cons_ne {c : Char} (cur rest : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  delta AsmCore.splitSlash.go AsmCore.splitSlash.go._f AsmCore.splitSlash.go.match_1
  dsimp only [List.brecOn, List.brecOn.go, List.casesOn]
  split_ifs with h
  · exact absurd h hc
  · rfl

private theorem splitSlash_go_append_slash :
    ∀ (pref cur cs : List Char), '/' ∉ pref →
      AsmCore.splitSlash.go cur (pref ++ '/' :: cs) =
        String.ofList (cur.reverse ++ pref) :: AsmCore.splitSlash.go [] cs
  | [], _, _, _ => by rw [List.nil_append, List.append_nil]; rfl
  | c :: pref, cur, cs, h => by
    rw [List.cons_append,
      splitSlash_go_cons_ne cur _ (fun heq => h (heq ▸ List.mem_cons_self ..)),
      splitSlash_go_append_slash pref (c :: cur) cs (fun hm => h (List.mem_cons_of_mem _ hm))]
    simp [List.reverse_cons, List.append_assoc]

theorem normalizePath_head_slash (dir rest : String)
    (hno : '/' ∉ dir.toList) (hne : (!dir.isEmpty && dir != ".") = true) :
    (Arm64.normalizePath ((dir ++ "/") ++ rest)).head? = some dir := by
  have hsplit : Arm64.splitSlash ((dir ++ "/") ++ rest) =
      dir :: AsmCore.splitSlash.go [] rest.toList := by
    unfold Arm64.splitSlash
    simpa [String.toList_append] using splitSlash_go_append_slash dir.toList [] rest.toList hno
  simp [Arm64.normalizePath, hsplit, hne]

private theorem head?_of_mem_nonEmptyPrefixes :
    ∀ {segs pref : Arm64.FsPath},
      pref ∈ Arm64.FsPath.nonEmptyPrefixes segs → pref.head? = segs.head?
  | [], _, h => nomatch h
  | s :: rest, pref, h => by
    change pref ∈ [s] :: (Arm64.FsPath.nonEmptyPrefixes rest).map (s :: ·) at h
    rw [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨_, _, rfl⟩ <;> rfl

private theorem entries_foldl_anc_of_head_ne {target : Arm64.FsPath} {d : String}
    (ht : target.head? = some d) :
    ∀ (prefs : List Arm64.FsPath) (fs : Arm64.FsState),
      (∀ pref ∈ prefs, pref.head? ≠ some d) →
      (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries target =
        fs.entries target
  | [], _, _ => rfl
  | pref :: prefs, fs, hne => by
    have hne0 : target ≠ pref := fun heq => hne pref (List.mem_cons_self ..) (heq ▸ ht)
    rw [List.foldl_cons,
      entries_foldl_anc_of_head_ne ht prefs _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    simp [Arm64.FsState.setEntry, hne0]

private theorem entries_foldl_files_of_head_ne {target : Arm64.FsPath} {d : String}
    (ht : target.head? = some d) :
    ∀ (files : List (String × HwBytes)) (fs : Arm64.FsState),
      (∀ f ∈ files, (Arm64.normalizePath f.1).head? ≠ some d) →
      (files.foldl (fun fs (p, bs) =>
        let withAnc := ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs
        withAnc.setFile p (some (.file bs))) fs).entries target = fs.entries target
  | [], _, _ => rfl
  | (p, bs) :: rest, fs, hne => by
    have hp_ne : (Arm64.normalizePath p).head? ≠ some d := hne (p, bs) (List.mem_cons_self ..)
    have hfile_ne : (target == Arm64.normalizePath p) = false :=
      beq_false_of_ne fun heq => hp_ne (heq ▸ ht)
    rw [List.foldl_cons,
      entries_foldl_files_of_head_ne ht rest _ (fun f hf => hne f (List.mem_cons_of_mem _ hf))]
    simp only [Arm64.FsState.setFile, Arm64.FsState.setEntry, hfile_ne]
    exact entries_foldl_anc_of_head_ne ht _ fs fun pref hpref => by
      rw [head?_of_mem_nonEmptyPrefixes (List.dropLast_subset _ hpref)]; exact hp_ne

private theorem filesOf_eq_none_of_head_ne {files : List (String × HwBytes)} {p d : String}
    (hp : (Arm64.normalizePath p).head? = some d)
    (hfiles : ∀ f ∈ files, (Arm64.normalizePath f.1).head? ≠ some d) :
    filesOf files p = none := by
  unfold filesOf fsView; split
  · rfl
  · have hne_empty : (Arm64.normalizePath p).isEmpty = false := by
      cases hn : Arm64.normalizePath p with | nil => rw [hn] at hp; cases hp | cons _ _ => rfl
    simp only [Arm64.FsState.files, Arm64.FsState.getEntry, hne_empty, Bool.false_eq_true,
      ↓reduceIte, Arm64.Process.initFsState, Arm64.FsState.setFd, List.foldl_nil]
    rw [entries_foldl_files_of_head_ne hp files ({} : Arm64.FsState) hfiles]
    simp [hne_empty]

theorem normalizePath_sessionPathOf_head (r : ProtocolSetup) (p : Participant) :
    (Arm64.normalizePath (sessionPathOf r p)).head? = some "sessions" :=
  normalizePath_head_slash "sessions" (peerOf r p).text (by decide) (by decide)

theorem normalizePath_oneTimePreKeyFile_head (id : BitVec 32) :
    (Arm64.normalizePath (oneTimePreKeyFile id)).head? = some "one-time-pre-keys" :=
  normalizePath_head_slash "one-time-pre-keys" (toString id.toNat) (by decide) (by decide)

private theorem commonFiles_head_ne_sessions (interp : ExternInterpretation) (r : ProtocolSetup)
    (p : Participant) :
    ∀ f ∈ commonFiles interp r p, (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
  intro f hf
  simp only [commonFiles, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · rw [show identityFile (peerNameOf r p) = ("identities" ++ "/") ++ peerNameOf r p from rfl,
      normalizePath_head_slash "identities" _ (by decide) (by decide)]
    decide

private theorem bobPreKeyFiles_head_ne_sessions (interp : ExternInterpretation)
    (r : ProtocolSetup) :
    ∀ f ∈ bobPreKeyFiles interp r, (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [show signedPreKeyFile r.spkId = ("signed-pre-keys" ++ "/") ++ toString r.spkId.toNat
          from rfl, normalizePath_head_slash "signed-pre-keys" _ (by decide) (by decide)]
      decide
    · rw [show lastResortKyberPreKeyFile r.kpkId =
          ("last-resort-kyber-pre-keys" ++ "/") ++ toString r.kpkId.toNat from rfl,
        normalizePath_head_slash "last-resort-kyber-pre-keys" _ (by decide) (by decide)]
      decide
    · rw [show baseKeysFile r.kpkId =
          ("last-resort-kyber-pre-keys" ++ "/") ++ (toString r.kpkId.toNat ++ ".base-keys") from rfl,
        normalizePath_head_slash "last-resort-kyber-pre-keys" _ (by decide) (by decide)]
      decide
  · cases hw : r.withOpk
    · simp [hw] at hf
    · simp only [hw, ↓reduceIte, List.mem_singleton] at hf; subst hf
      rw [normalizePath_oneTimePreKeyFile_head]; decide

private theorem initDirs_sessionPathOf_eq_none (interp : ExternInterpretation) (r : ProtocolSetup)
    (p q : Participant) :
    initDirs interp r p (sessionPathOf r q) = none := by
  unfold initDirs; split
  · exact filesOf_eq_none_of_head_ne (normalizePath_sessionPathOf_head r q)
      (commonFiles_head_ne_sessions interp r p)
  · split
    · exact filesOf_eq_none_of_head_ne (normalizePath_sessionPathOf_head r q) fun f hf =>
        (List.mem_append.mp hf).elim (commonFiles_head_ne_sessions interp r p f)
          (bobPreKeyFiles_head_ne_sessions interp r f)
    · rfl

@[simp] theorem cliInit_records_eq_none (interp : ExternInterpretation) (r : ProtocolSetup) :
    (CliTurn.init (initDirs interp r)).records r = fun _ => none := by
  funext p; unfold CliTurn.init CliTurn.records; simp [initDirs_sessionPathOf_eq_none]

@[simp] theorem cliInit_leakRecords_eq_none (interp : ExternInterpretation) (r : ProtocolSetup) :
    (CliTurn.init (initDirs interp r)).leakRecords r = fun _ => none := by
  funext p; unfold CliTurn.leakRecords; rw [cliInit_records_eq_none]; simp [CliTurn.init]

end

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (coinsFile bundleDir oneTimePreKeyFile)
open DY.Libsignal.Composed.Refinement.Cli (CliCall CliTurn SamePath scrub sessionPathOf
  ValidCall samePath_oneTimePreKeyFile_sessionPathOf)

@[simp] theorem samePath_refl (p : String) : SamePath p p = true :=
  beq_self_eq_true _

private theorem scrub_of_head (d : String → Option HwBytes) {p dir : String}
    (hhead : (Arm64.normalizePath p).head? = some dir) (hnc : dir ≠ "coins")
    (hnb : (some dir == some bundleDir) = false) :
    scrub d p = d p := by
  have h1 : SamePath p coinsFile = false := by
    unfold SamePath; apply beq_eq_false_iff_ne.mpr; intro heq
    have hc : (Arm64.normalizePath coinsFile).head? = some "coins" := by decide
    rw [heq, hc] at hhead; exact hnc (Option.some.inj hhead).symm
  unfold scrub; simp [h1, hhead, hnb]

@[simp] theorem scrub_sessionPathOf (d : String → Option HwBytes) (r : ProtocolSetup)
    (p : Participant) : scrub d (sessionPathOf r p) = d (sessionPathOf r p) :=
  scrub_of_head d (normalizePath_sessionPathOf_head r p) (by decide) (by decide)

@[simp] theorem scrub_oneTimePreKeyFile (d : String → Option HwBytes) (id : BitVec 32) :
    scrub d (oneTimePreKeyFile id) = d (oneTimePreKeyFile id) :=
  scrub_of_head d (normalizePath_oneTimePreKeyFile_head id) (by decide) (by decide)

theorem clearSession_records (t : CliTurn) (r : ProtocolSetup) (p : Participant) :
    (t.clearSession r p).records r = fun q => if q = p then none else t.records r q := by
  funext q; by_cases hqp : q = p
  · subst hqp; simp [CliTurn.records, CliTurn.clearSession, samePath_refl]
  · simp [CliTurn.records, CliTurn.clearSession, hqp]

theorem clearSession_leakRecords (t : CliTurn) (r : ProtocolSetup) (p : Participant) :
    (t.clearSession r p).leakRecords r = fun q => if q = p then none else t.leakRecords r q := by
  funext q; unfold CliTurn.leakRecords; rw [clearSession_records]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp only [hqp, ↓reduceIte, CliTurn.clearSession]
    by_cases hqb : q = r.bob
    · subst hqb; simp [Ne.symm hqp]
    · simp [hqb]

@[simp] theorem clearSession_opkUsed (t : CliTurn) (r : ProtocolSetup) (p : Participant) :
    (t.clearSession r p).opkUsed r = t.opkUsed r := by
  unfold CliTurn.opkUsed CliTurn.clearSession; dsimp only
  by_cases hbp : r.bob = p
  · subst hbp; simp [samePath_oneTimePreKeyFile_sessionPathOf]
  · simp [hbp]

@[simp] theorem clearSession_sent (t : CliTurn) (r : ProtocolSetup) (p : Participant) :
    (t.clearSession r p).sent = t.sent := rfl

theorem pureCRel_clearSession {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t : CliTurn} {accepted : List HwBytes} {acc : List MachineEvent} (p : Participant)
    (hrel : PureCRel interp r S who ok (t.leakRecords r) t.sent accepted acc) :
    PureCRel interp r S who ok ((t.clearSession r p).leakRecords r) (t.clearSession r p).sent
      accepted acc := by
  rw [clearSession_leakRecords, clearSession_sent]; exact pureCRel_eraseRecord p hrel

theorem cOpkRelC_clearSession {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t : CliTurn} {acc : List MachineEvent} (p : Participant)
    (hopk : COpkRelC interp r S who ok (t.opkUsed r) acc) :
    COpkRelC interp r S who ok ((t.clearSession r p).opkUsed r) acc := by
  rw [clearSession_opkUsed]; exact hopk

theorem leakRecords_eq_records_of_bobOff_false {t : CliTurn} (r : ProtocolSetup)
    (hoff : t.bobOff = false) : t.leakRecords r = t.records r := by
  funext p; simp [CliTurn.leakRecords, hoff]

/-- On any guarded `ValidCall`, `t.leakRecords r c.party = t.records r c.party` because
`BobCallAllowed` prevents Bob from being called when `t.bobOff = true`. -/
theorem leakRecords_party_eq_of_cliNextCall {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} (hnext : ValidCall interp r t c) :
    t.leakRecords r c.party = t.records r c.party := by
  unfold CliTurn.leakRecords; split
  · rename_i h; exact absurd h.2 (hnext.2.2.2.1 h.1)
  · rfl

end

end

end Symbolic.Swarm.CREF.CliPure
