/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# CLI Filesystem Key Discipline & `filesOf` Last-Write-Wins Characterization (`FsEquiv`)

Pure `LibsignalBinary`-only helpers establishing:
* `isCliFsKeyBool`: decidable classifier for valid CLI file paths;
* `filesLookup`, `filesOf_eq_filesLookup`, `filesOf_append_cliKeys`: last-write-wins
  characterization of `filesOf`;
* `norm_*` path-normalization lemmas and `encodeDir_keys_valid`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.FsEquiv

open CryptoGames (Party)
open CryptoVerification.E2E (Bytes PEParams partyAddressName)
open CryptoVerification.SignalSession (
  PqParty baseKeysFile encodeDir filesOf fsView identityFile
  lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile
  partyAddress sessionFile signedPreKeyFile stdioPaths
)

/-! ## 1. Valid CLI File Keys (`isCliFsKeyBool`) -/

def cliRootFiles : List String :=
  ["address", "identity-key-pair", "registration-id", "coins"]

def cliSubDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

def cliPublicFiles : List String := ["identity-key", "registration-id"]

def cliPublicSubDirs : List String :=
  ["signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

def isCliFsKeyBool : Arm64.FsPath → Bool
  | [r] => cliRootFiles.contains r
  | ["public", r] => cliPublicFiles.contains r
  | [d, _] => cliSubDirs.contains d
  | ["public", d, _] => cliPublicSubDirs.contains d
  | _ => false

def isBundleKeyBool : Arm64.FsPath → Bool
  | ["bundle", _] => true
  | _ => false

private theorem isCliFsKeyBool_nonEmpty {k : Arm64.FsPath}
    (hk : isCliFsKeyBool k = true) : k.isEmpty = false := by
  cases k with | nil => cases hk | cons _ _ => rfl

private theorem isCliFsKeyBool_not_stdio {p : String}
    (hp : isCliFsKeyBool (Arm64.normalizePath p) = true) :
    Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath := by
  have hst : stdioPaths.map Arm64.normalizePath =
      [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide
  rw [hst]; intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h <;> rw [h] at hp <;> cases hp

private theorem isCliFsKeyBool_not_dropLast_prefix {k k' : Arm64.FsPath}
    (hk : isCliFsKeyBool k = true) (hk' : isCliFsKeyBool k' = true) :
    k ∉ (Arm64.FsPath.nonEmptyPrefixes k').dropLast := by
  rcases k' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · cases hk'
  · simp [Arm64.FsPath.nonEmptyPrefixes]
  · change k ∉ [[a]]; intro hmem; simp only [List.mem_singleton] at hmem; subst hmem
    unfold isCliFsKeyBool at hk hk'
    have ha : a = "address" ∨ a = "identity-key-pair" ∨ a = "registration-id" ∨ a = "coins" := by
      simpa [cliRootFiles] using hk
    rcases ha with rfl | rfl | rfl | rfl <;> cases hk'
  · by_cases ha : a = "public"
    · subst ha; change k ∉ [["public"], ["public", b]]
      intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · cases hk
      · unfold isCliFsKeyBool at hk hk'
        have hb : b = "identity-key" ∨ b = "registration-id" := by simpa [cliPublicFiles] using hk
        rcases hb with rfl | rfl <;> cases hk'
    · unfold isCliFsKeyBool at hk'; simp [ha] at hk'
  · cases hk'

/-! ## 2. `filesFold` Characterization & `filesOf_eq_filesLookup` -/

private def addFileEntry (fs : Arm64.FsState) (e : String × Bytes) : Arm64.FsState :=
  (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile e.1 (some (.file e.2))

private def filesFold (files : List (String × Bytes)) (fs : Arm64.FsState) : Arm64.FsState :=
  files.foldl addFileEntry fs

private theorem setEntry_entries_ne (fs : Arm64.FsState) (p q : Arm64.FsPath)
    (v : Option Arm64.FsEntry) (hne : q ≠ p) : (fs.setEntry p v).entries q = fs.entries q := by
  simp [Arm64.FsState.setEntry, hne]

private theorem foldl_setDir_ne (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (hnot : k ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = fs.entries k := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldl_cons, ih _ (fun h => hnot (List.mem_cons_of_mem hd h)),
      setEntry_entries_ne _ _ _ _ (fun h => hnot (by simp [h]))]

private theorem foldl_setDir_mem (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hmem : k ∈ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = some .dir := by
  induction prefs generalizing fs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.foldl_cons]
    by_cases htl : k ∈ tl
    · exact ih _ htl
    · obtain rfl : k = hd := (List.mem_cons.mp hmem).resolve_right htl
      rw [foldl_setDir_ne _ _ k htl]; simp [Arm64.FsState.setEntry]

/-- Last-write-wins lookup on a file list by normalized path. -/
def filesLookup : List (String × Bytes) → Arm64.FsPath → Option Bytes
  | [], _ => none
  | (p, bs) :: rest, np =>
    match filesLookup rest np with
    | some v => some v
    | none => if Arm64.normalizePath p == np then some bs else none

theorem filesLookup_append (l₁ l₂ : List (String × Bytes)) (np : Arm64.FsPath) :
    filesLookup (l₁ ++ l₂) np =
      match filesLookup l₂ np with
      | some v => some v
      | none => filesLookup l₁ np := by
  induction l₁ with
  | nil => simp only [List.nil_append, filesLookup]; cases filesLookup l₂ np <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, bs⟩; simp only [List.cons_append, filesLookup, ih]
    cases filesLookup l₂ np <;> rfl

private theorem filesFold_entries_cliKey (files : List (String × Bytes))
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (fs : Arm64.FsState) {k : Arm64.FsPath} (hk : isCliFsKeyBool k = true) :
    (filesFold files fs).entries k =
      match filesLookup files k with
      | some bs => some (.file bs)
      | none => fs.entries k := by
  induction files generalizing fs with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p, bs⟩
    have hp := hkeys (p, bs) List.mem_cons_self
    unfold filesFold at ih ⊢
    rw [List.foldl_cons, ih (fun f hf => hkeys f (List.mem_cons_of_mem _ hf))]
    simp only [filesLookup]
    cases filesLookup rest k with
    | some v => rfl
    | none =>
      by_cases hEq : Arm64.normalizePath p = k
      · simp only [hEq, beq_self_eq_true, ↓reduceIte]; unfold addFileEntry
        rw [← hEq]; simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]; unfold addFileEntry
        rw [Arm64.FsState.setFile, setEntry_entries_ne _ _ _ _ (Ne.symm hEq),
          foldl_setDir_ne _ _ k (isCliFsKeyBool_not_dropLast_prefix hk hp)]

private theorem filesFold_entries_not_cliKey_empty (files : List (String × Bytes))
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (fs : Arm64.FsState) {k : Arm64.FsPath} (hk : isCliFsKeyBool k = false)
    (hfs : ∀ bs, fs.entries k ≠ some (.file bs)) :
    ∀ bs, (filesFold files fs).entries k ≠ some (.file bs) := by
  induction files generalizing fs with
  | nil => exact hfs
  | cons e rest ih =>
    rcases e with ⟨p, bs0⟩
    have hp := hkeys (p, bs0) List.mem_cons_self
    unfold filesFold at ih ⊢; rw [List.foldl_cons]
    refine ih (fun f hf => hkeys f (List.mem_cons_of_mem _ hf)) _ fun bs => ?_
    have hne : k ≠ Arm64.normalizePath p := fun h => by rw [h, hp] at hk; cases hk
    unfold addFileEntry; rw [Arm64.FsState.setFile, setEntry_entries_ne _ _ _ _ hne]
    by_cases hmem : k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast
    · rw [foldl_setDir_mem _ _ hmem]; simp
    · rw [foldl_setDir_ne _ _ k hmem]; exact hfs bs

theorem filesOf_eq_filesLookup {files : List (String × Bytes)}
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    {p : String} (hp : isCliFsKeyBool (Arm64.normalizePath p) = true) :
    filesOf files p = filesLookup files (Arm64.normalizePath p) := by
  unfold filesOf fsView
  simp only [isCliFsKeyBool_not_stdio hp, ↓reduceIte, Arm64.FsState.files,
    Arm64.FsState.getEntry, isCliFsKeyBool_nonEmpty hp, Bool.false_eq_true]
  change (match (filesFold files {}).entries (Arm64.normalizePath p) with
    | some (.file bs) => some bs | _ => none) = _
  rw [filesFold_entries_cliKey files hkeys {} hp]
  cases filesLookup files (Arm64.normalizePath p) with
  | some v => rfl
  | none =>
    have hne : ({} : Arm64.FsState).entries (Arm64.normalizePath p) = none := by
      change (if (Arm64.normalizePath p).isEmpty then some Arm64.FsEntry.dir else none) = none
      rw [isCliFsKeyBool_nonEmpty hp]; rfl
    rw [hne]

private theorem filesOf_eq_none_of_not_cliKey {files : List (String × Bytes)}
    (hkeys : ∀ f ∈ files, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    {p : String} (hp : isCliFsKeyBool (Arm64.normalizePath p) = false) :
    filesOf files p = none := by
  unfold filesOf fsView; split
  · rfl
  · simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
    have hnf := filesFold_entries_not_cliKey_empty files hkeys {} hp
      (fun bs => by change (if (Arm64.normalizePath p).isEmpty then _ else _) ≠ _; split <;> simp)
    change (match (if (Arm64.normalizePath p).isEmpty then some .dir
        else (filesFold files {}).entries (Arm64.normalizePath p)) with
      | some (.file bs) => some bs | _ => none) = none
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · simp only [hemp]
      cases h : (filesFold files {}).entries (Arm64.normalizePath p) with
      | none => rfl
      | some e => cases e with | dir => rfl | file bs => exact absurd h (hnf bs)

theorem filesOf_append_cliKeys {a b : List (String × Bytes)}
    (ha : ∀ f ∈ a, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (hb : ∀ f ∈ b, isCliFsKeyBool (Arm64.normalizePath f.1) = true)
    (p : String) :
    filesOf (a ++ b) p =
      match filesOf b p with
      | some v => some v
      | none => filesOf a p := by
  have hab : ∀ f ∈ a ++ b, isCliFsKeyBool (Arm64.normalizePath f.1) = true := fun f hf =>
    (List.mem_append.mp hf).elim (ha f) (hb f)
  cases hp : isCliFsKeyBool (Arm64.normalizePath p) with
  | true =>
    rw [filesOf_eq_filesLookup hab hp, filesOf_eq_filesLookup hb hp,
      filesOf_eq_filesLookup ha hp, filesLookup_append]; rfl
  | false =>
    rw [filesOf_eq_none_of_not_cliKey hab hp, filesOf_eq_none_of_not_cliKey hb hp,
      filesOf_eq_none_of_not_cliKey ha hp]

/-! ## 3. Path Normalization & `encodeDir_keys_valid` -/

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: cs) = AsmCore.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq; injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq; injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_prefix (cur pref rest : List Char) (h : ∀ c ∈ pref, c ≠ '/') :
    AsmCore.splitSlash.go cur (pref ++ rest) = AsmCore.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c tl ih =>
    rw [List.cons_append, splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
      ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [AsmCore.splitSlash.go]
  | cons c tl ih =>
    rw [splitSlash_go_cons_ne cur tl (h c List.mem_cons_self),
      ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem toString_nat_chars (a : Nat) :
    (∀ c ∈ (toString a).toList, c ≠ '/') ∧ (toString a).isEmpty = false ∧ toString a ≠ "." := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  refine ⟨fun c hc heq => (by have hd := hdig c hc; subst heq; cases hd), ?_, ?_⟩
  · cases h : (toString a).isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h
      exact absurd (congrArg String.toList h) (hl ▸ Nat.toDigits_ne_nil)
  · intro heq; exact absurd (hdig '.' (by rw [heq]; decide)) (by decide)

private theorem normalizePath_two_seg (dir seg : String)
    (hd_sl : ∀ c ∈ dir.toList, c ≠ '/') (hs_sl : ∀ c ∈ seg.toList, c ≠ '/')
    (hd_keep : (!dir.isEmpty && dir != ".") = true)
    (hs_keep : (!seg.isEmpty && seg != ".") = true) :
    Arm64.normalizePath (dir ++ "/" ++ seg) = [dir, seg] := by
  have hgo : Arm64.splitSlash (dir ++ "/" ++ seg) = [dir, seg] := by
    unfold Arm64.splitSlash; simp only [String.toList_append]
    rw [show "/".toList = ['/'] by decide]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd_sl]
    change String.ofList (dir.toList.reverse ++ []).reverse ::
      AsmCore.splitSlash.go [] seg.toList = [dir, seg]
    rw [splitSlash_go_no_slash [] seg.toList hs_sl]
    simp only [List.append_nil, List.reverse_nil, List.nil_append,
      List.reverse_reverse, String.ofList_toList]
  unfold Arm64.normalizePath; rw [hgo]
  simp only [List.filter_cons, List.filter_nil, hd_keep, hs_keep, ↓reduceIte]

private theorem normalizePath_sub_nat (dir : String)
    (hd_sl : ∀ c ∈ dir.toList, c ≠ '/')
    (hd_keep : (!dir.isEmpty && dir != ".") = true) (a : Nat) :
    Arm64.normalizePath (dir ++ "/" ++ toString a) = [dir, toString a] := by
  obtain ⟨hsl, hemp, hdot⟩ := toString_nat_chars a
  exact normalizePath_two_seg dir (toString a) hd_sl hsl hd_keep
    (by simp only [hemp, Bool.not_false, Bool.true_and, bne_iff_ne]; exact hdot)

private theorem no_slash_of_all {s : String} (h : s.toList.all (fun c => c != '/') = true) :
    ∀ c ∈ s.toList, c ≠ '/' := fun c hc =>
  bne_iff_ne.mp (List.all_eq_true.mp h c hc)

theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
  unfold signedPreKeyFile
  rw [show "signed-pre-keys/" ++ toString i.toNat = "signed-pre-keys" ++ "/" ++ toString i.toNat by simp]
  exact normalizePath_sub_nat "signed-pre-keys" (no_slash_of_all (by decide)) (by decide) i.toNat

theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
  unfold oneTimePreKeyFile
  rw [show "one-time-pre-keys/" ++ toString i.toNat = "one-time-pre-keys" ++ "/" ++ toString i.toNat by simp]
  exact normalizePath_sub_nat "one-time-pre-keys" (no_slash_of_all (by decide)) (by decide) i.toNat

theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) = ["one-time-kyber-pre-keys", toString i.toNat] := by
  unfold oneTimeKyberPreKeyFile
  rw [show "one-time-kyber-pre-keys/" ++ toString i.toNat =
    "one-time-kyber-pre-keys" ++ "/" ++ toString i.toNat by simp]
  exact normalizePath_sub_nat "one-time-kyber-pre-keys" (no_slash_of_all (by decide)) (by decide) i.toNat

theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] := by
  unfold lastResortKyberPreKeyFile
  rw [show "last-resort-kyber-pre-keys/" ++ toString i.toNat =
    "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat by simp]
  exact normalizePath_sub_nat "last-resort-kyber-pre-keys" (no_slash_of_all (by decide)) (by decide) i.toNat

theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  unfold baseKeysFile
  obtain ⟨hsl, _, _⟩ := toString_nat_chars i.toNat
  have hs_sl : ∀ c ∈ (toString i.toNat ++ ".base-keys").toList, c ≠ '/' := fun c hc => by
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact hsl c h1
    · exact no_slash_of_all (s := ".base-keys") (by decide) c h2
  have h10 : ".base-keys".toList.length = 10 := by decide
  have hs_emp : (toString i.toNat ++ ".base-keys").isEmpty = false := by
    cases h : (toString i.toNat ++ ".base-keys").isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h
      have hl := congrArg (fun s => s.toList.length) h
      rw [String.toList_append, List.length_append, h10] at hl; simp at hl
  have hs_dot : toString i.toNat ++ ".base-keys" ≠ "." := fun h => by
    have hl := congrArg (fun s => s.toList.length) h
    rw [String.toList_append, List.length_append, h10, show ".".toList.length = 1 by decide] at hl
    omega
  rw [show "last-resort-kyber-pre-keys/" ++ toString i.toNat ++ ".base-keys" =
    "last-resort-kyber-pre-keys" ++ "/" ++ (toString i.toNat ++ ".base-keys") by
    simp [String.append_assoc]]
  exact normalizePath_two_seg "last-resort-kyber-pre-keys" (toString i.toNat ++ ".base-keys")
    (no_slash_of_all (by decide)) hs_sl (by decide)
    (by simp only [hs_emp, Bool.not_false, Bool.true_and, bne_iff_ne]; exact hs_dot)

private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  simp [show "1".toList = ['1'] by decide, Nat.digitChar_eq_one.mpr rfl]

theorem norm_identityFile (P : Party) :
    Arm64.normalizePath (identityFile (partyAddressName P)) = ["identities", partyAddressName P] := by
  cases P <;> decide

theorem norm_sessionFile (P : Party) :
    Arm64.normalizePath (sessionFile (partyAddress P)) = ["sessions", (partyAddress P).text] := by
  unfold sessionFile CryptoVerification.SignalSession.Address.text
  cases P <;> simp only [partyAddress, toString_one] <;> decide

theorem encodeDir_keys_valid (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDir W st,
      isCliFsKeyBool (Arm64.normalizePath f.1) = true ∧
      isBundleKeyBool (Arm64.normalizePath f.1) = false := by
  intro f hf; unfold encodeDir at hf; simp only [List.mem_append] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> dsimp only <;> decide
  · cases h : st.peerId with
    | none => simp [h] at h2
    | some _ => simp only [h, List.mem_singleton] at h2; subst h2; dsimp only; rw [norm_identityFile]; exact ⟨rfl, rfl⟩
  · cases h : st.session with
    | none => simp [h] at h3
    | some _ => simp only [h, List.mem_singleton] at h3; subst h3; dsimp only; rw [norm_sessionFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; dsimp only; rw [norm_signedPreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; dsimp only; rw [norm_oneTimePreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; dsimp only; rw [norm_oneTimeKyberPreKeyFile]; exact ⟨rfl, rfl⟩
  · rcases List.mem_flatten.mp h7 with ⟨_, hxs, hfxs⟩
    rcases List.mem_map.mp hxs with ⟨⟨i, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfxs
    rcases hfxs with rfl | rfl
    · dsimp only; rw [norm_lastResortKyberPreKeyFile]; exact ⟨rfl, rfl⟩
    · dsimp only; rw [norm_baseKeysFile]; exact ⟨rfl, rfl⟩

end BugInjection.Proofs.Computational.Tier1a.FsEquiv
