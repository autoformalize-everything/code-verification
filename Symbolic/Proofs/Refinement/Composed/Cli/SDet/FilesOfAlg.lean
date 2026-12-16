/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import all Init.Data.Repr
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import Symbolic.Specifications.Concrete.MachineEvents
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams

/-!
# Regular / Flat File Lists and `filesOf` Fold Algebra

Defines `RegularFileList` and depth-generic `FlatFsEntries` for PQXDH CLI directory entries,
normalized-path lemmas for `encodeDir`, and reduces `filesOf` to a normalized-path `List.foldl`
lookup (`filesOf_eq_optFold`, `filesOf_eq_pFold_flat`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli.SDet

open DY.Libsignal (HwBytes)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession

@[expose] def topFileDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

@[expose] def RegularFileList (files : List (String × HwBytes)) : Prop :=
  ∀ f ∈ files,
    Arm64.normalizePath f.1 ≠ [] ∧
    Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
    (∀ d ∈ topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
    (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      ∃ d ∈ topFileDirs, pref = [d])

theorem RegularFileList.nil : RegularFileList [] := fun _ h => nomatch h

theorem RegularFileList.append {l₁ l₂ : List (String × HwBytes)}
    (h₁ : RegularFileList l₁) (h₂ : RegularFileList l₂) : RegularFileList (l₁ ++ l₂) :=
  fun f hf => (List.mem_append.mp hf).elim (h₁ f) (h₂ f)

set_option linter.auxLemma false in
private theorem splitSlash_go_cons_ne {c : Char} (cur rest : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  delta AsmCore.splitSlash.go AsmCore.splitSlash.go._f AsmCore.splitSlash.go.match_1
  dsimp only [List.brecOn, List.brecOn.go, List.casesOn]
  split_ifs with h
  · exact absurd h hc
  · rfl

private theorem splitSlash_go_noSlash :
    ∀ (cs cur : List Char), '/' ∉ cs →
      AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)]
  | [], cur, _ => by rw [List.append_nil]; rfl
  | c :: cs, cur, h => by
    rw [splitSlash_go_cons_ne cur cs (fun he => h (he ▸ List.mem_cons_self)),
      splitSlash_go_noSlash cs (c :: cur) (fun hm => h (List.mem_cons_of_mem _ hm))]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_append_slash :
    ∀ (cs1 cur cs2 : List Char), '/' ∉ cs1 →
      AsmCore.splitSlash.go cur (cs1 ++ '/' :: cs2) =
        String.ofList (cur.reverse ++ cs1) :: AsmCore.splitSlash.go [] cs2
  | [], cur, cs2, _ => by rw [List.nil_append, List.append_nil]; rfl
  | c :: cs1, cur, cs2, h => by
    rw [List.cons_append, splitSlash_go_cons_ne cur _ (fun he => h (he ▸ List.mem_cons_self)),
      splitSlash_go_append_slash cs1 (c :: cur) cs2 (fun hm => h (List.mem_cons_of_mem _ hm))]
    simp [List.reverse_cons, List.append_assoc]

theorem normalizePath_two {d s : String}
    (hd_sl : '/' ∉ d.toList) (hd_emp : d.isEmpty = false) (hd_dot : (d != ".") = true)
    (hs_sl : '/' ∉ s.toList) (hs_emp : s.isEmpty = false) (hs_dot : (s != ".") = true) :
    Arm64.normalizePath (d ++ "/" ++ s) = [d, s] := by
  unfold Arm64.normalizePath Arm64.splitSlash
  have hcs : (d ++ "/" ++ s).toList = d.toList ++ '/' :: s.toList := by simp [String.toList_append]
  rw [hcs, splitSlash_go_append_slash d.toList [] s.toList hd_sl,
    splitSlash_go_noSlash s.toList [] hs_sl]
  simp [String.ofList_toList, hd_emp, hd_dot, hs_emp, hs_dot]

private theorem toDigitsCore_ne_nil :
    ∀ (fuel n : Nat) (acc : List Char), acc ≠ [] → Nat.toDigitsCore 10 fuel n acc ≠ []
  | 0, _, acc, h => by simpa [Nat.toDigitsCore] using h
  | fuel + 1, n, acc, _ => by
    unfold Nat.toDigitsCore; dsimp only; split_ifs
    · simp
    · exact toDigitsCore_ne_nil fuel (n / 10) (_ :: acc) (by simp)

theorem toString_nat_seg (n : Nat) :
    '/' ∉ (toString n).toList ∧ '.' ∉ (toString n).toList ∧
      (toString n).isEmpty = false ∧ (toString n != ".") = true := by
  have hnod : ∀ c : Char, c.isDigit = false → c ∉ (toString n).toList := fun c hc hm => by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hm
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
    rw [hc] at this; cases this
  have hne : (toString n).toList ≠ [] := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    unfold Nat.toDigits Nat.toDigitsCore; dsimp only
    split_ifs <;> [simp; exact toDigitsCore_ne_nil _ _ _ (by simp)]
  have hdot := hnod '.' (by decide)
  exact ⟨hnod '/' (by decide), hdot,
    Bool.eq_false_iff.mpr fun he => hne (by rw [String.isEmpty_iff.mp he]; rfl),
    bne_iff_ne.mpr fun he => hdot (by rw [he]; decide)⟩

private def parseDecCore : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => parseDecCore cs (acc * 10 + (c.toNat - 48))

private theorem parseDecCore_toDigitsCore :
    ∀ (fuel n : Nat) (ds : List Char), n < fuel →
      parseDecCore (Nat.toDigitsCore 10 fuel n ds) 0 = parseDecCore ds n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, ds, h => by
    unfold Nat.toDigitsCore; dsimp only
    have hrem : (Nat.digitChar (n % 10)).toNat - 48 = n % 10 := by
      have hm := Nat.mod_lt n (by omega : 0 < 10)
      match h0 : n % 10 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
      | k + 10 => omega
    split
    · simp only [parseDecCore, hrem, Nat.zero_mul, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega : n < 10)]
    · rw [parseDecCore_toDigitsCore fuel (n / 10) _ (by omega)]
      simp only [parseDecCore, hrem, show n / 10 * 10 + n % 10 = n by omega]

theorem toString_nat_inj {n m : Nat} (h : toString n = toString m) : n = m := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  have h1 := parseDecCore_toDigitsCore (n + 1) n [] (Nat.lt_succ_self n)
  have h2 := parseDecCore_toDigitsCore (m + 1) m [] (Nat.lt_succ_self m)
  change parseDecCore (Nat.toDigits 10 n) 0 = n at h1
  change parseDecCore (Nat.toDigits 10 m) 0 = m at h2
  rw [hl] at h1; exact h1.symm.trans h2

theorem normalizePath_dir_nat_suf {d suf : String} (n : Nat)
    (hd_sl : '/' ∉ d.toList := by decide) (hd_emp : d.isEmpty = false := by decide)
    (hd_dot : (d != ".") = true := by decide) (hsuf_sl : '/' ∉ suf.toList := by decide) :
    Arm64.normalizePath (d ++ "/" ++ toString n ++ suf) = [d, toString n ++ suf] := by
  obtain ⟨hsl, hdot, hemp, _⟩ := toString_nat_seg n
  have hne_n : (toString n).toList ≠ [] := fun hn => by
    have : toString n = "" := by rw [← String.ofList_toList (s := toString n), hn]
    rw [this] at hemp; cases hemp
  rw [show d ++ "/" ++ toString n ++ suf = d ++ "/" ++ (toString n ++ suf) by
    simp [String.append_assoc]]
  refine normalizePath_two hd_sl hd_emp hd_dot ?_ ?_ ?_
  · rw [String.toList_append]; exact fun hm => (List.mem_append.mp hm).elim hsl hsuf_sl
  · exact Bool.eq_false_iff.mpr fun he => hne_n (by
      have := congrArg String.toList (String.isEmpty_iff.mp he)
      rw [String.toList_append] at this; exact (List.append_eq_nil_iff.mp this).1)
  · rw [bne_iff_ne]; intro he
    have h1 := congrArg String.toList he; rw [String.toList_append] at h1
    rcases List.mem_append.mp (by rw [h1]; decide : '.' ∈ (toString n).toList ++ suf.toList) with
      h | h
    · exact hdot h
    · cases hs : suf.toList with
      | nil => rw [hs] at h; cases h
      | cons _ _ =>
        have hlen := congrArg List.length h1
        have hpos := List.length_pos_iff.mpr hne_n
        have hdot_len : ("." : String).toList.length = 1 := by decide
        rw [List.length_append, hs, List.length_cons, hdot_len] at hlen; omega

theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
  simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "") i.toNat

theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
  simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "") i.toNat

theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
      ["one-time-kyber-pre-keys", toString i.toNat] := by
  simpa [oneTimeKyberPreKeyFile] using
    normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "") i.toNat

theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] := by
  simpa [lastResortKyberPreKeyFile] using
    normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat

theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  simpa [baseKeysFile] using
    normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat

theorem regularFile_two {p d s : String} {v : HwBytes}
    (hp : Arm64.normalizePath p = [d, s]) (hd : d ∈ topFileDirs) :
    RegularFileList [(p, v)] := fun f hf => by
  rw [List.mem_singleton] at hf; subst hf
  refine ⟨by simp [hp], ?_,
    fun d' _ h => by have := congrArg List.length (hp.symm.trans h); simp at this, ?_⟩
  · have hstd : stdioPaths.map Arm64.normalizePath =
        [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide
    rw [hp, hstd]; simp
  · rw [hp]; intro pref hpref
    change pref ∈ [[d]] at hpref; rw [List.mem_singleton] at hpref; exact ⟨d, hd, hpref⟩

theorem regularFile_two' {p d : String} {v : HwBytes}
    (hlen : (Arm64.normalizePath p).length = 2 := by decide)
    (hhd : (Arm64.normalizePath p).head? = some d := by decide)
    (hd : d ∈ topFileDirs := by decide) :
    RegularFileList [(p, v)] := by
  rcases hn : Arm64.normalizePath p with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try (simp [hn] at hlen)
  exact regularFile_two ((by simpa [hn] using hhd : x = d) ▸ hn) hd

theorem regularFile_root {p : String} {v : HwBytes}
    (hp : Arm64.normalizePath p = [p] := by decide) (_hne : p ≠ "" := by decide)
    (hnstd : [p] ∉ stdioPaths.map Arm64.normalizePath := by decide)
    (hnd : p ∉ topFileDirs := by decide) :
    RegularFileList [(p, v)] := fun f hf => by
  rw [List.mem_singleton] at hf; subst hf
  refine ⟨by simp [hp], by simpa [hp] using hnstd,
    fun d hd h => hnd ((List.cons.inj (hp.symm.trans h)).1 ▸ hd),
    fun _ h => by rw [hp] at h; cases h⟩

theorem regularFileList_coins (c : HwBytes) : RegularFileList [(coinsFile, c)] := regularFile_root

private theorem encodeDir_norm_shape (W : PEParams) (st : PqParty) {f : String × HwBytes}
    (hf : f ∈ encodeDir W st) :
    (f.1 = addressFile ∨ f.1 = identityKeyPairFile ∨ f.1 = registrationIdFile) ∨
    (∃ d s, Arm64.normalizePath f.1 = [d, s] ∧
      d ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
           "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]) := by
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ |
      ⟨⟨i, _⟩, _, rfl⟩ | ⟨_, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr rfl))
  · cases hp : st.peerId <;> simp only [hp, List.not_mem_nil, List.mem_singleton] at h
    subst h; dsimp only
    cases st.party
    · exact .inr ⟨"identities", CryptoVerification.E2E.partyAddressName .B, by decide, by decide⟩
    · exact .inr ⟨"identities", CryptoVerification.E2E.partyAddressName .A, by decide, by decide⟩
  · cases hs : st.session <;> simp only [hs, List.not_mem_nil, List.mem_singleton] at h
    subst h; dsimp only
    cases st.party
    · exact .inr ⟨"sessions", (partyAddress .B).text, by decide, by decide⟩
    · exact .inr ⟨"sessions", (partyAddress .A).text, by decide, by decide⟩
  · exact .inr ⟨_, _, norm_signedPreKeyFile i, by decide⟩
  · exact .inr ⟨_, _, norm_oneTimePreKeyFile i, by decide⟩
  · exact .inr ⟨_, _, norm_oneTimeKyberPreKeyFile i, by decide⟩
  · rcases List.mem_cons.mp hl with rfl | hl'
    · exact .inr ⟨_, _, norm_lastResortKyberPreKeyFile i, by decide⟩
    · rw [List.mem_singleton.mp hl']; exact .inr ⟨_, _, norm_baseKeysFile i, by decide⟩

theorem regularFileList_encodeDir (W : PEParams) (st : PqParty) :
    RegularFileList (encodeDir W st) := fun f hf => by
  rcases f with ⟨p, v⟩
  have h1 {q : String} (h : RegularFileList [(q, v)]) := h (q, v) List.mem_cons_self
  rcases encodeDir_norm_shape W st hf with (rfl | rfl | rfl) | ⟨d, s, h, hd⟩
  · exact h1 regularFile_root
  · exact h1 regularFile_root
  · exact h1 regularFile_root
  · exact h1 (regularFile_two h (by simp [topFileDirs] at hd ⊢; tauto))

theorem regularFileList_bundle_files (b : PublicBundle) :
    RegularFileList (b.files bundleDir) := fun f hf => by
  have h1 {p : String} {v : HwBytes} (h : RegularFileList [(p, v)]) := h (p, v) List.mem_cons_self
  unfold PublicBundle.files at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | ho
  · exact h1 (regularFile_two' (d := "bundle"))
  · exact h1 (regularFile_two' (d := "bundle"))
  · exact h1 (regularFile_two' (d := "bundle"))
  · exact h1 (regularFile_two' (d := "bundle"))
  · rcases hot : b.oneTime with _ | ⟨_, _⟩ <;>
      simp only [hot, List.not_mem_nil, List.mem_singleton] at ho
    subst ho; exact h1 (regularFile_two' (d := "bundle"))

theorem regularFileList_pqInitInputs (W : PEParams) (st : PqParty)
    (b : CryptoVerification.E2E.PreKeyBundleFields)
    (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    RegularFileList (pqInitInputs W st b t).files :=
  ((regularFileList_encodeDir W st).append (regularFileList_bundle_files (publicBundleOf b))).append
    (regularFileList_coins t.toList)

theorem regularFileList_pqSendInputs (W : PEParams) (st : PqParty) (m : HwBytes)
    (r : List.Vector (BitVec 8) 64) :
    RegularFileList (pqSendInputs W st m r).files :=
  ((regularFileList_encodeDir W st).append RegularFileList.nil).append (regularFileList_coins r.toList)

theorem regularFileList_pqRecvInputs (W : PEParams) (st : PqParty) (c : HwBytes) (rc : BitVec 256) :
    RegularFileList (pqRecvInputs W st c rc).files :=
  ((regularFileList_encodeDir W st).append RegularFileList.nil).append
    (regularFileList_coins (CryptoGames.HMAC.keyToBytes32 rc))

@[expose] def pFold (q : List String) (l : List (String × HwBytes)) (init : Option HwBytes) :
    Option HwBytes :=
  l.foldl (fun acc f => if q == Arm64.normalizePath f.1 then some f.2 else acc) init

theorem pFold_or (q : List String) (l : List (String × HwBytes)) (init : Option HwBytes) :
    pFold q l init = (pFold q l none).or init := by
  induction l generalizing init with
  | nil => simp [pFold]
  | cons f fs ih =>
    simp only [pFold, List.foldl_cons]
    cases heq : q == Arm64.normalizePath f.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih init
    · change pFold q fs (some f.2) = (pFold q fs (some f.2)).or init
      rw [ih (some f.2), Option.or_assoc]; simp

theorem pFold_append_none (q : List String) (l₁ l₂ : List (String × HwBytes)) :
    pFold q (l₁ ++ l₂) none = (pFold q l₂ none).or (pFold q l₁ none) := by
  unfold pFold; rw [List.foldl_append]; exact pFold_or q l₂ _

theorem pFold_eq_none_of_forall_ne {q : List String} {l : List (String × HwBytes)}
    (h : ∀ f ∈ l, q ≠ Arm64.normalizePath f.1) : pFold q l none = none := by
  induction l with
  | nil => rfl
  | cons f fs ih =>
    simp only [pFold, List.foldl_cons, beq_false_of_ne (h f List.mem_cons_self),
      Bool.false_eq_true, ↓reduceIte]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem pFold_isSome_of_mem {q : List String} {l : List (String × HwBytes)} {f : String × HwBytes}
    (hf : f ∈ l) (hq : q = Arm64.normalizePath f.1) : (pFold q l none).isSome = true := by
  induction l with
  | nil => cases hf
  | cons g gs ih =>
    rw [show pFold q (g :: gs) none =
        (pFold q gs none).or (if q == Arm64.normalizePath g.1 then some g.2 else none) by
      simpa [pFold] using pFold_or q gs _]
    rcases List.mem_cons.mp hf with rfl | hgs
    · cases pFold q gs none <;> simp [hq]
    · rw [Option.isSome_or, ih hgs, Bool.true_or]

@[expose] def FlatFsEntries (files : List (String × HwBytes)) : Prop :=
  (∀ f ∈ files,
    Arm64.normalizePath f.1 ≠ [] ∧ Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath) ∧
  (∀ f ∈ files, ∀ g ∈ files,
    Arm64.normalizePath f.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast)

theorem FlatFsEntries.sublist {l₁ l₂ : List (String × HwBytes)}
    (h : FlatFsEntries l₂) (hsub : ∀ f ∈ l₁, f ∈ l₂) : FlatFsEntries l₁ :=
  ⟨fun f hf => h.1 f (hsub f hf), fun f hf g hg => h.2 f (hsub f hf) g (hsub g hg)⟩

private def fileOfEntry : Option Arm64.FsEntry → Option HwBytes
  | some (.file bs) => some bs | _ => none

@[expose] def setDirs (ps : List Arm64.FsPath) (a : Arm64.FsState) : Arm64.FsState :=
  ps.foldl (fun acc pref => acc.setEntry pref (some .dir)) a

@[expose] def filesFold (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (setDirs (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast fs).setFile
      p (some (.file bs))) a

theorem setDirs_entries (ps : List Arm64.FsPath) (a : Arm64.FsState) (q : Arm64.FsPath) :
    (setDirs ps a).entries q = if q ∈ ps then some .dir else a.entries q := by
  induction ps generalizing a with
  | nil => simp [setDirs]
  | cons p ps ih =>
    rw [setDirs, List.foldl_cons]; change (setDirs ps _).entries q = _; rw [ih]
    by_cases hmem : q ∈ ps
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false, Arm64.FsState.setEntry]
      by_cases hqp : q = p <;> simp [hqp]

private theorem fileOfEntry_empty (q : Arm64.FsPath) :
    fileOfEntry (({} : Arm64.FsState).entries q) = none := by
  show fileOfEntry (if q.isEmpty then some .dir else none) = none; split <;> rfl

private theorem fileOfEntry_filesFold_dirOnly {files : List (String × HwBytes)} {q : Arm64.FsPath}
    (hne_all : ∀ f ∈ files, q ≠ Arm64.normalizePath f.1) (a : Arm64.FsState)
    (ha : fileOfEntry (a.entries q) = none) :
    fileOfEntry ((filesFold files a).entries q) = none := by
  induction files generalizing a with
  | nil => exact ha
  | cons f fs ih =>
    refine ih (fun x hx => hne_all x (List.mem_cons_of_mem f hx)) _ ?_
    change fileOfEntry (if q == Arm64.normalizePath f.1 then some (.file f.2) else
      (setDirs _ a).entries q) = none
    rw [beq_false_of_ne (hne_all f List.mem_cons_self)]
    simp only [Bool.false_eq_true, ↓reduceIte, setDirs_entries]; split <;> [rfl; exact ha]

private theorem fileOfEntry_filesFold_nonDir {files : List (String × HwBytes)} {q : Arm64.FsPath}
    (hnpref : ∀ f ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast)
    (a : Arm64.FsState) :
    fileOfEntry ((filesFold files a).entries q) = pFold q files (fileOfEntry (a.entries q)) := by
  induction files generalizing a with
  | nil => rfl
  | cons f fs ih =>
    have hstep : fileOfEntry (((setDirs (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
        a).setFile f.1 (some (.file f.2))).entries q) =
        if q == Arm64.normalizePath f.1 then some f.2 else fileOfEntry (a.entries q) := by
      change fileOfEntry (if q == Arm64.normalizePath f.1 then some (.file f.2) else
        (setDirs _ a).entries q) = _
      simp only [setDirs_entries, hnpref f List.mem_cons_self, ↓reduceIte]; split <;> rfl
    simpa only [filesFold, pFold, List.foldl_cons, ← hstep] using
      ih (fun x hx => hnpref x (List.mem_cons_of_mem f hx)) _

theorem filesOf_eq_pFold_flat {files : List (String × HwBytes)}
    (hflat : FlatFsEntries files) (p : String) :
    filesOf files p = pFold (Arm64.normalizePath p) files none := by
  unfold filesOf fsView
  by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
  · simp only [hstd, ↓reduceIte]
    exact (pFold_eq_none_of_forall_ne fun f hf he => (hflat.1 f hf).2 (he ▸ hstd)).symm
  · simp only [hstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      exact (pFold_eq_none_of_forall_ne fun f hf he =>
        (hflat.1 f hf).1 (he ▸ List.isEmpty_iff.mp hemp)).symm
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      change fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) = _
      by_cases hdir : ∃ g ∈ files,
          Arm64.normalizePath p ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast
      · rcases hdir with ⟨g, hg, hmem⟩
        have hne : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1 :=
          fun f hf he => hflat.2 f hf g hg (he ▸ hmem)
        rw [fileOfEntry_filesFold_dirOnly hne _ (fileOfEntry_empty _), pFold_eq_none_of_forall_ne hne]
      · rw [fileOfEntry_filesFold_nonDir (fun g hg hm => hdir ⟨g, hg, hm⟩), fileOfEntry_empty]

theorem filesOf_append_flat {l₁ l₂ : List (String × HwBytes)}
    (hflat : FlatFsEntries (l₁ ++ l₂)) (p : String) :
    filesOf (l₁ ++ l₂) p = (filesOf l₂ p).or (filesOf l₁ p) := by
  rw [filesOf_eq_pFold_flat hflat,
    filesOf_eq_pFold_flat (hflat.sublist fun _ h => List.mem_append_left l₂ h),
    filesOf_eq_pFold_flat (hflat.sublist fun _ h => List.mem_append_right l₁ h), pFold_append_none]

theorem filesOf_none_of_forall_ne {files : List (String × HwBytes)}
    (hflat : FlatFsEntries files) {p : String}
    (hne : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) : filesOf files p = none := by
  rw [filesOf_eq_pFold_flat hflat, pFold_eq_none_of_forall_ne hne]

theorem RegularFileList.toFlat {files : List (String × HwBytes)} (hreg : RegularFileList files) :
    FlatFsEntries files :=
  ⟨fun f hf => ⟨(hreg f hf).1, (hreg f hf).2.1⟩,
   fun f hf g hg hmem =>
     let ⟨d, hd, hEq⟩ := (hreg g hg).2.2.2 _ hmem; (hreg f hf).2.2.1 d hd hEq⟩

theorem filesOf_eq_optFold {files : List (String × HwBytes)} (hreg : RegularFileList files) (p : String) :
    filesOf files p =
      files.foldl (fun acc f => if Arm64.normalizePath p == Arm64.normalizePath f.1 then some f.2 else acc) none :=
  filesOf_eq_pFold_flat hreg.toFlat p

theorem filesOf_append_of_regular {l₁ l₂ : List (String × HwBytes)}
    (h₁ : RegularFileList l₁) (h₂ : RegularFileList l₂) (p : String) :
    filesOf (l₁ ++ l₂) p = (filesOf l₂ p).or (filesOf l₁ p) :=
  filesOf_append_flat (h₁.append h₂).toFlat p

theorem mem_of_filesOf_eq_some {files : List (String × HwBytes)} {p : String} {b : HwBytes}
    (hreg : RegularFileList files) (h : filesOf files p = some b) :
    ∃ f ∈ files, Arm64.normalizePath f.1 = Arm64.normalizePath p ∧ f.2 = b := by
  rw [filesOf_eq_optFold hreg] at h
  suffices ∀ init, pFold (Arm64.normalizePath p) files init = some b →
      init = some b ∨ ∃ f ∈ files, Arm64.normalizePath f.1 = Arm64.normalizePath p ∧ f.2 = b from
    (this none h).resolve_left (by simp)
  clear hreg h
  induction files with
  | nil => exact fun _ h => .inl h
  | cons f fs ih =>
    intro init h; simp only [pFold, List.foldl_cons] at h
    rcases ih _ h with hinit | ⟨g, hg, hp, hb⟩
    · by_cases heq : (Arm64.normalizePath p == Arm64.normalizePath f.1) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hinit
        exact .inr ⟨f, List.mem_cons_self, (beq_iff_eq.mp heq).symm, hinit⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hinit; exact .inl hinit
    · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hp, hb⟩

theorem filesOf_eq_none_of_forall_ne {files : List (String × HwBytes)} {p : String}
    (hreg : RegularFileList files)
    (hne : ∀ f ∈ files, Arm64.normalizePath f.1 ≠ Arm64.normalizePath p) :
    filesOf files p = none := by
  rw [filesOf_eq_optFold hreg]
  exact pFold_eq_none_of_forall_ne fun f hf he => hne f hf he.symm

theorem encodeDir_norm_ne_coins_and_bundle (P : PEParams) (st : PqParty)
    {f : String × HwBytes} (hf : f ∈ encodeDir P st) :
    Arm64.normalizePath f.1 ≠ ["coins"] ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" := by
  rcases encodeDir_norm_shape P st hf with (h | h | h) | ⟨d, s, h, hd⟩
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; simp only [List.head?_cons, ne_eq, Option.some.injEq]
    exact ⟨(fun he => by cases he), (fun he => by subst he; simp at hd)⟩

theorem filesOf_encodeDir_eq_none_of_coins (P : PEParams) (st : PqParty) {p : String}
    (hp : Arm64.normalizePath p = ["coins"]) : filesOf (encodeDir P st) p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_encodeDir P st) fun _ hf =>
    hp ▸ (encodeDir_norm_ne_coins_and_bundle P st hf).1

theorem filesOf_encodeDir_eq_none_of_bundle (P : PEParams) (st : PqParty) {p : String}
    (hp : (Arm64.normalizePath p).head? = some "bundle") : filesOf (encodeDir P st) p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_encodeDir P st) fun _ hf he =>
    (encodeDir_norm_ne_coins_and_bundle P st hf).2 (he ▸ hp)

theorem filesOf_append_coins_self {l : List (String × HwBytes)} (hl : RegularFileList l)
    (c : HwBytes) : filesOf (l ++ [(coinsFile, c)]) coinsFile = some c := by
  have hs : filesOf [(coinsFile, c)] coinsFile = some c := by
    rw [filesOf_eq_optFold (regularFileList_coins c)]; simp
  rw [filesOf_append_of_regular hl (regularFileList_coins c), hs]; rfl

theorem filesOf_coins_eq_none (c : HwBytes) {p : String}
    (hp : Arm64.normalizePath p ≠ ["coins"]) : filesOf [(coinsFile, c)] p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_coins c) fun f hf he => by
    rw [List.mem_singleton] at hf; subst hf
    exact hp (he.symm.trans (by decide : Arm64.normalizePath coinsFile = ["coins"]))

theorem norm_sessionFile_party_head (p : CryptoGames.Party) :
    (Arm64.normalizePath (sessionFile (partyAddress p))).head? = some "sessions" := by
  cases p <;> decide

theorem textBytes_addrE_A_ne_B :
    CryptoVerification.SignalSession.textBytes (partyAddress CryptoGames.Party.A).text ≠
      CryptoVerification.SignalSession.textBytes (partyAddress CryptoGames.Party.B).text := by
  rw [LibsignalBinary.UntrustedSpecs.Cli.textBytes_validCliAddress
        (LibsignalBinary.UntrustedSpecs.Cli.validCliAddress_partyAddress .A),
      LibsignalBinary.UntrustedSpecs.Cli.textBytes_validCliAddress
        (LibsignalBinary.UntrustedSpecs.Cli.validCliAddress_partyAddress .B)]
  decide

end DY.Libsignal.Composed.Refinement.Cli.SDet
