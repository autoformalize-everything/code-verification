/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-! # CLI Filesystem, Two-Tier VFS, & `CommitStores` Bridge (`Cli.MainBridge1`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge1

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open AtomSep (ValidRelFilePath cStringOfBytes updateFsEntries)
open CryptoVerification.SignalSession (
  stdioPaths fsView filesOf partyDirs bundleDir fileCapBytes
  fileOfEntry filesFold dirsFold NoFiles initFsState_entries
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (splitSlash_go_append_slash)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes StoresState)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten decimalBytes_no_nul
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirEffectivePath regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes pubDirBytes CommitEntryValid commitDirChanges CommitDirValid
  totalStoresEntries commitStoresEntries CommitStoresValid
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes
)

/-! ## 1. Byte/String Conversions & Pathname Lemmas -/

theorem file_cap_eq : FILE_CAP = fileCapBytes := rfl
theorem ext_pathBytes_eq (d nm : List (BitVec 8)) : ExtDepsTypes.pathBytes d nm = pathBytes d nm := rfl

theorem ext_decimalBytes_eq (n : Nat) : ExtDepsTypes.decimalBytes n = ParseDefs.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [ExtDepsTypes.decimalBytes, ParseDefs.decimalBytes]
    by_cases hk : k ≤ 9
    · simp [hk]
    · simp [hk, ih (k / 10) (Nat.div_lt_self (by omega) (by decide))]

theorem ext_addressTextBytes_eq (nm : List (BitVec 8)) (dev : BitVec 8) :
    ExtDepsTypes.addressTextBytes nm dev = ParseDefs.addressTextBytes nm dev := by
  unfold ExtDepsTypes.addressTextBytes ParseDefs.addressTextBytes; rw [ext_decimalBytes_eq]

theorem cStringOfBytes_append (a b : List (BitVec 8)) : cStringOfBytes (a ++ b) = cStringOfBytes a ++ cStringOfBytes b := by
  apply String.ext; simp [cStringOfBytes, String.toList_append, String.toList_ofList, List.map_append]

theorem cStringOfBytes_length (bs : List (BitVec 8)) : (cStringOfBytes bs).length = bs.length := by
  rw [← String.length_toList, cStringOfBytes, String.toList_ofList, List.length_map]

theorem bytesOfString_no_nul {s : String} (h : ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 256) : 0#8 ∉ bytesOfString s := by
  intro hm; rw [bytesOfString, List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩; obtain ⟨_, hc_lt⟩ := h c hc
  have hv : (BitVec.ofNat 8 c.toNat).toNat = 0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt] at hv; omega

theorem cStringOfBytes_bytesOfString {s : String} (h : ∀ c ∈ s.toList, c.toNat < 256) : cStringOfBytes (bytesOfString s) = s := by
  apply String.ext; rw [cStringOfBytes, bytesOfString, String.toList_ofList, List.map_map]
  suffices hmap : ∀ l : List Char, (∀ c ∈ l, c.toNat < 256) →
      l.map ((fun b : BitVec 8 => Char.ofNat b.toNat) ∘ fun c : Char => BitVec.ofNat 8 c.toNat) = l from hmap s.toList h
  intro l hl; induction l with
  | nil => rfl
  | cons c cs ih =>
    have hmod : (BitVec.ofNat 8 c.toNat).toNat = c.toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl c (List.mem_cons_self ..))]
    simp only [List.map_cons, Function.comp_apply, hmod, Char.ofNat_toNat]
    exact congrArg (c :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem digit_or_char (d : Nat) (hd : d < 10) : Char.ofNat (0x30#8 ||| BitVec.ofNat 8 d).toNat = d.digitChar := by
  have hc (b : BitVec 8) (c : Char) (h : b.toNat = c.toNat) : Char.ofNat b.toNat = c := by rw [h, Char.ofNat_toNat]
  match d with
  | 0 => exact (hc _ '0' (by decide)).trans (Nat.digitChar_eq_zero.mpr rfl).symm
  | 1 => exact (hc _ '1' (by decide)).trans (Nat.digitChar_eq_one.mpr rfl).symm
  | 2 => exact (hc _ '2' (by decide)).trans (Nat.digitChar_eq_two.mpr rfl).symm
  | 3 => exact (hc _ '3' (by decide)).trans (Nat.digitChar_eq_three.mpr rfl).symm
  | 4 => exact (hc _ '4' (by decide)).trans (Nat.digitChar_eq_four.mpr rfl).symm
  | 5 => exact (hc _ '5' (by decide)).trans (Nat.digitChar_eq_five.mpr rfl).symm
  | 6 => exact (hc _ '6' (by decide)).trans (Nat.digitChar_eq_six.mpr rfl).symm
  | 7 => exact (hc _ '7' (by decide)).trans (Nat.digitChar_eq_seven.mpr rfl).symm
  | 8 => exact (hc _ '8' (by decide)).trans (Nat.digitChar_eq_eight.mpr rfl).symm
  | 9 => exact (hc _ '9' (by decide)).trans (Nat.digitChar_eq_nine.mpr rfl).symm
  | _ + 10 => omega

private theorem decimalBytes_map_toDigits (n : Nat) : (ParseDefs.decimalBytes n).map (fun b => Char.ofNat b.toNat) = Nat.toDigits 10 n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases hk : k ≤ 9
    · rw [ParseDefs.decimalBytes_le_nine hk, List.map_singleton, digit_or_char k (by omega)]; simp [show k < 10 by omega]
    · rw [ParseDefs.decimalBytes_gt_nine (by omega), List.map_append, List.map_singleton,
          ih (k / 10) (Nat.div_lt_self (by omega) (by decide)), digit_or_char (k % 10) (by omega)]; simp [show ¬ k < 10 by omega]

theorem cStringOfBytes_parseDecimalBytes (n : Nat) : cStringOfBytes (ParseDefs.decimalBytes n) = toString n := by
  apply String.ext; rw [cStringOfBytes, Nat.toString_eq_ofList_toDigits, String.toList_ofList, String.toList_ofList]; exact decimalBytes_map_toDigits n

theorem cStringOfBytes_decimalBytes (n : Nat) : cStringOfBytes (decimalBytes n) = toString n := by
  rw [ext_decimalBytes_eq, cStringOfBytes_parseDecimalBytes]

theorem cStringOfBytes_pathBytes (d nm : List (BitVec 8)) : cStringOfBytes (pathBytes d nm) = cStringOfBytes d ++ "/" ++ cStringOfBytes nm := by
  unfold pathBytes; rw [cStringOfBytes_append, cStringOfBytes_append, show cStringOfBytes [0x2f#8] = "/" by decide]

theorem cStringOfBytes_static :
    cStringOfBytes addressFileBytes = "address" ∧ cStringOfBytes idKeyPairFileBytes = "identity-key-pair" ∧
    cStringOfBytes regIdFileBytes = "registration-id" ∧ cStringOfBytes coinsPathBytes = "coins" ∧
    cStringOfBytes identitiesDirBytes = "identities" ∧ cStringOfBytes sessionsDirBytes = "sessions" ∧
    cStringOfBytes signedPreKeysDirBytes = "signed-pre-keys" ∧ cStringOfBytes oneTimePreKeysDirBytes = "one-time-pre-keys" ∧
    cStringOfBytes oneTimeKyberDirBytes = "one-time-kyber-pre-keys" ∧ cStringOfBytes lastResortKyberDirBytes = "last-resort-kyber-pre-keys" ∧
    cStringOfBytes pubDirBytes = "public" ∧ cStringOfBytes baseKeysSuffixBytes = ".base-keys" ∧
    cStringOfBytes idKeyFileBytes = "identity-key" ∧ cStringOfBytes spkFileBytes = "signed-pre-key" ∧
    cStringOfBytes kpkFileBytes = "kyber-pre-key" ∧ cStringOfBytes opkFileBytes = "one-time-pre-key" :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

@[expose] def ValidComp (s : String) : Prop := s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ '/' ∉ s.toList ∧ s.length ≤ NAME_MAX

private theorem splitSlash_go_cons_ne {c : Char} (cur rest : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq; injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq; injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_no_slash_end :
    ∀ (cs cur : List Char), '/' ∉ cs → AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)]
  | [], cur, _ => by rw [List.append_nil]; rfl
  | c :: cs, cur, hcs => by
    rw [splitSlash_go_cons_ne cur cs (fun h => hcs (h ▸ List.mem_cons_self ..)),
        splitSlash_go_no_slash_end cs (c :: cur) (fun h => hcs (List.mem_cons_of_mem _ h))]
    simp [List.reverse_cons, List.append_assoc]

theorem splitSlash_single {s : String} (hns : '/' ∉ s.toList) : splitSlash s = [s] := by
  unfold splitSlash; rw [splitSlash_go_no_slash_end s.toList [] hns, List.reverse_nil, List.nil_append, String.ofList_toList]

theorem splitSlash_pair {d nm : String} (hd : '/' ∉ d.toList) (hnm : '/' ∉ nm.toList) : splitSlash (d ++ "/" ++ nm) = [d, nm] := by
  unfold splitSlash; have hl : (d ++ "/" ++ nm).toList = d.toList ++ '/' :: nm.toList := by simp [String.toList_append]
  rw [hl, splitSlash_go_append_slash d.toList [] nm.toList hd, splitSlash_go_no_slash_end nm.toList [] hnm]; simp [String.ofList_toList]

theorem splitSlash_triple {d1 d2 nm : String} (h1 : '/' ∉ d1.toList) (h2 : '/' ∉ d2.toList) (hnm : '/' ∉ nm.toList) :
    splitSlash (d1 ++ "/" ++ d2 ++ "/" ++ nm) = [d1, d2, nm] := by
  unfold splitSlash; have hl : (d1 ++ "/" ++ d2 ++ "/" ++ nm).toList = d1.toList ++ '/' :: (d2.toList ++ '/' :: nm.toList) := by simp [String.toList_append, List.append_assoc]
  rw [hl, splitSlash_go_append_slash d1.toList [] _ h1, splitSlash_go_append_slash d2.toList [] nm.toList h2, splitSlash_go_no_slash_end nm.toList [] hnm]; simp [String.ofList_toList]

private theorem isEmpty_false_of_ne {s : String} (hne : s ≠ "") : s.isEmpty = false := by
  cases hb : s.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]

theorem normalizePath_single {s : String} (h : ValidComp s) : normalizePath s = [s] := by
  rcases h with ⟨hne, hndot, _, hns, _⟩; unfold normalizePath; rw [splitSlash_single hns]; simp [isEmpty_false_of_ne hne, hndot]

theorem normalizePath_pair {d nm : String} (hd : ValidComp d) (hnm : ValidComp nm) : normalizePath (d ++ "/" ++ nm) = [d, nm] := by
  rcases hd with ⟨hd_ne, hd_dot, _, hd_ns, _⟩; rcases hnm with ⟨hn_ne, hn_dot, _, hn_ns, _⟩
  unfold normalizePath; rw [splitSlash_pair hd_ns hn_ns]; simp [isEmpty_false_of_ne hd_ne, hd_dot, isEmpty_false_of_ne hn_ne, hn_dot]

theorem normalizePath_triple {d1 d2 nm : String} (h1 : ValidComp d1) (h2 : ValidComp d2) (hnm : ValidComp nm) :
    normalizePath (d1 ++ "/" ++ d2 ++ "/" ++ nm) = [d1, d2, nm] := by
  rcases h1 with ⟨h1_ne, h1_dot, _, h1_ns, _⟩; rcases h2 with ⟨h2_ne, h2_dot, _, h2_ns, _⟩; rcases hnm with ⟨hn_ne, hn_dot, _, hn_ns, _⟩
  unfold normalizePath; rw [splitSlash_triple h1_ns h2_ns hn_ns]; simp [isEmpty_false_of_ne h1_ne, h1_dot, isEmpty_false_of_ne h2_ne, h2_dot, isEmpty_false_of_ne hn_ne, hn_dot]

private theorem validRelFilePath_of_parts {p hd last : String} {cs : List String}
    (hne : p ≠ "") (hdot : p ≠ ".") (hsplit : splitSlash p = cs) (hnorm : normalizePath p = cs) (hcs_ne : cs ≠ [])
    (hnd2 : ∀ c ∈ cs, c ≠ "..") (hhd : ValidComp hd) (hlast : ValidComp last)
    (hhead : p.toList.head? = hd.toList.head?) (hrev : p.toList.reverse = last.toList.reverse ∨ ∃ r, p.toList.reverse = last.toList.reverse ++ '/' :: r) :
    ValidRelFilePath p := by
  refine ⟨isEmpty_false_of_ne hne, ?_, ?_, ?_, by rw [hnorm]; cases cs <;> [exact absurd rfl hcs_ne; rfl]⟩
  · unfold hasLeadingSlash; rw [hhead]
    cases hl : hd.toList with
    | nil => rfl
    | cons c cs => simp only [List.head?_cons, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; exact fun hc => hhd.2.2.2.1 (hl ▸ hc ▸ List.mem_cons_self ..)
  · unfold hasDotDot; rw [hsplit]; simp; exact fun h => hnd2 ".." h rfl
  · unfold trailingDir hasTrailingSlash endsWithSlashDot AsmCore.endsWithSlashDotDot
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    have hlt_ne : last.toList.reverse ≠ [] := fun h => hlast.1 (String.ext (List.reverse_eq_nil_iff.mp h))
    have hdd : p ≠ ".." := fun h => hnd2 ".." (by rw [← hsplit, h]; decide) rfl
    refine ⟨⟨⟨⟨hdot, hdd⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases hlr : last.toList.reverse with _ | ⟨c, cs⟩
      · exact absurd hlr hlt_ne
      · have hc : c ≠ '/' := fun h => hlast.2.2.2.1 (List.mem_reverse.mp (hlr ▸ h ▸ List.mem_cons_self ..))
        rcases hrev with hr | ⟨r, hr⟩ <;> simp [hr, hlr, hc]
    · rcases hlr : last.toList.reverse with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
      · exact absurd hlr hlt_ne
      · have hc1 : c1 ≠ '.' := fun h => hlast.2.1 (String.ext (by simpa [h] using congrArg List.reverse hlr))
        rcases hrev with hr | ⟨r, hr⟩ <;> simp [hr, hlr, hc1]
      · have hc2 : c2 ≠ '/' := fun h => hlast.2.2.2.1 (List.mem_reverse.mp (hlr ▸ h ▸ List.mem_cons_of_mem c1 (List.mem_cons_self ..)))
        rcases hrev with hr | ⟨r, hr⟩ <;> (rw [hr, hlr]; by_cases hc1 : c1 = '.' <;> simp [hc1, hc2])
    · rcases hlr : last.toList.reverse with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩
      · exact absurd hlr hlt_ne
      · rcases hrev with hr | ⟨r, hr⟩ <;> simp [hr, hlr]
      · have hne_dd : ¬ (c1 = '.' ∧ c2 = '.') := fun ⟨h1, h2⟩ =>
          hlast.2.2.1 (String.ext (by simpa [h1, h2] using congrArg List.reverse hlr))
        rcases hrev with hr | ⟨r, hr⟩
        · simp [hr, hlr]
        · rw [hr, hlr]; by_cases hc1 : c1 = '.' <;> by_cases hc2 : c2 = '.' <;> simp [hc1, hc2]
          exact hne_dd ⟨hc1, hc2⟩
      · have hc3 : c3 ≠ '/' := fun h => hlast.2.2.2.1 (List.mem_reverse.mp (hlr ▸ h ▸ List.mem_cons_of_mem c1 (List.mem_cons_of_mem c2 (List.mem_cons_self ..))))
        rcases hrev with hr | ⟨r, hr⟩ <;> (rw [hr, hlr]; by_cases hc1 : c1 = '.' <;> by_cases hc2 : c2 = '.' <;> simp [hc1, hc2, hc3])

theorem validRelFilePath_single {s : String} (h : ValidComp s) : ValidRelFilePath s :=
  validRelFilePath_of_parts h.1 h.2.1 (splitSlash_single h.2.2.2.1) (normalizePath_single h) (by simp)
    (fun _ hc => (List.mem_singleton.mp hc) ▸ h.2.2.1) h h rfl (Or.inl rfl)

theorem validRelFilePath_pair {d nm : String} (hd : ValidComp d) (hnm : ValidComp nm) : ValidRelFilePath (d ++ "/" ++ nm) := by
  have hl : (d ++ "/" ++ nm).toList = d.toList ++ '/' :: nm.toList := by simp [String.toList_append]
  have hhd_ne : d.toList ≠ [] := fun h => hd.1 (String.ext h)
  refine validRelFilePath_of_parts (fun h => by have := congrArg String.toList h; rw [hl] at this; simp at this)
    (fun h => by have := congrArg String.toList h; rw [hl] at this; cases hdl : d.toList <;> [exact hhd_ne hdl; (rw [hdl] at this; simp at this)])
    (splitSlash_pair hd.2.2.2.1 hnm.2.2.2.1) (normalizePath_pair hd hnm) (by simp)
    (fun _ hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> [exact hd.2.2.1; exact hnm.2.2.1])
    hd hnm (by rw [hl]; cases hdl : d.toList <;> [exact absurd hdl hhd_ne; rfl])
    (Or.inr ⟨d.toList.reverse, by rw [hl, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl⟩)

theorem validRelFilePath_triple {d1 d2 nm : String} (h1 : ValidComp d1) (h2 : ValidComp d2) (hnm : ValidComp nm) :
    ValidRelFilePath (d1 ++ "/" ++ d2 ++ "/" ++ nm) := by
  have hl : (d1 ++ "/" ++ d2 ++ "/" ++ nm).toList = d1.toList ++ '/' :: (d2.toList ++ '/' :: nm.toList) := by simp [String.toList_append, List.append_assoc]
  have h1_ne : d1.toList ≠ [] := fun h => h1.1 (String.ext h)
  refine validRelFilePath_of_parts (fun h => by have := congrArg String.toList h; rw [hl] at this; simp at this)
    (fun h => by have := congrArg String.toList h; rw [hl] at this; cases hdl : d1.toList <;> [exact h1_ne hdl; (rw [hdl] at this; simp at this)])
    (splitSlash_triple h1.2.2.2.1 h2.2.2.2.1 hnm.2.2.2.1) (normalizePath_triple h1 h2 hnm) (by simp)
    (fun _ hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> [exact h1.2.2.1; exact h2.2.2.1; exact hnm.2.2.1])
    h1 hnm (by rw [hl]; cases hdl : d1.toList <;> [exact absurd hdl h1_ne; rfl])
    (Or.inr ⟨d2.toList.reverse ++ '/' :: d1.toList.reverse, by simp [hl, List.reverse_append, List.append_assoc]⟩)

theorem ancestorWalkErrno_single (fs : FsState) {s : String} (h : ValidComp s) : ancestorWalkErrno? fs s = none := by
  rcases h with ⟨hne, _, _, hns, hlen⟩; unfold ancestorWalkErrno?; rw [splitSlash_single hns]
  simp only [List.filter, isEmpty_false_of_ne hne, Bool.not_false, List.dropLast_singleton, AsmCore.ancestorWalkErrno?.walk, List.getLast?_singleton, Option.any_some, decide_eq_true_eq]
  split_ifs <;> [omega; rfl]

theorem ancestorWalkErrno_pair (fs : FsState) {d nm : String} (hd : ValidComp d) (hnm : ValidComp nm) (hdir : fs.entries [d] = some .dir) :
    ancestorWalkErrno? fs (d ++ "/" ++ nm) = none := by
  rcases hd with ⟨hd_ne, hd_dot, hd_dd, hd_ns, hd_len⟩; rcases hnm with ⟨hn_ne, _, _, hn_ns, hn_len⟩
  unfold ancestorWalkErrno?; rw [splitSlash_pair hd_ns hn_ns]; simp only [List.filter, isEmpty_false_of_ne hd_ne, isEmpty_false_of_ne hn_ne, Bool.not_false]
  change (match AsmCore.ancestorWalkErrno?.walk fs [] [d] with | some err => some err | none => if (some nm).any (·.length > NAME_MAX) then some ENAMETOOLONG else none) = none
  unfold AsmCore.ancestorWalkErrno?.walk; have hget : fs.getEntry [d] = some .dir := by simp [FsState.getEntry, hdir]
  simp [show ¬ d.length > NAME_MAX by omega, hd_dot, hd_dd, hget, AsmCore.ancestorWalkErrno?.walk, show ¬ nm.length > NAME_MAX by omega]

theorem ancestorWalkErrno_triple (fs : FsState) {d1 d2 nm : String} (h1 : ValidComp d1) (h2 : ValidComp d2) (hnm : ValidComp nm)
    (hdir1 : fs.entries [d1] = some .dir) (hdir2 : fs.entries [d1, d2] = some .dir) : ancestorWalkErrno? fs (d1 ++ "/" ++ d2 ++ "/" ++ nm) = none := by
  rcases h1 with ⟨h1_ne, h1_dot, h1_dd, h1_ns, h1_len⟩; rcases h2 with ⟨h2_ne, h2_dot, h2_dd, h2_ns, h2_len⟩; rcases hnm with ⟨hn_ne, _, _, hn_ns, hn_len⟩
  unfold ancestorWalkErrno?; rw [splitSlash_triple h1_ns h2_ns hn_ns]; simp only [List.filter, isEmpty_false_of_ne h1_ne, isEmpty_false_of_ne h2_ne, isEmpty_false_of_ne hn_ne, Bool.not_false]
  change (match AsmCore.ancestorWalkErrno?.walk fs [] [d1, d2] with | some err => some err | none => if (some nm).any (·.length > NAME_MAX) then some ENAMETOOLONG else none) = none
  unfold AsmCore.ancestorWalkErrno?.walk; have hget1 : fs.getEntry [d1] = some .dir := by simp [FsState.getEntry, hdir1]
  have hget2 : fs.getEntry [d1, d2] = some .dir := by simp [FsState.getEntry, hdir2]
  simp [show ¬ d1.length > NAME_MAX by omega, h1_dot, h1_dd, hget1, AsmCore.ancestorWalkErrno?.walk, show ¬ d2.length > NAME_MAX by omega, h2_dot, h2_dd, hget2, show ¬ nm.length > NAME_MAX by omega]

theorem validComp_toString_u32 (id : BitVec 32) : ValidComp (toString id.toNat) := by
  have hl : (toString id.toNat).toList = Nat.toDigits 10 id.toNat := by rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hne_l : (toString id.toNat).toList ≠ [] := hl ▸ Nat.toDigits_ne_nil
  have hdig : ∀ c ∈ (toString id.toNat).toList, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hlen : (toString id.toNat).length ≤ 10 := by rw [← cStringOfBytes_parseDecimalBytes id.toNat, cStringOfBytes_length]; exact decimalBytes_u32_length_le_ten id.isLt
  refine ⟨fun h => hne_l (by simp [h]), fun h => ?_, fun h => ?_, fun h => ?_, by show _ ≤ 255; omega⟩
  · have := hdig '.' (by rw [h]; decide); revert this; decide
  · have := hdig '.' (by rw [h]; decide); revert this; decide
  · have := hdig '/' h; revert this; decide

theorem validComp_baseKeys_u32 (id : BitVec 32) : ValidComp (toString id.toNat ++ ".base-keys") := by
  rcases validComp_toString_u32 id with ⟨_, _, _, hns, _⟩
  have hlen : (toString id.toNat).length ≤ 10 := by rw [← cStringOfBytes_parseDecimalBytes id.toNat, cStringOfBytes_length]; exact decimalBytes_u32_length_le_ten id.isLt
  have hb : (".base-keys" : String).length = 10 := rfl
  refine ⟨fun h => by have := congrArg String.length h; rw [String.length_append] at this; change _ = 0 at this; omega,
    fun h => by have := congrArg String.length h; rw [String.length_append] at this; change _ = 1 at this; omega,
    fun h => by have := congrArg String.length h; rw [String.length_append] at this; change _ = 2 at this; omega,
    by rw [String.toList_append, List.mem_append]; rintro (h1 | h2) <;> [exact hns h1; (revert h2; decide)],
    by rw [String.length_append]; show _ ≤ 255; omega⟩

/-! ## 2. Two-Tier Canonical VFS (`FlatTwoTierFiles`, `revLookup`) & `pqInputs` Structure -/

@[expose] def pqRootFileNames : List String := ["address", "identity-key-pair", "registration-id", "coins"]
@[expose] def pqTopDirNames : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public", "bundle"]
@[expose] def pqFileSecNames : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

@[expose] def FlatTwoTierFiles (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, (∃ r ∈ pqRootFileNames, normalizePath f.1 = [r]) ∨ (∃ sec ∈ pqFileSecNames, ∃ sub, normalizePath f.1 = [sec, sub])

@[expose] def revLookup : List (String × List (BitVec 8)) → FsPath → Option (List (BitVec 8))
  | [], _ => none
  | (p, bs) :: rest, q => match revLookup rest q with | some v => some v | none => if normalizePath p = q then some bs else none

theorem revLookup_append (l1 l2 : List (String × List (BitVec 8))) (q : FsPath) : revLookup (l1 ++ l2) q = (revLookup l2 q).or (revLookup l1 q) := by
  induction l1 with
  | nil => simp only [List.nil_append, revLookup]; cases revLookup l2 q <;> rfl
  | cons kv rest ih => rcases kv with ⟨p, bs⟩; simp only [List.cons_append, revLookup, ih]; cases revLookup l2 q <;> cases revLookup rest q <;> rfl

theorem flatTwoTierFiles_append {l1 l2 : List (String × List (BitVec 8))} (h1 : FlatTwoTierFiles l1) (h2 : FlatTwoTierFiles l2) : FlatTwoTierFiles (l1 ++ l2) :=
  fun f hf => (List.mem_append.mp hf).elim (h1 f) (h2 f)

private theorem root_not_in_topDirs {r : String} (hr : r ∈ pqRootFileNames) : r ∉ pqTopDirNames := by
  simp only [pqRootFileNames, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem sec_in_topDirs {sec : String} (hs : sec ∈ pqFileSecNames) : sec ∈ pqTopDirNames ∧ sec ≠ "public" := by
  simp only [pqFileSecNames, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

@[expose] def IsFileQueryPath (q : FsPath) : Prop := q ≠ [] ∧ (∀ d ∈ pqTopDirNames, q ≠ [d]) ∧ (∀ sub, q ≠ ["public", sub])
@[expose] def isFileQueryPathB (q : FsPath) : Bool := !q.isEmpty && !pqTopDirNames.any (fun d => q == [d]) && !(q.length == 2 && q.head? == some "public")

theorem isFileQueryPathB_iff (q : FsPath) : isFileQueryPathB q = true ↔ IsFileQueryPath q := by
  unfold isFileQueryPathB IsFileQueryPath; constructor
  · intro h; simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    refine ⟨by cases q <;> simp_all, fun d hd => h.1.2 d hd, fun sub hq => by rw [hq] at h; simp at h⟩
  · rintro ⟨hne, htop, hpub⟩
    have hemp : (!q.isEmpty) = true := by cases q <;> [exact absurd rfl hne; rfl]
    have hany : (!pqTopDirNames.any (fun d => q == [d])) = true := by rw [Bool.not_eq_true', List.any_eq_false]; intro d hd; simp [htop d hd]
    have hp : (!(q.length == 2 && q.head? == some "public")) = true := by rcases q with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩ <;> simp; exact fun hs => hpub s2 (hs ▸ rfl)
    simp [hemp, hany, hp]

theorem flat_mem_isFileQueryPath {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) {f : String × List (BitVec 8)} (hf : f ∈ files) :
    IsFileQueryPath (normalizePath f.1) := by
  rcases hflat f hf with ⟨r, hr, hnorm⟩ | ⟨sec, hsec, sub, hnorm⟩
  · rw [hnorm]; exact ⟨by simp, fun d hd he => root_not_in_topDirs hr ((List.singleton_inj.mp he) ▸ hd), fun _ he => by simp at he⟩
  · rw [hnorm]; exact ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with hs _; exact (sec_in_topDirs hsec).2 hs⟩

theorem filesFold_entries_of_flat {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) (a : FsState) :
    (∀ d ∈ pqTopDirNames, a.entries [d] = some .dir → (filesFold files a).entries [d] = some .dir) ∧
    (∀ q, IsFileQueryPath q → (filesFold files a).entries q = match revLookup files q with | some bs => some (.file bs) | none => a.entries q) ∧
    (∀ q, (∀ d ∈ pqTopDirNames, q = [d] → False) → a.entries q ≠ some .dir → (filesFold files a).entries q ≠ some .dir) ∧
    (∀ q, ¬ IsFileQueryPath q → fileOfEntry (a.entries q) = none → fileOfEntry ((filesFold files a).entries q) = none) := by
  induction files generalizing a with
  | nil => exact ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  | cons f rest ih =>
    rcases f with ⟨p, bs⟩; have hf0 := hflat (p, bs) (List.mem_cons_self ..); have hfp_q := flat_mem_isFileQueryPath hflat (List.mem_cons_self ..)
    let step := (((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
    obtain ⟨ih_dir, ih_q, ih_ndir, ih_nf⟩ := ih (fun x hx => hflat x (List.mem_cons_of_mem _ hx)) step
    have hstep_entries : ∀ u : FsPath, step.entries u = if u = normalizePath p then some (.file bs) else if u ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast then some .dir else a.entries u := fun u => by
      dsimp only [step, FsState.setFile, FsState.setEntry]
      by_cases hu : u = normalizePath p
      · subst hu; simp
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte, hu]
        rcases hf0 with ⟨r, _, hnorm⟩ | ⟨sec, _, sub, hnorm⟩
        · rw [hnorm]; simp [FsPath.nonEmptyPrefixes]
        · rw [hnorm]; simp [FsPath.nonEmptyPrefixes, beq_iff_eq]
    have hanc_top : ∀ u ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast, ∃ d ∈ pqTopDirNames, u = [d] := fun u hu => by
      rcases hf0 with ⟨r, _, hnorm⟩ | ⟨sec, hsec, sub, hnorm⟩
      · rw [hnorm] at hu; simp [FsPath.nonEmptyPrefixes] at hu
      · rw [hnorm] at hu; simp [FsPath.nonEmptyPrefixes] at hu; exact ⟨sec, (sec_in_topDirs hsec).1, hu⟩
    have hff : filesFold ((p, bs) :: rest) a = filesFold rest step := rfl; rw [hff]
    refine ⟨fun d hd_top hd_dir => ih_dir d hd_top ?_, fun q hq => ?_, fun q hq_nt hnd => ih_ndir q hq_nt ?_, fun q hnq hnf => ih_nf q hnq ?_⟩
    · rw [hstep_entries [d]]; simp only [show [d] ≠ normalizePath p from fun he => hfp_q.2.1 d hd_top he.symm, ↓reduceIte]; split <;> [rfl; exact hd_dir]
    · rw [ih_q q hq]; dsimp only [revLookup]; cases revLookup rest q with
      | some _ => rfl
      | none =>
        rw [hstep_entries q]; by_cases hqp : normalizePath p = q
        · subst hqp; simp
        · have hna : q ∉ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast := fun ha => let ⟨d, hd, hqd⟩ := hanc_top q ha; hq.2.1 d hd hqd
          simp [hqp, Ne.symm hqp, hna]
    · rw [hstep_entries q]; by_cases hqp : q = normalizePath p
      · simp [hqp]
      · have hna : q ∉ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast := fun ha => let ⟨d, hd, hqd⟩ := hanc_top q ha; hq_nt d hd hqd
        simp [hqp, hna, hnd]
    · rw [hstep_entries q]; simp only [show q ≠ normalizePath p from fun he => hnq (he ▸ hfp_q), ↓reduceIte]; split <;> [rfl; exact hnf]

private theorem foldl_setEntry_dir (fs : FsState) (l : List FsPath) (q : FsPath) :
    (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q = if q ∈ l then some .dir else fs.entries q := by
  induction l generalizing fs with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp only [List.mem_cons, FsState.setEntry, beq_iff_eq]; by_cases hqx : q = x <;> simp [hqx]

private theorem partyDir_pref_not_fq {d0 : String} (hd0 : d0 ∈ partyDirs ∨ d0 = bundleDir) {q : FsPath} (hq : IsFileQueryPath q) :
    q ∉ FsPath.nonEmptyPrefixes (normalizePath d0) := by
  intro hm
  have hcheck : ∀ d ∈ partyDirs ++ [bundleDir], ∀ p ∈ FsPath.nonEmptyPrefixes (normalizePath d),
      (∃ t ∈ pqTopDirNames, p = [t]) ∨ (p.length = 2 ∧ p.head? = some "public") := by decide
  rcases hcheck d0 (hd0.elim (List.mem_append_left _) (fun hr => hr ▸ List.mem_append_right _ (by simp))) q hm with ⟨t, ht, hqt⟩ | ⟨hl, hh⟩
  · exact hq.2.1 t ht hqt
  · rcases q with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩ <;> simp at hl hh; exact hq.2.2 s2 (hh ▸ rfl)

theorem dirsFold_partyDirs_entries (extraDirs : List String) (hextra : ∀ d ∈ extraDirs, d = bundleDir) :
    (∀ d ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"],
      (dirsFold (partyDirs ++ extraDirs) {}).entries [d] = some .dir) ∧
    (bundleDir ∈ extraDirs → (dirsFold (partyDirs ++ extraDirs) {}).entries [bundleDir] = some .dir) ∧
    (∀ q, IsFileQueryPath q → (dirsFold (partyDirs ++ extraDirs) {}).entries q = none) := by
  have hstep : ∀ (ds : List String) (fs : FsState), (∀ d ∈ ds, d ∈ partyDirs ∨ d = bundleDir) →
      (∀ d, fs.entries [d] = some .dir → (dirsFold ds fs).entries [d] = some .dir) ∧
      (∀ d ∈ ds, d ∈ pqTopDirNames → (dirsFold ds fs).entries [d] = some .dir) ∧
      (∀ q, IsFileQueryPath q → fs.entries q = none → (dirsFold ds fs).entries q = none) := by
    intro ds; induction ds with
    | nil => exact fun _ _ => ⟨fun _ h => h, fun _ h _ => False.elim (List.not_mem_nil h), fun _ _ h => h⟩
    | cons d0 rest ih =>
      intro fs hds; let fs1 := (FsPath.nonEmptyPrefixes (normalizePath d0)).foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
      obtain ⟨ih1, ih2, ih3⟩ := ih fs1 (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      have hdf : dirsFold (d0 :: rest) fs = dirsFold rest fs1 := rfl; rw [hdf]
      refine ⟨fun d hd_fs => ih1 d (by dsimp only [fs1]; rw [foldl_setEntry_dir]; split <;> [rfl; exact hd_fs]), fun d hd_m hd_t => ?_,
        fun q hq hn => ih3 q hq (by dsimp only [fs1]; rw [foldl_setEntry_dir]; simp [partyDir_pref_not_fq (hds d0 (List.mem_cons_self ..)) hq, hn])⟩
      rcases List.mem_cons.mp hd_m with rfl | hd_r
      · apply ih1 d; dsimp only [fs1]; rw [foldl_setEntry_dir]
        have hms : ∀ t ∈ pqTopDirNames, [t] ∈ FsPath.nonEmptyPrefixes (normalizePath t) := by decide
        simp [hms d hd_t]
      · exact ih2 d hd_r hd_t
  obtain ⟨_, h2, h3⟩ := hstep (partyDirs ++ extraDirs) {} (fun d hd => (List.mem_append.mp hd).elim Or.inl (fun h2 => Or.inr (hextra d h2)))
  refine ⟨fun d hd => ?_, fun hb => h2 bundleDir (List.mem_append_right _ hb) (by decide),
    fun q hq => h3 q hq (by change (if q.isEmpty then some FsEntry.dir else none) = none; cases q <;> [exact absurd rfl hq.1; rfl])⟩
  have hm : ∀ x ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"],
      x ∈ partyDirs ∧ x ∈ pqTopDirNames := by decide
  exact h2 d (List.mem_append_left _ (hm d hd).1) (hm d hd).2

theorem fileOfEntry_filesFold_flat {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) (dirs : List String) (q : FsPath) :
    fileOfEntry ((filesFold files (dirsFold dirs {})).entries q) = if isFileQueryPathB q then revLookup files q else none := by
  obtain ⟨_, hfq, _, hnfq⟩ := filesFold_entries_of_flat hflat (dirsFold dirs {}); have hno := NoFiles.dirsFold_none dirs q
  by_cases hq : isFileQueryPathB q = true
  · simp only [hq, ↓reduceIte, hfq q ((isFileQueryPathB_iff q).mp hq)]; cases revLookup files q <;> [exact hno; rfl]
  · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact hnfq q (fun h => absurd ((isFileQueryPathB_iff q).mpr h) (by simp [hq])) hno

theorem filesOf_eq_of_flat {files : List (String × List (BitVec 8))} (hflat : FlatTwoTierFiles files) (p : String) :
    filesOf files p = if normalizePath p ∈ stdioPaths.map normalizePath then none else if isFileQueryPathB (normalizePath p) then revLookup files (normalizePath p) else none := by
  unfold filesOf fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]; show fileOfEntry ((initFsState { files := files }).files p) = _
    simp only [FsState.files, FsState.getEntry]
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false => rw [initFsState_entries { files := files } (normalizePath p) hstd]; exact fileOfEntry_filesFold_flat hflat [] (normalizePath p)

/-! ## 3. `CommitStoresValid` & `fsView` of `commitStoresEntries` ↔ `filesOf` Updates -/

@[expose] def storeCommitDirNames : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]
@[expose] def ValidStoreKey (k : List (BitVec 8)) : Prop := 1 ≤ k.length ∧ k.length ≤ 250 ∧ 0#8 ∉ k ∧ ValidComp (cStringOfBytes k)
@[expose] def dirChangesToFiles (dirBytes : List (BitVec 8)) (ch : DirChanges) : List (String × List (BitVec 8)) := ch.map fun (k, v) => (cStringOfBytes (dirEffectivePath dirBytes k), v)
@[expose] def storesChangesToFiles (st : StoresState) : List (String × List (BitVec 8)) :=
  dirChangesToFiles [] st.identityOwn ++ dirChangesToFiles identitiesDirBytes st.identityPeers ++
  dirChangesToFiles signedPreKeysDirBytes st.signed ++ dirChangesToFiles oneTimeKyberDirBytes st.kyberOneTime ++
  dirChangesToFiles lastResortKyberDirBytes st.kyberLastResort ++ dirChangesToFiles oneTimePreKeysDirBytes st.oneTime ++
  dirChangesToFiles sessionsDirBytes st.sessions ++ dirChangesToFiles pubDirBytes st.pubDir

theorem validComp_storeDirs :
    ValidComp "identities" ∧ ValidComp "sessions" ∧ ValidComp "signed-pre-keys" ∧ ValidComp "one-time-pre-keys" ∧
    ValidComp "one-time-kyber-pre-keys" ∧ ValidComp "last-resort-kyber-pre-keys" ∧ ValidComp "bundle" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem commitDirValid_and_entries {dirBytes : List (BitVec 8)} {dirStr : String}
    (hdir_ne : dirBytes.isEmpty = false) (hdir_len : dirBytes.length ≤ 32) (hdir_nul : 0#8 ∉ dirBytes)
    (hdir_str : cStringOfBytes dirBytes = dirStr) (hdir_comp : ValidComp dirStr) (hdir_mem : dirStr ∈ storeCommitDirNames) :
    ∀ (ch : DirChanges) (entries : FsPath → Option FsEntry),
      (∀ kv ∈ ch, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) →
      (∀ d ∈ storeCommitDirNames, entries [d] = some .dir) → (∀ q, IsFileQueryPath q → entries q ≠ some .dir) →
      CommitDirValid dirBytes entries ch ∧ FlatTwoTierFiles (dirChangesToFiles dirBytes ch) ∧
      (∀ d ∈ storeCommitDirNames, (commitDirChanges dirBytes entries ch) [d] = some .dir) ∧
      (∀ q, IsFileQueryPath q → (commitDirChanges dirBytes entries ch) q ≠ some .dir) ∧
      (∀ q, fileOfEntry ((commitDirChanges dirBytes entries ch) q) =
        if isFileQueryPathB q then (revLookup (dirChangesToFiles dirBytes ch) q).or (fileOfEntry (entries q)) else fileOfEntry (entries q)) := by
  have hdir_sec : dirStr ∈ pqFileSecNames := (by decide : ∀ x ∈ storeCommitDirNames, x ∈ pqFileSecNames) dirStr hdir_mem
  intro ch; induction ch with
  | nil =>
    intro entries _ hdirs hndir; refine ⟨trivial, fun _ h => False.elim (List.not_mem_nil h), hdirs, hndir, fun q => ?_⟩
    simp only [commitDirChanges, dirChangesToFiles, List.map_nil, revLookup]; split <;> cases fileOfEntry (entries q) <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; intro entries hch hdirs hndir
    obtain ⟨⟨hk1, hk250, hk_nul, hk_comp⟩, hv_max⟩ := hch (k, v) (List.mem_cons_self ..); dsimp only at hk1 hk250 hk_nul hk_comp hv_max
    have heff_eq : dirEffectivePath dirBytes k = pathBytes dirBytes k := by simp [dirEffectivePath, hdir_ne]
    have heff_str : cStringOfBytes (dirEffectivePath dirBytes k) = dirStr ++ "/" ++ cStringOfBytes k := by rw [heff_eq, cStringOfBytes_pathBytes, hdir_str]
    have hnorm : normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) = [dirStr, cStringOfBytes k] := by rw [heff_str]; exact normalizePath_pair hdir_comp hk_comp
    have hfq_p : IsFileQueryPath [dirStr, cStringOfBytes k] := ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with hs _; exact (sec_in_topDirs hdir_sec).2 hs⟩
    let entries1 := updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))
    have hvalid_entry : CommitEntryValid entries dirBytes k v := by
      unfold CommitEntryValid; dsimp only
      refine ⟨hk1, by omega, by omega, by rw [heff_eq]; unfold pathBytes; simp; omega, ?_, hv_max,
        by rw [heff_str]; exact validRelFilePath_pair hdir_comp hk_comp, by rw [hnorm]; exact hndir _ hfq_p,
        by rw [heff_str]; exact ancestorWalkErrno_pair { entries := entries } hdir_comp hk_comp (hdirs dirStr hdir_mem)⟩
      rw [heff_eq]; unfold pathBytes; simp only [List.mem_append, List.mem_singleton]
      rintro ((h1 | h2) | h3) <;> [exact hdir_nul h1; (revert h2; decide); exact hk_nul h3]
    have hdirs1 : ∀ d ∈ storeCommitDirNames, entries1 [d] = some .dir := fun d hd => by dsimp only [entries1]; rw [hnorm, AtomSep.updateFsEntries_ne _ _ (by simp)]; exact hdirs d hd
    have hndir1 : ∀ q, IsFileQueryPath q → entries1 q ≠ some .dir := fun q hq => by
      dsimp only [entries1]; by_cases hqp : q = normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))
      · subst hqp; simp
      · rw [AtomSep.updateFsEntries_ne _ _ hqp]; exact hndir q hq
    obtain ⟨ih_val, ih_flat, ih_dirs, ih_ndir, ih_foe⟩ := ih entries1 (fun x hx => hch x (List.mem_cons_of_mem _ hx)) hdirs1 hndir1
    refine ⟨⟨hvalid_entry, ih_val⟩, fun f hf => by simp only [dirChangesToFiles, List.map_cons, List.mem_cons] at hf; exact hf.elim (fun hr => hr ▸ Or.inr ⟨dirStr, hdir_sec, cStringOfBytes k, hnorm⟩) (ih_flat f), ih_dirs, ih_ndir, fun q => ?_⟩
    simp only [commitDirChanges]; rw [ih_foe q]
    have hrev_cons : revLookup (dirChangesToFiles dirBytes ((k, v) :: rest)) q =
        match revLookup (dirChangesToFiles dirBytes rest) q with | some w => some w | none => if normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) = q then some v else none := rfl
    rw [hrev_cons]
    by_cases hq : isFileQueryPathB q = true
    · simp only [hq, ↓reduceIte]; cases revLookup (dirChangesToFiles dirBytes rest) q with
      | some _ => rfl
      | none =>
        dsimp only [Option.or, entries1]; by_cases hqp : normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) = q
        · subst hqp; simp [fileOfEntry]
        · simp [hqp, AtomSep.updateFsEntries_ne _ _ (Ne.symm hqp)]
    · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte, entries1]
      rw [AtomSep.updateFsEntries_ne _ _ (fun he => absurd ((isFileQueryPathB_iff _).mpr hfq_p) (by rw [← hnorm, ← he]; simp [hq]))]

@[expose] def StoresCommitBounded (st : StoresState) : Prop :=
  st.identityOwn = [] ∧ st.signed = [] ∧ st.pubDir = [] ∧ totalStoresEntries st ≤ 6 ∧
  (∀ kv ∈ st.identityPeers, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.kyberOneTime, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.kyberLastResort, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.oneTime, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE) ∧
  (∀ kv ∈ st.sessions, ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)

theorem commitStoresValid_and_fsView {i : ProcessInputs} {extraDirs : List String} {st : StoresState}
    (hdirs_eq : i.dirs = partyDirs ++ extraDirs) (hextra : ∀ d ∈ extraDirs, d = bundleDir) (hflat : FlatTwoTierFiles i.files) (hbnd : StoresCommitBounded st) :
    CommitStoresValid (initFsState i).entries st ∧ FlatTwoTierFiles (storesChangesToFiles st) ∧
    fsView { initFsState i with entries := commitStoresEntries (initFsState i).entries st } = filesOf (i.files ++ storesChangesToFiles st) := by
  rcases hbnd with ⟨ho0, hs0, hp0, htot, hpeers, hkot, hklr, hot, hsess⟩
  have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
  obtain ⟨hd_base, _, hnfq_base⟩ := dirsFold_partyDirs_entries extraDirs hextra
  obtain ⟨hf_dirs, _, hf_ndir, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  have hdirs0 : ∀ d ∈ storeCommitDirNames, (initFsState i).entries [d] = some .dir := fun d hd => by
    rw [he_init]
    have hm : ∀ x ∈ storeCommitDirNames, x ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"] ∧ x ∈ pqTopDirNames := by decide
    exact hf_dirs d (hm d hd).2 (hdirs_eq ▸ hd_base d (hm d hd).1)
  have hndir0 : ∀ q, IsFileQueryPath q → (initFsState i).entries q ≠ some .dir := fun q hq => by
    rw [he_init]; refine hf_ndir q (fun d hd he => hq.2.1 d hd he) ?_; rw [hdirs_eq, hnfq_base q hq]; simp
  obtain ⟨vc_id, vc_se, _, vc_opk, vc_kot, vc_klr, _⟩ := validComp_storeDirs; have hs_strs := cStringOfBytes_static
  obtain ⟨cv1, fl1, dr1, nd1, fe1⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.1 vc_id (by decide) st.identityPeers (initFsState i).entries hpeers hdirs0 hndir0
  obtain ⟨cv3, fl3, dr3, nd3, fe3⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.2.2.2.1 vc_kot (by decide) st.kyberOneTime _ hkot dr1 nd1
  obtain ⟨cv4, fl4, dr4, nd4, fe4⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.2.2.2.2.1 vc_klr (by decide) st.kyberLastResort _ hklr dr3 nd3
  obtain ⟨cv5, fl5, dr5, nd5, fe5⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.2.2.1 vc_opk (by decide) st.oneTime _ hot dr4 nd4
  obtain ⟨cv6, fl6, _, _, fe6⟩ := commitDirValid_and_entries (by decide) (by decide) (by decide) hs_strs.2.2.2.2.2.1 vc_se (by decide) st.sessions _ hsess dr5 nd5
  have hnil_d : ∀ b, dirChangesToFiles b [] = [] := fun _ => rfl
  have hflat_st : FlatTwoTierFiles (storesChangesToFiles st) := by
    unfold storesChangesToFiles; rw [ho0, hs0, hp0]; simp only [hnil_d, List.nil_append, List.append_nil]
    exact flatTwoTierFiles_append (flatTwoTierFiles_append (flatTwoTierFiles_append (flatTwoTierFiles_append fl1 fl3) fl4) fl5) fl6
  refine ⟨by unfold CommitStoresValid; rw [ho0, hs0, hp0]; simp only [commitDirChanges, CommitDirValid]; exact ⟨htot, trivial, cv1, trivial, cv3, cv4, cv5, cv6, trivial⟩, hflat_st, ?_⟩
  funext p; rw [filesOf_eq_of_flat (flatTwoTierFiles_append hflat hflat_st) p]; unfold fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]; show fileOfEntry (if (normalizePath p).isEmpty then some .dir else commitStoresEntries (initFsState i).entries st (normalizePath p)) = _
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold commitStoresEntries storesChangesToFiles; rw [ho0, hs0, hp0]
      simp only [commitDirChanges, hnil_d, List.nil_append, List.append_nil]
      rw [fe6, fe5, fe4, fe3, fe1, he_init, fileOfEntry_filesFold_flat hflat i.dirs (normalizePath p)]
      by_cases hfq : isFileQueryPathB (normalizePath p) = true
      · simp only [hfq, ↓reduceIte, revLookup_append, Option.or_assoc]
      · simp only [Bool.not_eq_true] at hfq; simp [hfq]

end LibsignalBinary.Proofs.Cli.MainBridge1
