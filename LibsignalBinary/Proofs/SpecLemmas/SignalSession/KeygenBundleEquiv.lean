/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir

/-!
# Pure `keygen` Public-Directory ↔ `publicBundleOf` Equivalence & Spec-Domain Preservation

Proves two pure functional bridges for `pqKeygenModel` (`LibsignalBinary/Specifications/SignalSession/PqDir.lean`):
1. `keygen_public_bundle_eq_publicBundleOf`: verbatim 4–5 file copy from `encodePublicDir pub`
   into `"bundle/"` equals `filesOf ((publicBundleOf b).files "bundle")` for any valid
   `(useOtKyber, useOpk)` selection (`n ≤ 100`), exposing every field of `b`.
2. `pqKeygenModel_inSpecDomain`: the `PqParty` produced by `pqKeygenModel` satisfies
   `PqxdhPartyInSpecDomain W st` for every `n ≤ 100`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv

open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields djbKey keyPairOf kyberKey partyAddressName
)
open CryptoVerification.SignalSession (
  Address KeygenPublicDir PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain
  PublicBundle baseKeysBytes baseKeysFile encodeDir encodePublicDir fileCapBytes filesOf fsView
  keygenTapeLen kyberRecordBytes le32 oneTimeRecordBytes partyAddress pqKeygenModel
  publicBundleOf publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile signedRecordBytes stdioPaths textBytes
)

/-! ## 1. `filesOf` Lookup Helpers for Disjoint Flat Public Directories -/

private def addFileEntry (fs : Arm64.FsState) (e : String × List (BitVec 8)) : Arm64.FsState :=
  let withAnc := ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs
  withAnc.setFile e.1 (some (.file e.2))

private theorem initFsState_files_entries (files : List (String × List (BitVec 8))) :
    (Arm64.Process.initFsState { files := files }).entries =
      (files.foldl addFileEntry ({} : Arm64.FsState)).entries := rfl

private theorem foldl_setEntry_entries_ne (prefs : List Arm64.FsPath) (v : Option Arm64.FsEntry)
    (np : Arm64.FsPath) (fs : Arm64.FsState) (hnot : np ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref v) fs).entries np = fs.entries np := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : np ≠ hd := fun h => hnot (by simp [h])
    have htl : np ∉ tl := fun h => hnot (List.mem_cons_of_mem hd h)
    rw [List.foldl_cons, ih _ htl]
    simp [Arm64.FsState.setEntry, hne]

private theorem addFileEntry_entries_self (fs : Arm64.FsState) (p : String) (bs : List (BitVec 8)) :
    (addFileEntry fs (p, bs)).entries (Arm64.normalizePath p) = some (.file bs) := by
  simp [addFileEntry, Arm64.FsState.setFile, Arm64.FsState.setEntry]

private theorem setEntry_entries_ne (fs : Arm64.FsState) (p q : Arm64.FsPath)
    (v : Option Arm64.FsEntry) (hne : q ≠ p) :
    (fs.setEntry p v).entries q = fs.entries q := by
  simp [Arm64.FsState.setEntry, hne]

private theorem addFileEntry_entries_ne (fs : Arm64.FsState) (e : String × List (BitVec 8))
    (np : Arm64.FsPath)
    (hne : np ≠ Arm64.normalizePath e.1)
    (hanc : np ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast) :
    (addFileEntry fs e).entries np = fs.entries np := by
  rw [addFileEntry, Arm64.FsState.setFile, setEntry_entries_ne _ _ _ _ hne]
  exact foldl_setEntry_entries_ne _ _ np fs hanc

private theorem foldl_addFileEntry_entries_preserved (rest : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) (np : Arm64.FsPath)
    (h : ∀ e ∈ rest,
      np ≠ Arm64.normalizePath e.1 ∧
      np ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast) :
    (rest.foldl addFileEntry fs).entries np = fs.entries np := by
  induction rest generalizing fs with
  | nil => rfl
  | cons e tl ih =>
    have he := h e (List.mem_cons_self)
    rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem e hx))]
    exact addFileEntry_entries_ne fs e np he.1 he.2

private theorem filesOf_split_eq (l₁ l₂ : List (String × List (BitVec 8)))
    (p : String) (bs : List (BitVec 8))
    (hne_nil : (Arm64.normalizePath p).isEmpty = false)
    (hnot_stdio : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath)
    (hdisj : ∀ e ∈ l₂,
      Arm64.normalizePath p ≠ Arm64.normalizePath e.1 ∧
      Arm64.normalizePath p ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast) :
    filesOf (l₁ ++ (p, bs) :: l₂) p = some bs := by
  unfold filesOf fsView
  simp only [hnot_stdio, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry, hne_nil,
    Bool.false_eq_true]
  rw [initFsState_files_entries, List.foldl_append, List.foldl_cons,
    foldl_addFileEntry_entries_preserved l₂ _ _ hdisj, addFileEntry_entries_self]

/-! ## 2. Symbolic Normalization & Injectivity for Key ID Paths -/

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using
    congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem toString_inj_lt102 {a b : Nat} (_ha : a < 102) (_hb : b < 102)
    (h : toString a = toString b) : a = b :=
  toString_nat_inj h

private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  have h1 : "1".toList = ['1'] := by decide
  have hd1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl
  simp [h1, hd1]

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: cs) = AsmCore.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq
    injection heq with hc' _
    exact absurd hc' hc
  · rename_i c' cs' _ heq
    injection heq with h1 h2
    subst h1 h2
    rfl

private theorem splitSlash_go_slash (cur cs : List Char) :
    AsmCore.splitSlash.go cur ('/' :: cs) = String.ofList cur.reverse :: AsmCore.splitSlash.go [] cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  rfl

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

private theorem toString_nat_chars_ne_slash_dot (a : Nat) :
    (∀ c ∈ (toString a).toList, c ≠ '/') ∧ (toString a).isEmpty = false ∧ toString a ≠ "." := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hne_nil : (toString a).toList ≠ [] := hl ▸ Nat.toDigits_ne_nil
  refine ⟨?_, ?_, ?_⟩
  · intro c hc heq
    have hd := hdig c hc
    subst heq
    exact absurd hd (by decide)
  · cases h : (toString a).isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h
      exact absurd (congrArg String.toList h) hne_nil
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    exact absurd (hdig '.' hdot) (by decide)

private theorem normalizePath_public_sub_nat (sub : String)
    (hsub_slash : ∀ c ∈ sub.toList, c ≠ '/')
    (hsub_keep : (!sub.isEmpty && sub != ".") = true) (a : Nat) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
  obtain ⟨hslash, hempty, hdot⟩ := toString_nat_chars_ne_slash_dot a
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) =
      ["public", sub, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl : "/".toList = ['/'] := by decide
    rw [hpub, hsl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (fun _ hc h => absurd (h ▸ hc) (by decide)),
      splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hsub_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  have hpub_keep : (!"public".isEmpty && "public" != ".") = true := by decide
  have hndot : (toString a != ".") = true := by rw [bne_iff_ne]; exact hdot
  simp only [List.filter_cons, List.filter_nil, hpub_keep, hsub_keep, hempty, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem normalizePath_opk_lt102 {a : Nat} (_ha : a < 102) :
    Arm64.normalizePath ("public/one-time-pre-keys/" ++ toString a) =
      ["public", "one-time-pre-keys", toString a] := by
  have h := normalizePath_public_sub_nat "one-time-pre-keys"
    (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) a
  exact h

private theorem normalizePath_kot_lt102 {a : Nat} (_ha : a < 102) :
    Arm64.normalizePath ("public/one-time-kyber-pre-keys/" ++ toString a) =
      ["public", "one-time-kyber-pre-keys", toString a] := by
  have h := normalizePath_public_sub_nat "one-time-kyber-pre-keys"
    (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) a
  exact h

private theorem list_range_split {n : Nat} (j : Fin n) :
    List.range n = List.range j.val ++ j.val :: (List.range (n - 1 - j.val)).map (· + (j.val + 1)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    simp only [List.getElem_range]
    by_cases hlt : i < j.val
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      by_cases heq : i = j.val
      · subst heq; simp
      · have hpos : 0 < i - j.val := by omega
        obtain ⟨m, hm⟩ : ∃ m, i - j.val = m + 1 := ⟨i - j.val - 1, by omega⟩
        simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        omega

private theorem nonEmptyPrefixes_two (a b : String) :
    (Arm64.FsPath.nonEmptyPrefixes [a, b]).dropLast = [[a]] := rfl

private theorem nonEmptyPrefixes_three (a b c : String) :
    (Arm64.FsPath.nonEmptyPrefixes [a, b, c]).dropLast = [[a], [a, b]] := rfl

private theorem normalizePath_public_id :
    Arm64.normalizePath publicIdentityKeyFile = ["public", "identity-key"] := by decide

private theorem normalizePath_public_reg :
    Arm64.normalizePath publicRegistrationIdFile = ["public", "registration-id"] := by decide

private theorem publicSignedPreKeyFile_one :
    publicSignedPreKeyFile 1#32 = "public/signed-pre-keys/1" := by
  unfold publicSignedPreKeyFile
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [h1, toString_one]; rfl

private theorem publicLastResortKyberPreKeyFile_one :
    publicLastResortKyberPreKeyFile 1#32 = "public/last-resort-kyber-pre-keys/1" := by
  unfold publicLastResortKyberPreKeyFile
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [h1, toString_one]; rfl

private theorem normalizePath_public_spk1 :
    Arm64.normalizePath (publicSignedPreKeyFile 1#32) = ["public", "signed-pre-keys", "1"] := by
  rw [publicSignedPreKeyFile_one]; decide

private theorem normalizePath_public_klr1 :
    Arm64.normalizePath (publicLastResortKyberPreKeyFile 1#32) =
      ["public", "last-resort-kyber-pre-keys", "1"] := by
  rw [publicLastResortKyberPreKeyFile_one]; decide

private theorem normalizePath_stdio :
    stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide

private theorem not_mem_stdio_of_public {s : List String} :
    ("public" :: s) ∉ stdioPaths.map Arm64.normalizePath := by
  rw [normalizePath_stdio]; simp

/-! ## 3. Theorem 1: `keygen_public_bundle_eq_publicBundleOf` -/

/-- Selecting the signed pre-key (`1`), any published Kyber pre-key (`1` = last-resort or
`2..n+1` = one-time), and an optional one-time X25519 pre-key (`1..n`) from `public/` yields the
exact byte contents of `(publicBundleOf b).files "bundle"`. -/
theorem keygen_public_bundle_eq_publicBundleOf
    (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (useOtKyber : Option (Fin n)) (useOpk : Option (Fin n)) :
    let (st, pub) := pqKeygenModel W xeddsaSign P n t
    let fs := filesOf (encodePublicDir pub)
    let kpkPath := match useOtKyber with
      | none   => "public/last-resort-kyber-pre-keys/1"
      | some j => s!"public/one-time-kyber-pre-keys/{j.val + 2}"
    let assembled : List (String × List (BitVec 8)) :=
      [("bundle/identity-key",    (fs "public/identity-key").getD []),
       ("bundle/registration-id", (fs "public/registration-id").getD []),
       ("bundle/signed-pre-key",  (fs "public/signed-pre-keys/1").getD []),
       ("bundle/kyber-pre-key",   (fs kpkPath).getD [])] ++
      match useOpk with
      | none   => []
      | some j => [("bundle/one-time-pre-key", (fs s!"public/one-time-pre-keys/{j.val + 1}").getD [])]
    ∃ b : PreKeyBundleFields,
      filesOf assembled = filesOf ((publicBundleOf b).files "bundle") ∧
      b.idPub = (keyPairOf W.C st.me.idPriv).publicKey.bytes ∧
      b.regId = st.me.regId ∧
      b.spkId = 1#32 ∧
      (∃ spk, st.signed = [(1#32, spk)] ∧
        b.spkPub = (keyPairOf W.C spk.priv).publicKey.bytes ∧
        b.spkSig = spk.sig) ∧
      (match useOtKyber with
        | none => ∃ klr, st.kyberLastResort = [(1#32, klr, [])] ∧
            b.kpkId = 1#32 ∧ b.kpkPub = klr.pub ∧ b.kpkSig = klr.sig
        | some j => ∃ kot, st.kyberOneTime[j.val]? = some (BitVec.ofNat 32 (j.val + 2), some kot) ∧
            b.kpkId = BitVec.ofNat 32 (j.val + 2) ∧ b.kpkPub = kot.pub ∧ b.kpkSig = kot.sig) ∧
      (match useOpk with
        | none => b.opk = none
        | some j => ∃ opkSk, st.oneTime[j.val]? = some (BitVec.ofNat 32 (j.val + 1), some opkSk) ∧
            b.opk = some (BitVec.ofNat 32 (j.val + 1), (keyPairOf W.C opkSk).publicKey.bytes)) := by
  dsimp only [pqKeygenModel]
  -- Local abbreviations matching `pqKeygenModel`
  let sliceVec (off len : Nat) : List.Vector (BitVec 8) len :=
    CryptoGames.MLKEM.toByteVec len ((t.toList.drop off).take len)
  let idPriv  := CryptoGames.Ratchet.clampScalar (sliceVec 0 32)
  let idPubV  := (keyPairOf W.C idPriv).publicKey.bytes
  let idPub   := djbKey idPubV
  let regId   := CryptoVerification.SignalSession.le32Val ((t.toList.drop 32).take 4)
  let spkPriv := CryptoGames.Ratchet.clampScalar (sliceVec 36 32)
  let spkPubV := (keyPairOf W.C spkPriv).publicKey.bytes
  let spkPub  := djbKey spkPubV
  let spkSig  := xeddsaSign idPriv spkPub (sliceVec 68 64)
  let klrPair := CryptoGames.MLKEM.kyber1024KeyPair
    (CryptoVerification.SignalSession.stride4Bytes64 t.toList 132).toList
  let klrPub  := CryptoGames.MLKEM.toByteVec 1568 klrPair.1
  let klrSec  := CryptoGames.MLKEM.toByteVec 3168 klrPair.2
  let klrSig  := xeddsaSign idPriv (kyberKey klrPub) (sliceVec 388 64)
  let klrKey : PqKyberKey := ⟨klrPub, klrSec, klrSig, 0#64⟩
  let iterFn (k : Nat) :=
    let off     := 452 + 352 * k
    let opkId   := BitVec.ofNat 32 (k + 1)
    let opkPriv := CryptoGames.Ratchet.clampScalar (sliceVec off 32)
    let opkPub  := djbKey (keyPairOf W.C opkPriv).publicKey.bytes
    let kotId   := BitVec.ofNat 32 (k + 2)
    let kotPair := CryptoGames.MLKEM.kyber1024KeyPair
      (CryptoVerification.SignalSession.stride4Bytes64 t.toList (off + 32)).toList
    let kotPub  := CryptoGames.MLKEM.toByteVec 1568 kotPair.1
    let kotSec  := CryptoGames.MLKEM.toByteVec 3168 kotPair.2
    let kotSig  := xeddsaSign idPriv (kyberKey kotPub) (sliceVec (off + 288) 64)
    (opkId, opkPriv, opkPub, kotId, (⟨kotPub, kotSec, kotSig, 0#64⟩ : PqKyberKey))
  let iters := (List.range n).map iterFn
  let st : PqParty :=
    { party           := P
      me              := ⟨idPriv, regId⟩
      peerId          := none
      session         := none
      signed          := [(1#32, ⟨spkPriv, spkSig, 0#64⟩)]
      oneTime         := iters.map fun (id, sk, _, _, _) => (id, some sk)
      kyberOneTime    := iters.map fun (_, _, _, kid, k) => (kid, some k)
      kyberLastResort := [(1#32, klrKey, [])] }
  let pub : KeygenPublicDir :=
    { identityKey  := idPub
      regId        := regId
      signedPreKey := (1#32, spkPub, spkSig.toList)
      lastResort   := (1#32, kyberKey klrPub, klrSig.toList)
      oneTime      := iters.map fun (id, _, pk, _, _) => (id, pk)
      kyberOneTime := iters.map fun (_, _, _, kid, k) => (kid, kyberKey k.pub, k.sig.toList) }
  change let fs := filesOf (encodePublicDir pub)
    let kpkPath := match useOtKyber with
      | none   => "public/last-resort-kyber-pre-keys/1"
      | some j => s!"public/one-time-kyber-pre-keys/{j.val + 2}"
    let assembled : List (String × List (BitVec 8)) :=
      [("bundle/identity-key",    (fs "public/identity-key").getD []),
       ("bundle/registration-id", (fs "public/registration-id").getD []),
       ("bundle/signed-pre-key",  (fs "public/signed-pre-keys/1").getD []),
       ("bundle/kyber-pre-key",   (fs kpkPath).getD [])] ++
      match useOpk with
      | none   => []
      | some j => [("bundle/one-time-pre-key", (fs s!"public/one-time-pre-keys/{j.val + 1}").getD [])]
    ∃ b : PreKeyBundleFields,
      filesOf assembled = filesOf ((publicBundleOf b).files "bundle") ∧
      b.idPub = (keyPairOf W.C st.me.idPriv).publicKey.bytes ∧
      b.regId = st.me.regId ∧
      b.spkId = 1#32 ∧
      (∃ spk, st.signed = [(1#32, spk)] ∧
        b.spkPub = (keyPairOf W.C spk.priv).publicKey.bytes ∧
        b.spkSig = spk.sig) ∧
      (match useOtKyber with
        | none => ∃ klr, st.kyberLastResort = [(1#32, klr, [])] ∧
            b.kpkId = 1#32 ∧ b.kpkPub = klr.pub ∧ b.kpkSig = klr.sig
        | some j => ∃ kot, st.kyberOneTime[j.val]? = some (BitVec.ofNat 32 (j.val + 2), some kot) ∧
            b.kpkId = BitVec.ofNat 32 (j.val + 2) ∧ b.kpkPub = kot.pub ∧ b.kpkSig = kot.sig) ∧
      (match useOpk with
        | none => b.opk = none
        | some j => ∃ opkSk, st.oneTime[j.val]? = some (BitVec.ofNat 32 (j.val + 1), some opkSk) ∧
            b.opk = some (BitVec.ofNat 32 (j.val + 1), (keyPairOf W.C opkSk).publicKey.bytes))
  dsimp only
  -- Helper descriptions of the two tail lists in `encodePublicDir pub`
  let otList := pub.oneTime.map fun (id, pk) => (publicOneTimePreKeyFile id, le32 id ++ pk)
  let kotList := pub.kyberOneTime.map fun (id, pk, sig) =>
    (publicOneTimeKyberPreKeyFile id, le32 id ++ pk ++ sig)
  have hEnc : encodePublicDir pub =
      [(publicIdentityKeyFile, idPub),
       (publicRegistrationIdFile, le32 regId),
       (publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList),
       (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList)] ++
      otList ++ kotList := rfl
  have hotMem : ∀ e ∈ otList, ∃ k < n,
      Arm64.normalizePath e.1 = ["public", "one-time-pre-keys", toString (k + 1)] := by
    intro e he
    simp only [otList, pub, iters, List.map_map, List.mem_map, List.mem_range] at he
    rcases he with ⟨k, hk, rfl⟩
    have hto : (BitVec.ofNat 32 (k + 1)).toNat = k + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨k, hk, ?_⟩
    simp only [Function.comp_apply, iterFn, publicOneTimePreKeyFile, hto]
    exact normalizePath_opk_lt102 (by omega)
  have hkotMem : ∀ e ∈ kotList, ∃ k < n,
      Arm64.normalizePath e.1 = ["public", "one-time-kyber-pre-keys", toString (k + 2)] := by
    intro e he
    simp only [kotList, pub, iters, List.map_map, List.mem_map, List.mem_range] at he
    rcases he with ⟨k, hk, rfl⟩
    have hto : (BitVec.ofNat 32 (k + 2)).toNat = k + 2 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨k, hk, ?_⟩
    simp only [Function.comp_apply, iterFn, publicOneTimeKyberPreKeyFile, hto]
    exact normalizePath_kot_lt102 (by omega)
  -- Lookup 1: `public/identity-key`
  have hFsId : filesOf (encodePublicDir pub) "public/identity-key" = some idPub := by
    have hsplit : encodePublicDir pub =
        [] ++ (publicIdentityKeyFile, idPub) ::
          ([(publicRegistrationIdFile, le32 regId),
            (publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList),
            (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList)] ++
           otList ++ kotList) := by
      rw [hEnc]; rfl
    change filesOf (encodePublicDir pub) publicIdentityKeyFile = some idPub
    rw [hsplit]
    apply filesOf_split_eq
    · rw [normalizePath_public_id]; rfl
    · rw [normalizePath_public_id]; exact not_mem_stdio_of_public
    · intro e he
      rw [normalizePath_public_id]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl | rfl) | he) | he
      · rw [normalizePath_public_reg, nonEmptyPrefixes_two]; simp
      · rw [normalizePath_public_spk1, nonEmptyPrefixes_three]; simp
      · rw [normalizePath_public_klr1, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hkotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
  -- Lookup 2: `public/registration-id`
  have hFsReg : filesOf (encodePublicDir pub) "public/registration-id" = some (le32 regId) := by
    have hsplit : encodePublicDir pub =
        [(publicIdentityKeyFile, idPub)] ++ (publicRegistrationIdFile, le32 regId) ::
          ([(publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList),
            (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList)] ++
           otList ++ kotList) := by
      rw [hEnc]; rfl
    change filesOf (encodePublicDir pub) publicRegistrationIdFile = some (le32 regId)
    rw [hsplit]
    apply filesOf_split_eq
    · rw [normalizePath_public_reg]; rfl
    · rw [normalizePath_public_reg]; exact not_mem_stdio_of_public
    · intro e he
      rw [normalizePath_public_reg]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl) | he) | he
      · rw [normalizePath_public_spk1, nonEmptyPrefixes_three]; simp
      · rw [normalizePath_public_klr1, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hkotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
  -- Lookup 3: `public/signed-pre-keys/1`
  have hFsSpk : filesOf (encodePublicDir pub) "public/signed-pre-keys/1" =
      some (le32 1#32 ++ spkPub ++ spkSig.toList) := by
    have hsplit : encodePublicDir pub =
        [(publicIdentityKeyFile, idPub), (publicRegistrationIdFile, le32 regId)] ++
        (publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList) ::
          ([(publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList)] ++
           otList ++ kotList) := by
      rw [hEnc]; rfl
    rw [← publicSignedPreKeyFile_one, hsplit]
    apply filesOf_split_eq
    · rw [normalizePath_public_spk1]; rfl
    · rw [normalizePath_public_spk1]; exact not_mem_stdio_of_public
    · intro e he
      rw [normalizePath_public_spk1]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | he) | he
      · rw [normalizePath_public_klr1, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hkotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
  -- Lookup 4a: `public/last-resort-kyber-pre-keys/1`
  have hFsKlr : filesOf (encodePublicDir pub) "public/last-resort-kyber-pre-keys/1" =
      some (le32 1#32 ++ kyberKey klrPub ++ klrSig.toList) := by
    have hsplit : encodePublicDir pub =
        [(publicIdentityKeyFile, idPub),
         (publicRegistrationIdFile, le32 regId),
         (publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList)] ++
        (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList) ::
          (otList ++ kotList) := by
      rw [hEnc]; simp [List.append_assoc]
    rw [← publicLastResortKyberPreKeyFile_one, hsplit]
    apply filesOf_split_eq
    · rw [normalizePath_public_klr1]; rfl
    · rw [normalizePath_public_klr1]; exact not_mem_stdio_of_public
    · intro e he
      rw [normalizePath_public_klr1]
      rw [List.mem_append] at he
      rcases he with he | he
      · obtain ⟨k, _, hne⟩ := hotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
      · obtain ⟨k, _, hne⟩ := hkotMem e he
        rw [hne, nonEmptyPrefixes_three]; simp
  -- Lookup 4b: `public/one-time-kyber-pre-keys/{j+2}` for `j : Fin n`
  have hFsKot : ∀ j : Fin n,
      filesOf (encodePublicDir pub) s!"public/one-time-kyber-pre-keys/{j.val + 2}" =
        some (le32 (BitVec.ofNat 32 (j.val + 2)) ++
          kyberKey (iterFn j.val).2.2.2.2.pub ++ (iterFn j.val).2.2.2.2.sig.toList) := by
    intro j
    have hInterp : s!"public/one-time-kyber-pre-keys/{j.val + 2}" =
        "public/one-time-kyber-pre-keys/" ++ toString (j.val + 2) := by simp; rfl
    rw [hInterp]
    let kotMap (k : Nat) : String × List (BitVec 8) :=
      let r := iterFn k
      (publicOneTimeKyberPreKeyFile r.2.2.2.1, le32 r.2.2.2.1 ++ kyberKey r.2.2.2.2.pub ++ r.2.2.2.2.sig.toList)
    have hkotListEq : kotList = (List.range n).map kotMap := by
      simp only [kotList, pub, iters, List.map_map]; rfl
    have hkotSplit : kotList =
        (List.range j.val).map kotMap ++
        kotMap j.val :: ((List.range (n - 1 - j.val)).map (· + (j.val + 1))).map kotMap := by
      rw [hkotListEq, list_range_split j, List.map_append, List.map_cons]
    have hpathEq : (kotMap j.val).1 = "public/one-time-kyber-pre-keys/" ++ toString (j.val + 2) := by
      simp only [kotMap, iterFn, publicOneTimeKyberPreKeyFile, BitVec.toNat_ofNat]
      have hmod : (j.val + 2) % 2 ^ 32 = j.val + 2 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
    have hsplit : encodePublicDir pub =
        ([(publicIdentityKeyFile, idPub),
          (publicRegistrationIdFile, le32 regId),
          (publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList),
          (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList)] ++
         otList ++ (List.range j.val).map kotMap) ++
        ("public/one-time-kyber-pre-keys/" ++ toString (j.val + 2), (kotMap j.val).2) ::
          ((List.range (n - 1 - j.val)).map (· + (j.val + 1))).map kotMap := by
      rw [hEnc, hkotSplit, ← hpathEq]; simp [List.append_assoc]
    rw [hsplit]
    apply filesOf_split_eq
    · rw [normalizePath_kot_lt102 (by omega)]; rfl
    · rw [normalizePath_kot_lt102 (by omega)]; exact not_mem_stdio_of_public
    · intro e he
      rw [List.mem_map] at he
      rcases he with ⟨k, hk, rfl⟩
      rw [List.mem_map] at hk
      rcases hk with ⟨m, hm, rfl⟩
      rw [List.mem_range] at hm
      have hne_str : toString (j.val + 2) ≠ toString (m + (j.val + 1) + 2) := by
        intro heq
        have := toString_inj_lt102 (by omega) (by omega) heq
        omega
      have hkMod : (m + (j.val + 1) + 2) % 2 ^ 32 = m + (j.val + 1) + 2 :=
        Nat.mod_eq_of_lt (by omega)
      have hnormK : Arm64.normalizePath (kotMap (m + (j.val + 1))).1 =
          ["public", "one-time-kyber-pre-keys", toString (m + (j.val + 1) + 2)] := by
        simp only [kotMap, iterFn, publicOneTimeKyberPreKeyFile, BitVec.toNat_ofNat, hkMod]
        exact normalizePath_kot_lt102 (by omega)
      rw [normalizePath_kot_lt102 (by omega), hnormK, nonEmptyPrefixes_three]
      refine ⟨?_, by simp⟩
      intro h
      injection h with _ h
      injection h with _ h
      injection h with h
      exact hne_str h
  -- Lookup 5: `public/one-time-pre-keys/{j+1}` for `j : Fin n`
  have hFsOpk : ∀ j : Fin n,
      filesOf (encodePublicDir pub) s!"public/one-time-pre-keys/{j.val + 1}" =
        some (le32 (BitVec.ofNat 32 (j.val + 1)) ++
          djbKey (keyPairOf W.C (iterFn j.val).2.1).publicKey.bytes) := by
    intro j
    have hInterp : s!"public/one-time-pre-keys/{j.val + 1}" =
        "public/one-time-pre-keys/" ++ toString (j.val + 1) := by simp; rfl
    rw [hInterp]
    let otMap (k : Nat) : String × List (BitVec 8) :=
      let r := iterFn k
      (publicOneTimePreKeyFile r.1, le32 r.1 ++ r.2.2.1)
    have hotListEq : otList = (List.range n).map otMap := by
      simp only [otList, pub, iters, List.map_map]; rfl
    have hotSplit : otList =
        (List.range j.val).map otMap ++
        otMap j.val :: ((List.range (n - 1 - j.val)).map (· + (j.val + 1))).map otMap := by
      rw [hotListEq, list_range_split j, List.map_append, List.map_cons]
    have hpathEq : (otMap j.val).1 = "public/one-time-pre-keys/" ++ toString (j.val + 1) := by
      simp only [otMap, iterFn, publicOneTimePreKeyFile, BitVec.toNat_ofNat]
      have hmod : (j.val + 1) % 2 ^ 32 = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
    have hsplit : encodePublicDir pub =
        ([(publicIdentityKeyFile, idPub),
          (publicRegistrationIdFile, le32 regId),
          (publicSignedPreKeyFile 1#32, le32 1#32 ++ spkPub ++ spkSig.toList),
          (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klrPub ++ klrSig.toList)] ++
         (List.range j.val).map otMap) ++
        ("public/one-time-pre-keys/" ++ toString (j.val + 1), (otMap j.val).2) ::
          (((List.range (n - 1 - j.val)).map (· + (j.val + 1))).map otMap ++ kotList) := by
      rw [hEnc, hotSplit, ← hpathEq]; simp [List.append_assoc]
    rw [hsplit]
    apply filesOf_split_eq
    · rw [normalizePath_opk_lt102 (by omega)]; rfl
    · rw [normalizePath_opk_lt102 (by omega)]; exact not_mem_stdio_of_public
    · intro e he
      rw [normalizePath_opk_lt102 (by omega)]
      rw [List.mem_append] at he
      rcases he with he | he
      · rw [List.mem_map] at he
        rcases he with ⟨k, hk, rfl⟩
        rw [List.mem_map] at hk
        rcases hk with ⟨m, hm, rfl⟩
        rw [List.mem_range] at hm
        have hne_str : toString (j.val + 1) ≠ toString (m + (j.val + 1) + 1) := by
          intro heq
          have := toString_inj_lt102 (by omega) (by omega) heq
          omega
        have hkMod : (m + (j.val + 1) + 1) % 2 ^ 32 = m + (j.val + 1) + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hnormK : Arm64.normalizePath (otMap (m + (j.val + 1))).1 =
            ["public", "one-time-pre-keys", toString (m + (j.val + 1) + 1)] := by
          simp only [otMap, iterFn, publicOneTimePreKeyFile, BitVec.toNat_ofNat, hkMod]
          exact normalizePath_opk_lt102 (by omega)
        rw [hnormK, nonEmptyPrefixes_three]
        refine ⟨?_, by simp⟩
        intro h
        injection h with _ h
        injection h with _ h
        injection h with h
        exact hne_str h
      · obtain ⟨k, _, hnormK⟩ := hkotMem e he
        rw [hnormK, nonEmptyPrefixes_three]
        simp
  -- Construct the witness `b : PreKeyBundleFields`
  let chosenKpk : BitVec 32 × PqKyberKey := match useOtKyber with
    | none => (1#32, klrKey)
    | some j => (BitVec.ofNat 32 (j.val + 2), (iterFn j.val).2.2.2.2)
  let chosenOpk : Option (BitVec 32 × List.Vector (BitVec 8) 32) := match useOpk with
    | none => none
    | some j => some (BitVec.ofNat 32 (j.val + 1), (keyPairOf W.C (iterFn j.val).2.1).publicKey.bytes)
  refine ⟨{
      regId  := regId
      opk    := chosenOpk
      spkId  := 1#32
      spkPub := spkPubV
      spkSig := spkSig
      kpkId  := chosenKpk.1
      kpkPub := chosenKpk.2.pub
      kpkSig := chosenKpk.2.sig
      idPub  := idPubV }, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · -- `filesOf assembled = filesOf ((publicBundleOf b).files "bundle")`
    apply congrArg filesOf
    simp only [PublicBundle.files, publicBundleOf, hFsId, hFsReg, hFsSpk, Option.getD_some]
    have hKpkRead : (filesOf (encodePublicDir pub) (match useOtKyber with
        | none   => "public/last-resort-kyber-pre-keys/1"
        | some j => s!"public/one-time-kyber-pre-keys/{j.val + 2}")).getD [] =
        le32 chosenKpk.1 ++ kyberKey chosenKpk.2.pub ++ chosenKpk.2.sig.toList := by
      cases useOtKyber with
      | none => simp only [chosenKpk, hFsKlr, Option.getD_some]; rfl
      | some j => simp only [chosenKpk, hFsKot j, Option.getD_some]
    have hOpkRead : (match useOpk with
        | none   => ([] : List (String × List (BitVec 8)))
        | some j => [("bundle/one-time-pre-key",
            (filesOf (encodePublicDir pub) s!"public/one-time-pre-keys/{j.val + 1}").getD [])]) =
        match chosenOpk.map (fun (i, k) => (i, djbKey k)) with
        | some (id, key) => [("bundle/one-time-pre-key", le32 id ++ key)]
        | none => [] := by
      cases useOpk with
      | none => rfl
      | some j => simp only [chosenOpk, hFsOpk j, Option.getD_some, Option.map_some]
    rw [hKpkRead, hOpkRead]
    rfl
  · -- `st.signed = [(1#32, spk)]`
    exact ⟨⟨spkPriv, spkSig, 0#64⟩, rfl, rfl, rfl⟩
  · -- `useOtKyber` witness
    cases useOtKyber with
    | none => exact ⟨klrKey, rfl, rfl, rfl, rfl⟩
    | some j =>
      refine ⟨(iterFn j.val).2.2.2.2, ?_, rfl, rfl, rfl⟩
      simp only [st, iters, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some]
      rfl
  · -- `useOpk` witness
    cases useOpk with
    | none => rfl
    | some j =>
      refine ⟨(iterFn j.val).2.1, ?_, rfl⟩
      simp only [st, iters, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some]
      rfl

/-! ## 4. Self-Contained Record-Length Bounds (Zero Heavy Imports) -/

private theorem byteArray_loop_len (bs : ByteArray) (i : Nat) (acc : List UInt8) (hi : i ≤ bs.size) :
    (ByteArray.toList.loop bs i acc).length = acc.length + (bs.size - i) := by
  unfold ByteArray.toList.loop
  split
  · rw [byteArray_loop_len bs (i + 1) _ (by omega)]; simp; omega
  · simp; omega
termination_by bs.size - i
decreasing_by
  have : i < bs.size := ‹_›; omega

private theorem textBytes_partyAddress_le (P : Party) :
    (textBytes (partyAddress P).text).length ≤ fileCapBytes := by
  have h1 : ∀ s : String, (textBytes s).length = s.utf8ByteSize := by
    intro s
    unfold textBytes CryptoVerification.LibsignalTripleRatchetRepr.utf8 ByteArray.toList
    rw [List.length_map, byteArray_loop_len _ 0 [] (Nat.zero_le _), String.toUTF8_eq_toByteArray]
    have hsz : s.toByteArray.size = s.utf8ByteSize := String.size_toByteArray
    simp [hsz]
  rw [h1]
  have hn : (partyAddressName P).utf8ByteSize ≤ 64 := by cases P <;> decide
  have hd : ".".utf8ByteSize = 1 := by decide
  have ht1 : toString (1 : Nat) = String.singleton (Nat.digitChar 1) := Nat.repr_of_lt (by omega)
  have hc := Char.utf8Size_le_four (Nat.digitChar 1)
  simp only [Address.text, partyAddress, ht1, String.utf8ByteSize_append,
    String.utf8ByteSize_singleton, fileCapBytes]
  omega

private theorem encodeVarintAux_len_le : ∀ (k : Nat) (v : BitVec 64),
    (CryptoVerification.LibsignalProtoCodec.encodeVarintAux k v).length ≤ k
  | 0, _ => by simp [CryptoVerification.LibsignalProtoCodec.encodeVarintAux]
  | k + 1, v => by
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarintAux; split_ifs
    · simp
    · simp only [List.length_cons]
      exact Nat.add_le_add_right (encodeVarintAux_len_le k (v >>> 7)) 1

private theorem encodeVarint_len_le (v : BitVec 64) :
    (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
  encodeVarintAux_len_le 10 v

private theorem encodeKey_len_le (tag : Nat)
    (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
    (CryptoVerification.LibsignalProtoCodec.encodeKey tag wt).length ≤ 10 :=
  encodeVarintAux_len_le 10 _

private theorem encodeBytes3_len_le (tag : Nat) (v : List (BitVec 8)) :
    (CryptoVerification.RecordCodecs.encodeProto3BytesField tag v).length ≤ 20 + v.length := by
  unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
  split_ifs
  · simp
  · unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
    have h1 := encodeKey_len_le tag .lengthDelimited
    have h2 := encodeVarint_len_le (BitVec.ofNat 64 v.length)
    simp only [List.length_append]
    omega

private theorem encodeUint32_3_len_le (tag : Nat) (v : BitVec 32) :
    (CryptoVerification.RecordCodecs.encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field
  split_ifs
  · simp
  · change (CryptoVerification.LibsignalProtoCodec.encodeKey tag .varint ++
      CryptoVerification.LibsignalProtoCodec.encodeVarint (v.setWidth 64)).length ≤ 20
    have h1 := encodeKey_len_le tag .varint
    have h2 := encodeVarint_len_le (v.setWidth 64)
    simp only [List.length_append]
    omega

private theorem encodeFixed64_3_len_le (tag : Nat) (v : BitVec 64) :
    (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field tag v).length ≤ 18 := by
  unfold CryptoVerification.RecordCodecs.encodeProto3Fixed64Field
  split_ifs
  · simp
  · have h1 := encodeKey_len_le tag .sixtyFourBit
    unfold CryptoVerification.RecordCodecs.le64Bytes
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem idKeyPair_encode_le (C : Crypto) (idPriv : List.Vector (BitVec 8) 32) :
    (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf C idPriv).publicKey.bytes, idPriv.toList⟩).length ≤ fileCapBytes := by
  unfold CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
  simp only [List.length_append]
  have h1 := encodeBytes3_len_le 1 (djbKey (keyPairOf C idPriv).publicKey.bytes)
  have h2 := encodeBytes3_len_le 2 idPriv.toList
  have hd : (djbKey (keyPairOf C idPriv).publicKey.bytes).length = 33 := by simp [djbKey]
  have hp : idPriv.toList.length = 32 := idPriv.2
  unfold fileCapBytes
  omega

private theorem signedRecordBytes_le (C : Crypto) (id : BitVec 32) (k : PqSignedKey) :
    (signedRecordBytes C id k).length ≤ fileCapBytes := by
  unfold signedRecordBytes CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
  simp only [List.length_append]
  have h1 := encodeUint32_3_len_le 1 id
  have h2 := encodeBytes3_len_le 2 (djbKey (keyPairOf C k.priv).publicKey.bytes)
  have h3 := encodeBytes3_len_le 3 k.priv.toList
  have h4 := encodeBytes3_len_le 4 k.sig.toList
  have h5 := encodeFixed64_3_len_le 5 k.timestamp
  have hd : (djbKey (keyPairOf C k.priv).publicKey.bytes).length = 33 := by simp [djbKey]
  have hp : k.priv.toList.length = 32 := k.priv.2
  have hs : k.sig.toList.length = 64 := k.sig.2
  unfold fileCapBytes
  omega

private theorem kyberRecordBytes_le (id : BitVec 32) (k : PqKyberKey) :
    (kyberRecordBytes id k).length ≤ fileCapBytes := by
  unfold kyberRecordBytes CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
  simp only [List.length_append]
  have h1 := encodeUint32_3_len_le 1 id
  have h2 := encodeBytes3_len_le 2 (kyberKey k.pub)
  have h3 := encodeBytes3_len_le 3 (0x08#8 :: k.sec.toList)
  have h4 := encodeBytes3_len_le 4 k.sig.toList
  have h5 := encodeFixed64_3_len_le 5 k.timestamp
  have hpub : (kyberKey k.pub).length = 1569 := by simp [kyberKey]
  have hsec : (0x08#8 :: k.sec.toList).length = 3169 := by simp
  have hsig : k.sig.toList.length = 64 := k.sig.2
  unfold fileCapBytes
  omega

private theorem oneTimeRecordBytes_le (C : Crypto) (id : BitVec 32)
    (sk : List.Vector (BitVec 8) 32) :
    (oneTimeRecordBytes C id sk).length ≤ fileCapBytes := by
  unfold oneTimeRecordBytes CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
  simp only [List.length_append]
  have h1 := encodeUint32_3_len_le 1 id
  have h2 := encodeBytes3_len_le 2 (djbKey (keyPairOf C sk).publicKey.bytes)
  have h3 := encodeBytes3_len_le 3 sk.toList
  have hd : (djbKey (keyPairOf C sk).publicKey.bytes).length = 33 := by simp [djbKey]
  have hp : sk.toList.length = 32 := sk.2
  unfold fileCapBytes
  omega

/-! ## 5. Theorem 2: `pqKeygenModel_inSpecDomain` -/

/-- Every `PqParty` produced by `pqKeygenModel` for `n ≤ 100` lies in `PqxdhPartyInSpecDomain`. -/
theorem pqKeygenModel_inSpecDomain
    (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    PqxdhPartyInSpecDomain W (pqKeygenModel W xeddsaSign P n t).1 := by
  unfold PqxdhPartyInSpecDomain pqKeygenModel
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `st.session = none`
    intro x g h; exact absurd h (by simp)
  · -- File-size bounds on `encodeDir W st`
    intro f hf
    have hle : f.2.length ≤ fileCapBytes := by
      unfold encodeDir at hf
      simp only [List.mem_append] at hf
      rcases hf with ((((((hf_hdr | hf_peer) | hf_sess) | hf_sig) | hf_ot) | hf_kot) | hf_klr)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_hdr
        rcases hf_hdr with rfl | rfl | rfl
        · exact textBytes_partyAddress_le P
        · exact idKeyPair_encode_le W.C _
        · simp [le32, fileCapBytes]
      · simp at hf_peer
      · simp at hf_sess
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf_sig
        rcases hf_sig with rfl
        exact signedRecordBytes_le W.C _ _
      · rw [List.mem_map] at hf_ot
        rcases hf_ot with ⟨⟨i, optSk⟩, hmem, rfl⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨_, -, hmk⟩
        cases hmk
        exact oneTimeRecordBytes_le W.C _ _
      · rw [List.mem_map] at hf_kot
        rcases hf_kot with ⟨⟨i, optK⟩, hmem, rfl⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨_, -, hmk⟩
        cases hmk
        exact kyberRecordBytes_le _ _
      · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf_klr
        rcases hf_klr with rfl | rfl
        · exact kyberRecordBytes_le _ _
        · simp [baseKeysBytes, fileCapBytes]
    exact ⟨lt_of_le_of_lt hle (by unfold fileCapBytes; omega), fun _ => hle⟩
  · -- `(st.signed.map (·.1)).Nodup`
    simp
  · -- `(st.oneTime.map (·.1)).Nodup`
    simp only [List.map_map]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have hto := congrArg BitVec.toNat heq
    simp only [Function.comp_apply, BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  · -- `(st.kyberOneTime.map (·.1)).Nodup`
    simp only [List.map_map]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have hto := congrArg BitVec.toNat heq
    simp only [Function.comp_apply, BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  · -- `(st.kyberLastResort.map (·.1)).Nodup`
    simp

end LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
