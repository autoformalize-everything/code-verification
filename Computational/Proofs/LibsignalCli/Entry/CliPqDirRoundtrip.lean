/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDirNoMatch
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure
import all Init.Data.Repr
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession

/-!
# Directory roundtrip lemmas for `signal-session` on PQXDH directories

File-system roundtrip lemmas connecting `encodeDir`, `pqInputs`, and `pqxdhExpectedOutcome` to
file-level directory read-back (`readBackDir`) and `cliPqRawInputs`. Every accepted `PqStep`
preserves pre-key ID lists and candidate paths, so reading back `pqPartyCandidatePathsOf st` after
an accepted call recovers `encodeDir W st'` as an exact list equality.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open LibsignalBinary.UntrustedSpecs.SignalSession (count_dot_toString)

/-- Candidate relative file paths of a `PqParty` directory, in the order written by `encodeDir`. -/
@[expose] def pqPartyCandidatePaths (party : Party) (spkIds opkIds otkIds lrkIds : List (BitVec 32)) : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile, identityFile (partyAddressName party.other),
    sessionFile (partyAddress party.other)] ++
  spkIds.map signedPreKeyFile ++ opkIds.map oneTimePreKeyFile ++ otkIds.map oneTimeKyberPreKeyFile ++
  (lrkIds.map fun i => [lastResortKyberPreKeyFile i, baseKeysFile i]).flatten

@[expose] def pqPartyCandidatePathsOf (st : PqParty) : List String :=
  pqPartyCandidatePaths st.party (st.signed.map (·.1)) (st.oneTime.map (·.1)) (st.kyberOneTime.map (·.1))
    (st.kyberLastResort.map (·.1))

/-- Candidate relative file paths of a `PqParty` directory excluding `sessions/<peer>`. -/
@[expose] def pqPartyNoSessionPaths (party : Party) (spkIds opkIds otkIds lrkIds : List (BitVec 32)) : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile, identityFile (partyAddressName party.other)] ++
  spkIds.map signedPreKeyFile ++ opkIds.map oneTimePreKeyFile ++ otkIds.map oneTimeKyberPreKeyFile ++
  (lrkIds.map fun i => [lastResortKyberPreKeyFile i, baseKeysFile i]).flatten

@[expose] def pqPartyNoSessionPathsOf (st : PqParty) : List String :=
  pqPartyNoSessionPaths st.party (st.signed.map (·.1)) (st.oneTime.map (·.1)) (st.kyberOneTime.map (·.1))
    (st.kyberLastResort.map (·.1))

/-- Read back an ordered `(path, bytes)` directory list from an outcome file lookup `fs`, omitting
missing paths while keeping empty files. -/
@[expose] def readBackDir (paths : List String) (fs : String → Option (List (BitVec 8))) : List (String ×
    List (BitVec 8)) :=
  paths.filterMap fun p => (fs p).map fun bs => (p, bs)

/-- File-level `Inputs` constructor from an on-disk `dirFiles` list. -/
@[expose] def cliPqRawInputs (cmd : Cmd) (dirFiles extra : List (String ×
    List (BitVec 8))) (coins stdin : List (BitVec 8)) : Inputs :=
  { argv := cmd.argv, dirs := partyDirs ++ (match cmd with | .init _ dir => [dir] | _ => []),
    files := dirFiles ++ extra ++ [(coinsFile, coins)], stdin }

@[expose] def cliPqRecvInputsFromFiles (party : Party) (dirFiles : List (String ×
    List (BitVec 8))) (c : List (BitVec 8)) (rc : BitVec 256) : Inputs :=
  cliPqRawInputs (.recv (partyAddress party.other)) dirFiles [] (HMAC.keyToBytes32 rc) c

/-- Pre-key ID distinctness component of `PqxdhPartyInSpecDomain`. -/
@[expose] def PqDirIdsNodup (st : PqParty) : Prop :=
  (st.signed.map (·.1)).Nodup ∧ (st.oneTime.map (·.1)).Nodup ∧ (st.kyberOneTime.map (·.1)).Nodup ∧
    (st.kyberLastResort.map (·.1)).Nodup

theorem pqDirIdsNodup_of_wfPq {W : PEParams} {st : PqParty} (h : PqxdhPartyInSpecDomain W st) : PqDirIdsNodup st :=
    h.2.2

@[simp] theorem cliPqRecvInputsFromFiles_encodeDir_eq (W : PEParams) (st : PqParty) (c : List (BitVec 8))
    (rc : BitVec 256) :
    cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc = pqRecvInputs W st c rc := rfl

private theorem map_fst_upd {α β : Type} [DecidableEq α] (l : List (α × β)) (f : β → β) (j : α) :
    ((l.map fun (i, v) => if i = j then (i, f v) else (i, v)).map (·.1)) = l.map (·.1) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [List.map_cons, ih]
    split_ifs <;> rfl

/-- Every accepted `PqStep` preserves `party`, `me`, and all four pre-key ID lists, and sets both
`peerId` and `session`. -/
theorem pqStep_preserves_shape {X : UnreachedPqxdhPrimitives} {W : PEParams} {st st' : PqParty}
    (h : PqStep X W st st') :
    st'.party = st.party ∧ st'.me = st.me ∧ st'.signed.map (·.1) = st.signed.map (·.1) ∧
    st'.oneTime.map (·.1) = st.oneTime.map (·.1) ∧ st'.kyberOneTime.map (·.1) = st.kyberOneTime.map (·.1) ∧
    st'.kyberLastResort.map (·.1) = st.kyberLastResort.map (·.1) ∧
    pqPartyCandidatePathsOf st' = pqPartyCandidatePathsOf st ∧ pqPartyNoSessionPathsOf st' =
      pqPartyNoSessionPathsOf st ∧
    st'.peerId.isSome = true ∧ st'.session.isSome = true := by
  have hBun : ∀ {s1 s2 : PqParty}, s2.party = s1.party → s2.me = s1.me → s2.signed.map (·.1) = s1.signed.map (·.1) →
      s2.oneTime.map (·.1) = s1.oneTime.map (·.1) → s2.kyberOneTime.map (·.1) = s1.kyberOneTime.map (·.1) →
      s2.kyberLastResort.map (·.1) = s1.kyberLastResort.map (·.1) → s2.peerId.isSome = true → s2.session.isSome = true →
      s2.party = s1.party ∧ s2.me = s1.me ∧ s2.signed.map (·.1) = s1.signed.map (·.1) ∧
      s2.oneTime.map (·.1) = s1.oneTime.map (·.1) ∧ s2.kyberOneTime.map (·.1) = s1.kyberOneTime.map (·.1) ∧
      s2.kyberLastResort.map (·.1) = s1.kyberLastResort.map (·.1) ∧
      pqPartyCandidatePathsOf s2 = pqPartyCandidatePathsOf s1 ∧ pqPartyNoSessionPathsOf s2 =
        pqPartyNoSessionPathsOf s1 ∧
      s2.peerId.isSome = true ∧ s2.session.isSome = true := fun hp hme hs ho hko hkl hpeer hsess =>
    ⟨hp, hme, hs, ho, hko,
      hkl, by unfold pqPartyCandidatePathsOf; rw [hp, hs, ho, hko, hkl], by unfold pqPartyNoSessionPathsOf; rw [hp, hs, ho, hko, hkl], hpeer, hsess⟩
  have hEq : ∀ {α β : Type} {a a' : α} {b b' : β}, some (some (a, b)) = some (some (a', b')) → a = a' := fun h => by
    cases h
    rfl
  cases h with
  | init b t st' out _ hinit =>
    unfold pqInitModel at hinit
    cases ht : st.trusts ⟨⟨b.idPub⟩⟩ <;> rw [ht] at hinit
    · cases hinit
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinit
    cases hi : initiateState X W st.party st.me b t <;> rw [hi] at hinit
    · cases hinit
    rcases hEq hinit with rfl
    exact hBun rfl rfl rfl rfl rfl rfl rfl rfl
  | send m r st' out _ hsend =>
    unfold pqSendModel at hsend
    rcases hsess : st.session with _ | ⟨x, g⟩ <;> rw [hsess] at hsend
    · cases hsend
    dsimp only at hsend
    rcases henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).sendAddrs g.party) m r.toList g.session with ⟨err | msg, s⟩ <;> rw [henc] at hsend
    · cases err <;> cases hsend
    dsimp only at hsend
    cases hk : g.session.remoteIdentity <;> rw [hk] at hsend
    · cases hsend
    dsimp only at hsend
    cases ht : st.trusts _ <;> rw [ht] at hsend
    · cases hsend
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsend
    rcases hEq hsend with rfl
    exact hBun rfl rfl rfl rfl rfl rfl rfl rfl
  | recvWhisper c rc st' out _ hrecv =>
    unfold pqRecvWhisperModel at hrecv
    cases hsess : st.session <;> rw [hsess] at hrecv
    · cases hrecv
    dsimp only at hrecv
    cases htry : SignalMessage.tryFrom protoSignalCodec c <;> rw [htry] at hrecv
    · cases hrecv
    dsimp only at hrecv
    unfold pqxdhSessionDecryptModel at hrecv
    rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs _) _ .whisper rc _ with ⟨err | pt, s⟩ <;> rw [hdec] at hrecv
    · cases err <;> cases hrecv
    dsimp only at hrecv
    cases hk : s.remoteIdentity <;> rw [hk] at hrecv
    · cases hrecv
    dsimp only at hrecv
    cases ht : st.trusts _ <;> rw [ht] at hrecv
    · cases hrecv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrecv
    rcases hEq hrecv with rfl
    exact hBun rfl rfl rfl rfl rfl rfl rfl rfl
  | recvPrekey m rc st' out _ _ hrecv =>
    unfold pqRecvPrekeyModel at hrecv
    cases htry : SignalMessage.tryFrom protoSignalCodec m.inner <;> rw [htry] at hrecv
    · cases hrecv
    dsimp only at hrecv
    cases ht : st.trusts ⟨⟨m.idPub⟩⟩ <;> rw [ht] at hrecv
    · cases hrecv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrecv
    cases hsess : st.session with
    | some xg =>
      rcases xg with ⟨x, g⟩
      rw [hsess] at hrecv
      dsimp only at hrecv
      split_ifs at hrecv <;> try cases hrecv
      rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs g.party) _ .preKey rc g.session with ⟨err | pt, s⟩
      · rw [hdec] at hrecv
        cases err <;> simp at hrecv
      · rw [hdec] at hrecv
        rcases hEq hrecv with rfl
        exact hBun rfl rfl rfl rfl rfl rfl rfl rfl
    | none =>
      rw [hsess] at hrecv
      dsimp only at hrecv
      cases hk : preKeysNamedBy st m <;> rw [hk] at hrecv
      · cases hrecv
      dsimp only at hrecv
      cases hrs : recvPrekeyState X W st.party st.me _ m rc <;> rw [hrs] at hrecv
      · cases hrecv
      rename_i opt
      cases opt with | none => cases hrecv | some xgpt =>
      dsimp only at hrecv
      cases hm : markKyberUsed st m <;> rw [hm] at hrecv
      · cases hrecv
      rename_i st1
      rcases hEq hrecv with rfl
      have hM : st1.party = st.party ∧ st1.me = st.me ∧ st1.signed.map (·.1) = st.signed.map (·.1) ∧
        st1.oneTime.map (·.1) = st.oneTime.map (·.1) ∧ st1.kyberOneTime.map (·.1) = st.kyberOneTime.map (·.1) ∧
        st1.kyberLastResort.map (·.1) = st.kyberLastResort.map (·.1) := by
        unfold markKyberUsed at hm
        split at hm
        · injection hm with hm'
          subst hm'
          exact ⟨rfl, rfl, rfl, rfl, map_fst_upd _ (fun _ => none) _, rfl⟩
        · split at hm
          · cases hm
          rename_i _ seen _
          by_cases hmem : (m.spkId, m.baseKey) ∈ seen
          · simp only [hmem, or_true, ↓reduceIte] at hm
            cases hm
          simp only [hmem, or_false] at hm
          split_ifs at hm
          injection hm with hm'
          subst hm'
          exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [List.map_map, Function.comp_def, apply_ite Prod.fst]⟩
      have hR : (removeOpk st1 m).party = st1.party ∧ (removeOpk st1 m).me = st1.me ∧
        (removeOpk st1 m).signed.map (·.1) = st1.signed.map (·.1) ∧ (removeOpk st1 m).oneTime.map (·.1) =
        st1.oneTime.map (·.1) ∧ (removeOpk st1 m).kyberOneTime.map (·.1) = st1.kyberOneTime.map (·.1) ∧
        (removeOpk st1 m).kyberLastResort.map (·.1) = st1.kyberLastResort.map (·.1) := by
        unfold removeOpk
        cases m.opkId with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some _ => exact ⟨rfl, rfl, rfl, map_fst_upd _ (fun _ => none) _, rfl, rfl⟩
      exact hBun (hR.1.trans hM.1) (hR.2.1.trans hM.2.1) (hR.2.2.1.trans hM.2.2.1) (hR.2.2.2.1.trans hM.2.2.2.1)
        (hR.2.2.2.2.1.trans hM.2.2.2.2.1) (hR.2.2.2.2.2.trans hM.2.2.2.2.2) rfl rfl

theorem pqStep_preserves_idsNodup {X : UnreachedPqxdhPrimitives} {W : PEParams} {st st' : PqParty}
    (hnd : PqDirIdsNodup st) (h : PqStep X W st st') : PqDirIdsNodup st' := by
  rcases pqStep_preserves_shape h with ⟨_, _, hs, ho, hko, hkl, _, _, _, _⟩
  unfold PqDirIdsNodup at hnd ⊢
  rw [hs, ho, hko, hkl]
  exact hnd

private def digitVal : Char →
    Nat | '0' => 0 | '1' => 1 | '2' => 2 | '3' => 3 | '4' => 4 | '5' => 5 | '6' => 6 | '7' => 7 | '8' => 8 | '9' => 9 | _ => 0
private def evalDigits (acc : Nat) : List Char → Nat | [] => acc | c :: cs => evalDigits (acc * 10 + digitVal c) cs

private theorem evalDigits_toDigitsCore : ∀ (fuel n : Nat) (ds : List Char), n < fuel →
    evalDigits 0 (Nat.toDigitsCore 10 fuel n ds) = evalDigits n ds
  | 0, _, _, h => by omega
  | fuel + 1, n, ds, hlt => by
    have hd : digitVal (Nat.digitChar (n % 10)) = n % 10 := by
      match hm : n % 10 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | _ + 10 => omega
    unfold Nat.toDigitsCore
    dsimp only
    split
    · dsimp only [evalDigits]
      rw [hd]
      exact congrArg (fun k => evalDigits k ds) (by omega)
    · rw [evalDigits_toDigitsCore fuel (n / 10) _ (by omega)]
      dsimp only [evalDigits]
      rw [hd]
      exact congrArg (fun k => evalDigits k ds) (by omega)

private theorem toString_bv32_inj {i j : BitVec 32} (h : toString i.toNat = toString j.toNat) : i = j := by
  have hev : ∀ n : Nat, evalDigits 0 (toString n).toList = n := fun n => by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    exact evalDigits_toDigitsCore (n + 1) n [] (by omega)
  exact BitVec.eq_of_toNat_eq (by have := hev i.toNat; rw [h, hev] at this; exact this.symm)

private theorem toString_ne_baseKeys (m n : Nat) : toString m ≠ toString n ++ ".base-keys" := fun h => by
  have hdot := count_dot_toString m
  rw [h, String.toList_append, List.count_append, count_dot_toString] at hdot
  have : (".base-keys".toList).count '.' = 1 := by decide
  omega

private theorem splitSlash_go_no_slash : ∀ (cs cur : List Char), '/' ∉ cs → AsmCore.splitSlash.go cur cs =
    [String.ofList (cur.reverse ++ cs)]
  | [], _, _ => by simp [AsmCore.splitSlash.go]
  | c :: cs, cur, h => by
    have hc : c ≠ '/' := fun he => h (he ▸ List.Mem.head _)
    have hstep : AsmCore.splitSlash.go cur (c :: cs) = AsmCore.splitSlash.go (c :: cur) cs := by
      rw [AsmCore.splitSlash.go.eq_def]
      split <;> simp_all
    rw [hstep, splitSlash_go_no_slash cs (c :: cur) (fun hm => h (List.Mem.tail _ hm))]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_two : ∀ (cs1 cs2 cur : List Char), '/' ∉ cs1 → '/' ∉ cs2 →
    AsmCore.splitSlash.go cur (cs1 ++ ('/' :: cs2)) = [String.ofList (cur.reverse ++ cs1), String.ofList cs2]
  | [], cs2, cur, _, h2 => by simp [AsmCore.splitSlash.go, splitSlash_go_no_slash cs2 [] h2]
  | c :: cs1, cs2, cur, h1, h2 => by
    have hc : c ≠ '/' := fun he => h1 (he ▸ List.Mem.head _)
    have hstep : AsmCore.splitSlash.go cur (c :: (cs1 ++ '/' :: cs2)) =
      AsmCore.splitSlash.go (c :: cur) (cs1 ++ '/' :: cs2) := by
      rw [AsmCore.splitSlash.go.eq_def]
      split <;> simp_all
    simpa [List.cons_append, List.reverse_cons,
      List.append_assoc] using hstep.trans (splitSlash_go_two cs1 cs2 (c :: cur) (fun hm => h1 (List.Mem.tail _ hm)) h2)

private theorem toString_nat_toList_nonempty (n : Nat) : (toString n).toList ≠ [] := by
  have hcore : ∀ (fuel k : Nat) (ds : List Char), ds ≠ [] → Nat.toDigitsCore 10 fuel k ds ≠ [] := by
    intro fuel
    induction fuel with
    | zero => exact fun _ _ h => h
    | succ f ih =>
      intro k ds _
      unfold Nat.toDigitsCore
      dsimp only
      split
      · simp
      · exact ih (k / 10) _ (by simp)
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  unfold Nat.toDigits Nat.toDigitsCore
  dsimp only
  split
  · simp
  · exact hcore n (n / 10) _ (by simp)

private theorem toString_nat_mem_digit {n : Nat} {c : Char} (hc : c ∈ (toString n).toList) : Char.isDigit c = true := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

private theorem normalizePath_twoSeg_digit (d suf : String) (hd_noslash : '/' ∉ d.toList) (hd_norm : (!d.isEmpty && d !=
    ".") = true) (hs_noslash : '/' ∉ suf.toList)
    (hs_head : ∃ c cs, suf.toList = c :: cs ∧ Char.isDigit c = true) : Arm64.normalizePath ((d ++ "/") ++ suf) = [d,
      suf] := by
  obtain ⟨c, cs, hsuf, hdig⟩ := hs_head
  have hplist : ((d ++ "/") ++ suf).toList = d.toList ++ ('/' :: suf.toList) := by
    rw [String.toList_append, String.toList_append, show "/".toList = ['/'] by decide, List.append_assoc]
    rfl
  have hsplit : Arm64.splitSlash ((d ++ "/") ++ suf) = [d, suf] := by
    unfold Arm64.splitSlash
    rw [hplist, splitSlash_go_two d.toList suf.toList [] hd_noslash hs_noslash]
    simp [String.ofList_toList]
  have hsuf_ne : suf.isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro he
    have h1 : suf = "" := (by simpa [String.isEmpty_iff] using he)
    subst h1
    cases hsuf
  have hsuf_nd : (suf != ".") = true := by
    rw [bne_iff_ne]
    intro he
    subst he
    rw [show ".".toList = ['.'] by decide] at hsuf
    injection hsuf with h1 _
    subst h1
    cases hdig
  unfold Arm64.normalizePath
  rw [hsplit]
  simp [hd_norm, hsuf_ne, hsuf_nd]

private theorem normalizePath_prekey_nat (d : String) (n : Nat) (hd1 : '/' ∉ d.toList) (hd2 : (!d.isEmpty && d !=
    ".") = true) :
    Arm64.normalizePath ((d ++ "/") ++ toString n) = [d, toString n] :=
  normalizePath_twoSeg_digit d (toString n) hd1 hd2 (fun hm => by have := toString_nat_mem_digit hm; cases this)
    (match hl : (toString n).toList with | [] => absurd hl (toString_nat_toList_nonempty n) | c :: cs => ⟨c, cs, rfl, toString_nat_mem_digit (hl ▸ List.Mem.head _)⟩)

private theorem norm_signedPreKeyFile (i : BitVec 32) : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys",
    toString i.toNat] := by
  rw [show signedPreKeyFile i = ("signed-pre-keys" ++ "/") ++ toString i.toNat from rfl]
  exact normalizePath_prekey_nat "signed-pre-keys" i.toNat (by decide) (by decide)
private theorem norm_oneTimePreKeyFile (i : BitVec 32) : Arm64.normalizePath (oneTimePreKeyFile i) =
    ["one-time-pre-keys", toString i.toNat] := by
  rw [show oneTimePreKeyFile i = ("one-time-pre-keys" ++ "/") ++ toString i.toNat from rfl]
  exact normalizePath_prekey_nat "one-time-pre-keys" i.toNat (by decide) (by decide)
private theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
    ["one-time-kyber-pre-keys", toString i.toNat] := by
  rw [show oneTimeKyberPreKeyFile i = ("one-time-kyber-pre-keys" ++ "/") ++ toString i.toNat from rfl]
  exact normalizePath_prekey_nat "one-time-kyber-pre-keys" i.toNat (by decide) (by decide)
private theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
    ["last-resort-kyber-pre-keys", toString i.toNat] := by
  rw [show lastResortKyberPreKeyFile i = ("last-resort-kyber-pre-keys" ++ "/") ++ toString i.toNat from rfl]
  exact normalizePath_prekey_nat "last-resort-kyber-pre-keys" i.toNat (by decide) (by decide)
private theorem norm_baseKeysFile (i : BitVec 32) : Arm64.normalizePath (baseKeysFile i) =
    ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  have heq : baseKeysFile i = ("last-resort-kyber-pre-keys" ++ "/") ++ (toString i.toNat ++ ".base-keys") := by
    unfold baseKeysFile
    simp [String.append_assoc]
  rw [heq]
  refine normalizePath_twoSeg_digit _ _ (by decide) (by decide) (fun hm => ?_) ?_
  · rw [String.toList_append] at hm
    rcases List.mem_append.mp hm with h1 | h2
    · have := toString_nat_mem_digit h1
      cases this
    · revert h2
      decide
  · rw [String.toList_append]
    cases hl : (toString i.toNat).toList with
    | nil => exact absurd hl (toString_nat_toList_nonempty _)
    | cons c cs => exact ⟨c, cs ++ ".base-keys".toList, rfl, toString_nat_mem_digit (hl ▸ List.Mem.head _)⟩

private def rootFileNames : List String := ["address", "identity-key-pair", "registration-id", "coins"]
private def subFileDirs : List String := ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
    "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]
private def IsValidFsKey (k : Arm64.FsPath) : Prop := (∃ r, k = [r] ∧ r ∈ rootFileNames) ∨ (∃ d a, k = [d,
    a] ∧ d ∈ subFileDirs)
private def keyGroupTag : Arm64.FsPath → Nat
  | "signed-pre-keys" :: _ => 1 | "one-time-pre-keys" :: _ => 2 | "one-time-kyber-pre-keys" :: _ => 3
  | "last-resort-kyber-pre-keys" :: _ => 4 | "bundle" :: _ => 5 | "coins" :: _ => 6 | _ => 0
private def preKeySuffix (W : PEParams) (st : PqParty) : List (String × List (BitVec 8)) :=
    (encodeDir W { st with peerId := none, session := none }).drop 3

private theorem filesOf_hit (pre suf : List (String × List (BitVec 8))) (p : String) (bs : List (BitVec 8))
    (hp : IsValidFsKey (Arm64.normalizePath p)) (hsuf : ∀ f ∈ suf,
      IsValidFsKey (Arm64.normalizePath f.1)) (hnin : ∀ f ∈ suf, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (pre ++ (p, bs) :: suf) p = some bs := by
  have hFoldDir : ∀ (prefs : List Arm64.FsPath) (fs : Arm64.FsState) (k : Arm64.FsPath), k ∉ prefs →
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = fs.entries k := by
    intro prefs
    induction prefs with | nil => exact fun _ _ _ => rfl | cons pr ps ih =>
      intro fs k hnin
      rw [List.foldl_cons, ih _ _ (fun hm => hnin (List.Mem.tail _ hm))]
      have hne : k ≠ pr := fun he => hnin (he ▸ List.Mem.head _)
      simp only [Arm64.FsState.setEntry, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hMiss : ∀ (s : List (String × List (BitVec 8))) (fs : Arm64.FsState) (k : Arm64.FsPath), IsValidFsKey k →
    (∀ f ∈ s, IsValidFsKey (Arm64.normalizePath f.1)) → (∀ f ∈ s,
    k ≠ Arm64.normalizePath f.1) → (filesFold s fs).entries k = fs.entries k := by
    intro s
    induction s with | nil => exact fun _ _ _ _ _ => rfl | cons f rest ih =>
      intro fs k hk hs hn
      rcases f with ⟨q, qbs⟩
      unfold filesFold at ih ⊢
      rw [List.foldl_cons, ih _ k hk (fun x hx => hs x (List.Mem.tail _ hx)) (fun x hx => hn x (List.Mem.tail _ hx))]
      simp only [Arm64.FsState.setFile, Arm64.FsState.setEntry, beq_false_of_ne (hn (q, qbs) (List.Mem.head _)),
        Bool.false_eq_true, ↓reduceIte]
      refine hFoldDir _ fs k ?_
      rcases hs (q, qbs) (List.Mem.head _) with ⟨_, hq, _⟩ | ⟨d₂, _, hq, hd₂⟩
      · rw [hq]
        intro hm
        cases hm
      · rw [hq]
        show k ∉ [[d₂]]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hk with ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩
        · intro heq
          injection heq with h1
          subst h1
          exact (show ∀ r ∈ rootFileNames, r ∉ subFileDirs by decide) r₁ hr₁ hd₂
        · intro heq
          cases heq
  have hNotStd : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath := by
    rcases hp with ⟨r, h, hr⟩ | ⟨d, a, h, _⟩
    · rw [h]
      exact (show ∀ r ∈ rootFileNames, [r] ∉ stdioPaths.map Arm64.normalizePath by decide) r hr
    · rw [h, show stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] by decide]
      simp
  have hNE : (Arm64.normalizePath p).isEmpty = false := by
    rcases hp with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [h]
  unfold filesOf fsView
  simp only [hNotStd, ↓reduceIte]
  change fileOfEntry ((Arm64.Process.initFsState { files := _ }).files p) = _
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, hNE, Bool.false_eq_true, ↓reduceIte]
  change fileOfEntry ((filesFold (pre ++ (p, bs) :: suf) {}).entries (Arm64.normalizePath p)) = some bs
  unfold filesFold
  rw [List.foldl_append, List.foldl_cons]
  change fileOfEntry ((filesFold suf _).entries (Arm64.normalizePath p)) = some bs
  rw [hMiss suf _ (Arm64.normalizePath p) hp hsuf hnin]
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]
  rfl

/-- When `st'` holds session `(x, g)`, `filesOf (prefixFiles ++ encodeDir W st')` at the peer
session file evaluates to `some (encodeRecordUnderExtras (fun _ => x) g)`. -/
theorem filesOf_append_encodeDir_sessionFile_eq (W : PEParams) (prefixFiles : List (String ×
    List (BitVec 8))) (st' : PqParty) (x : RecordExtras) (g : GhostState (List (BitVec 8))) (hsess : st'.session =
    some (x, g)) :
    filesOf (prefixFiles ++ encodeDir W st') (sessionFile (partyAddress st'.party.other)) =
      some (encodeRecordUnderExtras (fun _ => x) g) := by
  let hdr := [(addressFile, textBytes (partyAddress st'.party).text), (identityKeyPairFile,
    RecordCodecs.IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st'.me.idPriv).publicKey.bytes,
    st'.me.idPriv.toList⟩), (registrationIdFile,
    le32 st'.me.regId)] ++
    (match st'.peerId with | some k => [(identityFile (partyAddressName st'.party.other), k.serialize)] | none => [])
  rw [show prefixFiles ++ encodeDir W st' = (prefixFiles ++ hdr) ++ (sessionFile (partyAddress st'.party.other), encodeRecordUnderExtras (fun _ => x) g) :: preKeySuffix W st' by cases hp : st'.peerId <;> simp only [encodeDir, preKeySuffix, hdr, hp, hsess, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]]
  have hNormS : Arm64.normalizePath (sessionFile (partyAddress st'.party.other)) = ["sessions",
    (partyAddress st'.party.other).text] := by
    cases st'.party.other <;> decide
  have hPre : ∀ f ∈ preKeySuffix W st', IsValidFsKey (Arm64.normalizePath f.1) ∧ 1 ≤
    keyGroupTag (Arm64.normalizePath f.1) := fun f hf => by
    unfold preKeySuffix encodeDir at hf
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.mem_append, List.mem_map, List.mem_flatten] at hf
    rcases hf with ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    · rw [norm_signedPreKeyFile]
      exact ⟨Or.inr ⟨"signed-pre-keys", _, rfl, by decide⟩, by simp [keyGroupTag]⟩
    · rw [norm_oneTimePreKeyFile]
      exact ⟨Or.inr ⟨"one-time-pre-keys", _, rfl, by decide⟩, by simp [keyGroupTag]⟩
    · rw [norm_oneTimeKyberPreKeyFile]
      exact ⟨Or.inr ⟨"one-time-kyber-pre-keys", _, rfl, by decide⟩, by simp [keyGroupTag]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [norm_lastResortKyberPreKeyFile]
        exact ⟨Or.inr ⟨"last-resort-kyber-pre-keys", _, rfl, by decide⟩, by simp [keyGroupTag]⟩
      · rw [norm_baseKeysFile]
        exact ⟨Or.inr ⟨"last-resort-kyber-pre-keys", _, rfl, by decide⟩, by simp [keyGroupTag]⟩
  exact filesOf_hit (prefixFiles ++
    hdr) (preKeySuffix W st') _ _ (by rw [hNormS]; exact Or.inr ⟨"sessions", _, rfl, by decide⟩) (fun f hf =>
    (hPre f hf).1) (fun f hf heq => by have := (hPre f hf).2; rw [← heq, hNormS] at this; cases this)

theorem encodeRecordX_isEmpty_eq_false (E : Party →
    RecordExtras) (g : GhostState (List (BitVec 8))) : (encodeRecordUnderExtras E g).isEmpty = false := rfl

/-- Splice `rec` in place of `st.session` inside `encodeDir W st`. -/
@[expose] def cliPqDirRawSpec (W : PEParams) (st : PqParty) (rec : List (BitVec 8)) : List (String × List (BitVec 8)) :=
  encodeDir W { st with session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } ++
    (if rec.isEmpty then [] else [(sessionFile (partyAddress st.party.other),
      rec)]) ++ (encodeDir W { st with session := none, peerId := none }).drop 3

/-- Extract `(sessionBytes, stdout)` on exit code `0`. -/
@[expose] def cliPqAfterSpec (P : Party) : Option Outcome → Option (List (BitVec 8) × List (BitVec 8))
  | some (.exited 0 out fs) => some ((fs (sessionFile (partyAddress P.other))).getD [], out) | _ => none

theorem cliPqDirRawSpec_nil_eq_encodeDir (W : PEParams) (st : PqParty) : cliPqDirRawSpec W st [] =
    encodeDir W { st with session := none } := by
  unfold cliPqDirRawSpec encodeDir
  simp [List.append_assoc]

theorem cliPqDirRawSpec_encodeRecordX_eq_encodeDir (W : PEParams) (st : PqParty) (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) :
    cliPqDirRawSpec W st (encodeRecordUnderExtras (fun _ => x) g) = encodeDir W { st with session := some (x, g) } := by
  unfold cliPqDirRawSpec
  rw [encodeRecordX_isEmpty_eq_false]
  unfold encodeDir
  simp [List.append_assoc]

/-- Characterize `cliPqAfterSpec` on `pqxdhExpectedOutcome` across panic, rejection, and acceptance. -/
theorem cliPqAfterSpec_pqObserve_eq (W : PEParams) (P : Party) (i : Inputs) (r : Option (Option (PqParty ×
    List (BitVec 8))))
    (h_ok : ∀ st' out, r = some (some (st', out)) → st'.party = P ∧ ∃ x' g', st'.session = some (x', g')) :
    cliPqAfterSpec P (some (pqxdhExpectedOutcome W i r)) = (r.join).map (fun (st',
      out) => (match st'.session with | some (x', g') => encodeRecordUnderExtras (fun _ => x') g' | none => [], out)) := by
  unfold pqxdhExpectedOutcome
  cases r with | none => rfl | some opt => cases opt with | none => rfl | some x =>
    rcases x with ⟨st', out⟩
    obtain ⟨hP, x', g', hsess⟩ := h_ok st' out rfl
    subst hP
    simp only [Option.map_some, Option.join_some, observe, cliPqAfterSpec, hsess,
      filesOf_append_encodeDir_sessionFile_eq W i.files st' x' g' hsess, Option.getD_some]

/-- When `st'.peerId` and `st'.session` are present, `readBackDir` on
`filesOf (prefixFiles ++ encodeDir W st')` recovers `encodeDir W st'` for any `prefixFiles`. -/
theorem readBackDir_append_encodeDir_full_eq (W : PEParams) (prefixFiles : List (String ×
    List (BitVec 8))) (st' : PqParty)
    (hnd : PqDirIdsNodup st') (hpeer : st'.peerId.isSome = true) (hsess : st'.session.isSome = true) :
    readBackDir (pqPartyCandidatePathsOf st') (filesOf (prefixFiles ++ encodeDir W st')) = encodeDir W st' := by
  let spec : List (String × Option (List (BitVec 8))) :=
    [(addressFile, some (textBytes (partyAddress st'.party).text)), (identityKeyPairFile,
      some (RecordCodecs.IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st'.me.idPriv).publicKey.bytes,
      st'.me.idPriv.toList⟩)),
     (registrationIdFile, some (le32 st'.me.regId)), (identityFile (partyAddressName st'.party.other),
       st'.peerId.map IdentityKey.serialize),
     (sessionFile (partyAddress st'.party.other), st'.session.map fun (x,
       g) => encodeRecordUnderExtras (fun _ => x) g)] ++
    (preKeySuffix W st').map fun (p, bs) => (p, some bs)
  have hMapLrk : ∀ l : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)),
      ((l.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i,
        baseKeysBytes seen)]).flatten).map Prod.fst =
      ((l.map (·.1)).map fun i => [lastResortKyberPreKeyFile i, baseKeysFile i]).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨_, _, _⟩
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append, ih]
  have hFst : spec.map Prod.fst = pqPartyCandidatePathsOf st' := by
    dsimp only [spec, pqPartyCandidatePathsOf, pqPartyCandidatePaths]
    rw [List.map_append, List.map_map]
    change _ ++ (preKeySuffix W st').map Prod.fst = _
    unfold preKeySuffix encodeDir
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.map_append, List.map_map, hMapLrk]
    rfl
  have hPres : spec.filterMap (fun (p, obs) => obs.map fun bs => (p, bs)) = encodeDir W st' := by
    have hMapS : ∀ l : List (String × List (BitVec 8)), (l.map fun (p, bs) => (p, some bs)).filterMap (fun (p,
      obs) => obs.map fun bs => (p, bs)) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨_, _⟩
        simp only [List.map_cons, List.filterMap_cons, Option.map_some, ih]
    dsimp only [spec]
    rw [List.filterMap_append, hMapS]
    rcases hp : st'.peerId with _ | k <;> rcases hs : st'.session with _ | ⟨x, g⟩ <;>
      simp only [preKeySuffix, encodeDir, hp, hs, Option.map_none, Option.map_some, List.filterMap_cons,
        List.filterMap_nil, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  have hValid : ∀ e ∈ spec, IsValidFsKey (Arm64.normalizePath e.1) := fun e he => by
    have hp : e.1 ∈ pqPartyCandidatePathsOf st' := hFst ▸ List.mem_map.mpr ⟨e, he, rfl⟩
    unfold pqPartyCandidatePathsOf pqPartyCandidatePaths at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatten,
      or_assoc] at hp
    rcases hp with h | h | h | h | h | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨l, ⟨i, _, rfl⟩, hl⟩
    · rw [h, show Arm64.normalizePath addressFile = ["address"] by decide]
      exact Or.inl ⟨"address", rfl, by decide⟩
    · rw [h, show Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] by decide]
      exact Or.inl ⟨"identity-key-pair", rfl, by decide⟩
    · rw [h, show Arm64.normalizePath registrationIdFile = ["registration-id"] by decide]
      exact Or.inl ⟨"registration-id", rfl, by decide⟩
    · rw [h, show Arm64.normalizePath (identityFile (partyAddressName st'.party.other)) = ["identities", partyAddressName st'.party.other] by cases st'.party.other <;> decide]
      exact Or.inr ⟨"identities", _, rfl, by decide⟩
    · rw [h, show Arm64.normalizePath (sessionFile (partyAddress st'.party.other)) = ["sessions", (partyAddress st'.party.other).text] by cases st'.party.other <;> decide]
      exact Or.inr ⟨"sessions", _, rfl, by decide⟩
    · rw [← h, norm_signedPreKeyFile]
      exact Or.inr ⟨"signed-pre-keys", _, rfl, by decide⟩
    · rw [← h, norm_oneTimePreKeyFile]
      exact Or.inr ⟨"one-time-pre-keys", _, rfl, by decide⟩
    · rw [← h, norm_oneTimeKyberPreKeyFile]
      exact Or.inr ⟨"one-time-kyber-pre-keys", _, rfl, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h | h
      · rw [h, norm_lastResortKyberPreKeyFile]
        exact Or.inr ⟨"last-resort-kyber-pre-keys", _, rfl, by decide⟩
      · rw [h, norm_baseKeysFile]
        exact Or.inr ⟨"last-resort-kyber-pre-keys", _, rfl, by decide⟩
  have hNodup : (spec.map fun e => Arm64.normalizePath e.1).Nodup := by
    rw [show (spec.map fun e => Arm64.normalizePath e.1) = (pqPartyCandidatePathsOf st').map Arm64.normalizePath by rw [← hFst, List.map_map]; rfl]
    rcases hnd with ⟨hnd_s, hnd_o, hnd_ko, hnd_kl⟩
    have hApp : ∀ {a b : List Arm64.FsPath} {t : Nat}, (a.Nodup ∧ ∀ x ∈ a, keyGroupTag x < t) → b.Nodup → (∀ y ∈ b,
      keyGroupTag y = t) → (a ++ b).Nodup ∧ ∀ z ∈ a ++ b, keyGroupTag z < t + 1 := fun h hb htb =>
      ⟨List.nodup_append.mpr ⟨h.1, hb, fun x hx y hy heq => by have := h.2 x hx; have := htb y hy; subst heq; omega⟩,
       fun z hz => (List.mem_append.mp hz).elim (fun h1 => by have := h.2 z h1; omega)
         (fun h2 => by have := htb z h2; omega)⟩
    have hMapNd : ∀ (ids : List (BitVec 32)) (p : BitVec 32 → String) (d : String), (∀ i,
      Arm64.normalizePath (p i) = [d, toString i.toNat]) → ids.Nodup → ((ids.map p).map Arm64.normalizePath).Nodup := by
      intro ids p d hn
      induction ids with | nil => exact fun _ => by simp | cons i rest ih =>
        intro hnd
        obtain ⟨hni, hr⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, hn i]
        refine List.Nodup.cons (fun hm => ?_) (ih hr)
        obtain ⟨_, hq, heq⟩ := List.mem_map.mp hm
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
        rw [hn j] at heq
        injection heq with _ h2
        injection h2 with hstr
        exact hni (toString_bv32_inj hstr ▸ hj)
    have hLrkNd : ∀ (ids : List (BitVec 32)), ids.Nodup → (((ids.map fun i => [lastResortKyberPreKeyFile i,
      baseKeysFile i]).flatten).map Arm64.normalizePath).Nodup := by
      intro ids
      induction ids with | nil => exact fun _ => by simp | cons i rest ih =>
        intro hnd
        obtain ⟨hni, hr⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append, norm_lastResortKyberPreKeyFile,
          norm_baseKeysFile]
        refine List.Nodup.cons (fun hm => ?_) (List.Nodup.cons (fun ht => ?_) (ih hr))
        · rcases List.mem_cons.mp hm with hself | ht
          · injection hself with _ h2
            injection h2 with hstr
            exact toString_ne_baseKeys i.toNat i.toNat hstr
          · obtain ⟨_, hq, heq⟩ := List.mem_map.mp ht
            obtain ⟨_, hp, hqp⟩ := List.mem_flatten.mp hq
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
            rcases hqp with rfl | rfl
            · rw [norm_lastResortKyberPreKeyFile] at heq
              injection heq with _ h2
              injection h2 with hstr
              exact hni (toString_bv32_inj hstr ▸ hj)
            · rw [norm_baseKeysFile] at heq
              injection heq with _ h2
              injection h2 with hstr
              exact toString_ne_baseKeys i.toNat j.toNat hstr.symm
        · obtain ⟨_, hq, heq⟩ := List.mem_map.mp ht
          obtain ⟨_, hp, hqp⟩ := List.mem_flatten.mp hq
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
          rcases hqp with rfl | rfl
          · rw [norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ h2
            injection h2 with hstr
            exact toString_ne_baseKeys j.toNat i.toNat hstr
          · rw [norm_baseKeysFile] at heq
            injection heq with _ h2
            injection h2 with hstr
            have hstr' : toString i.toNat = toString j.toNat := by
              have hl : (toString i.toNat).toList ++ ".base-keys".toList = (toString j.toNat).toList ++
                ".base-keys".toList := by
                rw [← String.toList_append, ← String.toList_append, hstr]
              have htl := List.append_cancel_right hl
              rw [← String.ofList_toList (s := toString i.toNat), ← String.ofList_toList (s := toString j.toNat), htl]
            exact hni (toString_bv32_inj hstr' ▸ hj)
    unfold pqPartyCandidatePathsOf pqPartyCandidatePaths
    simp only [List.map_append]
    have hNorm5 : [addressFile, identityKeyPairFile, registrationIdFile,
      identityFile (partyAddressName st'.party.other),
      sessionFile (partyAddress st'.party.other)].map Arm64.normalizePath =
        [["address"], ["identity-key-pair"], ["registration-id"], ["identities", partyAddressName st'.party.other],
          ["sessions", (partyAddress st'.party.other).text]] := by
      cases st'.party.other <;> decide
    have s0 : ([addressFile, identityKeyPairFile, registrationIdFile, identityFile (partyAddressName st'.party.other),
      sessionFile (partyAddress st'.party.other)].map Arm64.normalizePath).Nodup ∧ ∀ k ∈ [addressFile,
      identityKeyPairFile, registrationIdFile, identityFile (partyAddressName st'.party.other),
      sessionFile (partyAddress st'.party.other)].map Arm64.normalizePath, keyGroupTag k < 1 := by
      rw [hNorm5]
      cases st'.party.other <;>
        exact ⟨by decide, fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide⟩
    have s1 := hApp s0 (hMapNd _ _ _ norm_signedPreKeyFile hnd_s) fun _ hk => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      rw [norm_signedPreKeyFile]
      rfl
    have s2 := hApp s1 (hMapNd _ _ _ norm_oneTimePreKeyFile hnd_o) fun _ hk => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      rw [norm_oneTimePreKeyFile]
      rfl
    have s3 := hApp s2 (hMapNd _ _ _ norm_oneTimeKyberPreKeyFile hnd_ko) fun _ hk => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      rw [norm_oneTimeKyberPreKeyFile]
      rfl
    exact (hApp s3 (hLrkNd _ hnd_kl) fun _ hk => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, hp2, hpi⟩ := List.mem_flatten.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp2
      rcases List.mem_cons.mp hpi with rfl | h2
      · rw [norm_lastResortKyberPreKeyFile]
        rfl
      · rcases List.mem_cons.mp h2 with rfl | hn
        · rw [norm_baseKeysFile]
          rfl
        · cases hn).1
  rw [← hFst]
  unfold readBackDir
  have hRead : ∀ (l : List (String × Option (List (BitVec 8)))), (∀ p obs, (p,
    obs) ∈ l → filesOf (prefixFiles ++ encodeDir W st') p = obs) →
    (l.map Prod.fst).filterMap (fun p => (filesOf (prefixFiles ++ encodeDir W st') p).map fun bs => (p,
    bs)) = l.filterMap (fun (p, obs) => obs.map fun bs => (p, bs)) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons e r ih =>
      intro hf
      rcases e with ⟨p, obs⟩
      simp only [List.map_cons, List.filterMap_cons, hf p obs (List.Mem.head _)]
      rw [ih (fun q o hm => hf q o (List.Mem.tail _ hm))]
  refine (hRead spec fun p obs hmem => ?_).trans hPres
  have hSome : ∃ bs, obs = some bs := by
    dsimp only [spec] at hmem
    rcases List.mem_append.mp hmem with hh | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with h1 | h2 | h3 | h4 | h5
      · cases h1
        exact ⟨_, rfl⟩
      · cases h2
        exact ⟨_, rfl⟩
      · cases h3
        exact ⟨_, rfl⟩
      · cases hp' : st'.peerId with
        | none => simp [hp'] at hpeer
        | some _ =>
          simp only [hp', Option.map_some] at h4
          cases h4
          exact ⟨_, rfl⟩
      · cases hs' : st'.session with
        | none => simp [hs'] at hsess
        | some xg =>
          rcases xg with ⟨_, _⟩
          simp only [hs', Option.map_some] at h5
          cases h5
          exact ⟨_, rfl⟩
    · obtain ⟨⟨_, bs⟩, _, heq⟩ := List.mem_map.mp hp
      injection heq with _ h2
      exact ⟨bs, h2.symm⟩
  obtain ⟨bs, rfl⟩ := hSome
  rw [← hPres]
  obtain ⟨u, v, hsp⟩ := List.append_of_mem hmem
  have hnd' : ((u.map fun e => Arm64.normalizePath e.1) ++ Arm64.normalizePath p :: (v.map fun e =>
    Arm64.normalizePath e.1)).Nodup := by
    simpa [hsp, List.map_append] using hNodup
  have hnv : Arm64.normalizePath p ∉ v.map fun e => Arm64.normalizePath e.1 :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  rw [hsp, List.filterMap_append, List.filterMap_cons]
  dsimp only
  rw [Option.map_some, ← List.append_assoc]
  have hMemV : ∀ f ∈ v.filterMap (fun (p, obs) => obs.map fun bs => (p, bs)), (f.1, some f.2) ∈ v := fun f hf => by
    obtain ⟨⟨_, obs⟩, hm, heq⟩ := List.mem_filterMap.mp hf
    cases obs with
    | none => cases heq
    | some _ =>
      simp only [Option.map_some, Option.some.injEq] at heq
      subst heq
      exact hm
  exact filesOf_hit _ _ p bs (hValid (p,
    some bs) hmem) (fun f hf => hValid _ (hsp ▸ List.mem_append_right _ (List.Mem.tail _ (hMemV f hf))))
    (fun f hf heq => hnv (heq ▸ List.mem_map.mpr ⟨_, hMemV f hf, rfl⟩))

/-- Reading back `pqPartyCandidatePathsOf st` after an accepted `PqStep X W st st'` yields
`encodeDir W st'`. -/
theorem readBackDir_pqObserve_ok_eq {X : UnreachedPqxdhPrimitives} {W : PEParams} {st st' : PqParty}
    (prefixFiles : List (String × List (BitVec 8))) (hnd : PqDirIdsNodup st) (hstep : PqStep X W st st') :
    readBackDir (pqPartyCandidatePathsOf st) (filesOf (prefixFiles ++ encodeDir W st')) = encodeDir W st' := by
  obtain ⟨_, _, _, _, _, _, hcand, _, hpeer, hsess⟩ := pqStep_preserves_shape hstep
  rw [← hcand]
  exact readBackDir_append_encodeDir_full_eq W prefixFiles st' (pqStep_preserves_idsNodup hnd hstep) hpeer hsess

end CryptoVerification.SignalSession
