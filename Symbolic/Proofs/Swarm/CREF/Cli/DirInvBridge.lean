/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Cli.AddressParamsDefs
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.CodecInj
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# PQXDH Directory Invariants and Projections

Defines `PqPartyInv`, `PqBobInv`, and `PqDirInv` relating `CliTurn` snapshots and Bob's
`.base-keys` replay list to `PqParty` states, and derives `PqxdhPartyInSpecDomain`,
`CliTurn.records`, and `CliTurn.opkUsed` projections.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli

open DY DY.Comparse
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec CryptoVerification.SignalSession
open LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec (encodeVarint_ne_nil)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.UntrustedSpecs.Cli
  (ReachablePqxdhSessionFor addrOfParty addrOfParty_partyAddress encodeDirFor
   encodeDirFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
   reachablePqxdhSessionFor_partyAddress_iff serializedAddressesFor textBytes_validCliAddress
   validAddressPair_partyAddress validCliAddress_text_length validComp_validCliAddressText
   validComp_validCliName)
open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)

/-! ## Clamping and party projections -/

theorem cliTextBytes_eq_signalTextBytes (s : String) :
    DY.Libsignal.Composed.Refinement.Cli.textBytes s =
      CryptoVerification.SignalSession.textBytes s := by
  unfold DY.Libsignal.Composed.Refinement.Cli.textBytes
    CryptoVerification.SignalSession.textBytes CryptoVerification.LibsignalTripleRatchetRepr.utf8
  exact List.map_congr_left fun _ _ => BitVec.eq_of_toNat_eq (by simp)

theorem clamp_toList_eq_clampScalar (v : List.Vector (BitVec 8) 32) :
    DY.Libsignal.Composed.Refinement.clamp v.toList = (Ratchet.clampScalar v).toList := by
  rcases v with ⟨l, hl⟩
  change DY.Libsignal.Composed.Refinement.clamp l =
    (l.set 0 (l[0] &&& 0xf8#8)).set 31 ((l[31] &&& 0x7f#8) ||| 0x40#8)
  refine List.ext_getElem (by simp [DY.Libsignal.Composed.Refinement.clamp, hl]) fun i h1 _ => ?_
  simp only [DY.Libsignal.Composed.Refinement.clamp, hl, ↓reduceIte, List.getElem_mapIdx,
    List.getElem_set, DY.Libsignal.Composed.Refinement.clampByte]
  by_cases h0 : i = 0; · subst h0; simp
  by_cases h31 : i = 31; · subst h31; simp
  split_ifs <;> first | rfl | omega

theorem bytesToVec_toList_of_len {n : Nat} {bs : HwBytes} (hlen : bs.length = n) :
    (bytesToVec n bs).toList = bs := by
  change (bs ++ List.replicate n 0#8).take n = bs
  rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.take_of_length_le (Nat.le_of_eq hlen)]

theorem pubBytes_eq_keyPairOf_of_modelAgree {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (v : List.Vector (BitVec 8) 32) :
    pubBytes interp v.toList = (keyPairOf P.C v).publicKey.bytes.toList := by
  unfold pubBytes keyPairOf
  rw [clamp_toList_eq_clampScalar v, hagree.2.2.2.2.1 (Ratchet.clampScalar v), Option.getD_some]

theorem pubBytes_length_of_modelAgree {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) {bs : HwBytes} (hlen : bs.length = 32) :
    (pubBytes interp bs).length = 32 := by
  rw [← bytesToVec_toList_of_len hlen, pubBytes_eq_keyPairOf_of_modelAgree hagree]
  exact (keyPairOf P.C (bytesToVec 32 bs)).publicKey.bytes.2

theorem ecKey_pubBytes_eq_djbKey_keyPairOf {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) {bs : HwBytes} (hlen : bs.length = 32) :
    ecKey (pubBytes interp bs) = djbKey (keyPairOf P.C (bytesToVec 32 bs)).publicKey.bytes := by
  conv_lhs => rw [← bytesToVec_toList_of_len hlen, pubBytes_eq_keyPairOf_of_modelAgree hagree]
  rfl

/-- Party tag corresponding to participant `p` in `r` (`.A` for `r.alice`, `.B` otherwise). -/
@[expose] def partyOf (r : ProtocolSetup) (p : Participant) : Party :=
  if p = r.alice then .A else .B

@[simp] theorem partyOf_alice (r : ProtocolSetup) : partyOf r r.alice = .A := by simp [partyOf]
theorem partyOf_bob {r : ProtocolSetup} (hne : r.alice ≠ r.bob) : partyOf r r.bob = .B := by
  simp [partyOf, hne.symm]

@[simp] theorem addrOf_eq_addrE (r : ProtocolSetup) (p : Participant) :
    addrOf r p = partyAddress (partyOf r p) := by
  unfold addrOf nameOf partyOf partyAddress aliceUuid bobUuid partyAddressName; split_ifs <;> rfl

@[simp] theorem peerNameOf_eq_nameE_other (r : ProtocolSetup) (p : Participant) :
    peerNameOf r p = partyAddressName (partyOf r p).other := by
  unfold peerNameOf partyOf aliceUuid bobUuid partyAddressName Party.other; split_ifs <;> rfl

@[simp] theorem peerOf_eq_addrE_other (r : ProtocolSetup) (p : Participant) :
    peerOf r p = partyAddress (partyOf r p).other := by
  unfold peerOf partyAddress; rw [peerNameOf_eq_nameE_other]

@[simp] theorem sessionPathOf_eq_sessionFile (r : ProtocolSetup) (p : Participant) :
    sessionPathOf r p = sessionFile (partyAddress (partyOf r p).other) := by
  unfold sessionPathOf; rw [peerOf_eq_addrE_other]

theorem validCliAddress_addrOfParty {aA aB : Address}
    (hv : LibsignalBinary.UntrustedSpecs.Cli.ValidAddressPair aA aB) (P : Party) :
    LibsignalBinary.UntrustedSpecs.Cli.ValidCliAddress (addrOfParty aA aB P) := by
  cases P <;> [exact hv.1; exact hv.2.1]

theorem normalizePath_identityFile_of_valid {a : Address}
    (h : LibsignalBinary.UntrustedSpecs.Cli.ValidCliAddress a) :
    Arm64.normalizePath (identityFile a.name) = ["identities", a.name] := by
  obtain ⟨hne, hndot, _, hsl, _⟩ := validComp_validCliName h
  simpa [identityFile] using normalizePath_two (d := "identities") (s := a.name)
    (by decide) (by decide) (by decide) hsl
    (Bool.eq_false_iff.mpr fun he => hne (String.isEmpty_iff.mp he)) (bne_iff_ne.mpr hndot)

theorem normalizePath_sessionFile_of_valid {a : Address}
    (h : LibsignalBinary.UntrustedSpecs.Cli.ValidCliAddress a) :
    Arm64.normalizePath (sessionFile a) = ["sessions", a.text] := by
  obtain ⟨hne, hndot, _, hsl, _⟩ := validComp_validCliAddressText h
  simpa [sessionFile] using normalizePath_two (d := "sessions") (s := a.text)
    (by decide) (by decide) (by decide) hsl
    (Bool.eq_false_iff.mpr fun he => hne (String.isEmpty_iff.mp he)) (bne_iff_ne.mpr hndot)

theorem regularFileList_encodeDirFor (W : PEParams) {aA aB : Address}
    (hv : LibsignalBinary.UntrustedSpecs.Cli.ValidAddressPair aA aB) (st : PqParty) :
    RegularFileList (encodeDirFor W aA aB st) := by
  have hdn : ∀ (d suf : String) (n : Nat) (b : HwBytes), '/' ∉ d.toList → d.isEmpty = false →
      (d != ".") = true → d ∈ topFileDirs → '/' ∉ suf.toList →
      RegularFileList [(d ++ "/" ++ toString n ++ suf, b)] :=
    fun _ _ n _ h1 h2 h3 h4 hs => regularFile_two (normalizePath_dir_nat_suf n h1 h2 h3 hs) h4
  intro f hf; unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ |
    ⟨⟨i, _⟩, _, rfl⟩ | ⟨_, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
  · exact regularFile_root (p := addressFile) (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact regularFile_root (p := identityKeyPairFile) (by decide) (by decide) (by decide)
      (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (p := registrationIdFile) (by decide) (by decide) (by decide)
      (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases hp : st.peerId with _ | _; · simp [hp] at h
    simp only [hp, List.mem_singleton] at h; subst h
    exact regularFile_two (normalizePath_identityFile_of_valid (validCliAddress_addrOfParty hv _))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases hs : st.session with _ | _; · simp [hs] at h
    simp only [hs, List.mem_singleton] at h; subst h
    exact regularFile_two (normalizePath_sessionFile_of_valid (validCliAddress_addrOfParty hv _))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · exact hdn "signed-pre-keys" "" i.toNat _ (by decide) (by decide) (by decide) (by decide)
      (by decide) _ (List.mem_singleton.mpr (Prod.ext (by simp [signedPreKeyFile]) rfl))
  · exact hdn "one-time-pre-keys" "" i.toNat _ (by decide) (by decide) (by decide) (by decide)
      (by decide) _ (List.mem_singleton.mpr (Prod.ext (by simp [oneTimePreKeyFile]) rfl))
  · exact hdn "one-time-kyber-pre-keys" "" i.toNat _ (by decide) (by decide) (by decide) (by decide)
      (by decide) _ (List.mem_singleton.mpr (Prod.ext (by simp [oneTimeKyberPreKeyFile]) rfl))
  · rcases List.mem_cons.mp hl with rfl | hl'
    · exact hdn "last-resort-kyber-pre-keys" "" i.toNat _ (by decide) (by decide) (by decide)
        (by decide) (by decide) _
        (List.mem_singleton.mpr (Prod.ext (by simp [lastResortKyberPreKeyFile]) rfl))
    · rw [List.mem_singleton.mp hl']
      exact hdn "last-resort-kyber-pre-keys" ".base-keys" i.toNat _ (by decide) (by decide)
        (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr (Prod.ext (by simp [baseKeysFile]) rfl))

theorem secretBytes_0_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) :
    (secretBytes r 0).length = 32 := by
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hr.1
  simpa [secretBytes, h] using hr.2.1 (0, 32) (by rw [h]; simp)

theorem secretBytes_1_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) :
    (secretBytes r 1).length = 32 := by
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hr.1
  simpa [secretBytes, h] using hr.2.1 (5, 32) (by rw [h]; simp)

theorem secretBytes_2_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) :
    (secretBytes r 2).length = 32 := by
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hr.1
  simpa [secretBytes, h] using hr.2.1 (10, 32) (by rw [h]; simp)

theorem secretBytes_6_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) (hopk : r.withOpk = true) :
    (secretBytes r 6).length = 32 := by
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hr.1
  simpa [secretBytes, h, hopk] using hr.2.1 (22, 32) (by rw [h, hopk]; simp)

theorem idSecret_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) (p : Participant) :
    (idSecret r p).length = 32 := by
  unfold idSecret; split_ifs <;> [exact secretBytes_0_length hr; exact secretBytes_1_length hr]

theorem peerIdSecret_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) (p : Participant) :
    (peerIdSecret r p).length = 32 := by
  unfold peerIdSecret; split_ifs <;> [exact secretBytes_1_length hr; exact secretBytes_0_length hr]

private theorem extractLsb'_bytesToKey32 : ∀ (bs : HwBytes) (j : Nat) (hj : j < bs.length), j < 32 →
      (CryptoGames.HKDF.bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j]
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [CryptoGames.HKDF.bytesToKey32, hi]; omega
  | b :: rest, j + 1, hj, h32 => by
    change ((CryptoGames.HKDF.bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb'
      (8 * (j + 1)) 8 = rest[j]'(Nat.lt_of_succ_lt_succ hj)
    rw [_root_.Symbolic.Proofs.Swarm.SharedLowHelpers.extractLsb'_succ_bytesToKey32_cons b _ j h32]
    exact extractLsb'_bytesToKey32 rest j (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem keyToBytes32_bytesToKey32 {bs : HwBytes} (hlen : bs.length = 32) :
    CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [CryptoGames.HMAC.keyToBytes32, hlen]) fun j _ hj2 => ?_
  simpa only [CryptoGames.HMAC.keyToBytes32, List.getElem_ofFn] using
    extractLsb'_bytesToKey32 bs j hj2 (hlen ▸ hj2)

/-! ## Directory invariants and projections -/

/-- Per-party directory invariant coupling `d : Dir` (`filesOf (encodeDir P st)`) to
`st : PqParty` and Bob's `.base-keys` replay list to `accepted : List HwBytes`. -/
structure PqPartyInv (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (accepted : List HwBytes) (p : Participant) (st : PqParty) (d : DirectorySnapshot) : Prop where
  party_eq : st.party = partyOf r p
  me_eq : st.me = ⟨bytesToVec 32 (idSecret r p), regIdOf r p⟩
  peerId_eq : st.peerId = some ⟨⟨bytesToVec 32 (pubBytes interp (peerIdSecret r p))⟩⟩
  alice_stores : p = r.alice →
    st.signed = [] ∧ st.oneTime = [] ∧ st.kyberOneTime = [] ∧ st.kyberLastResort = []
  bob_stores : p ≠ r.alice →
    st.signed = [(r.spkId, ⟨bytesToVec 32 (secretBytes r 2),
        bytesToVec 64 (r.opaqueBytes (setupPublic r 5)), 0⟩)] ∧
    st.kyberOneTime = [] ∧
    ((r.withOpk = false ∧ st.oneTime = []) ∨ (r.withOpk = true ∧
       (st.oneTime = [(r.opkId, some (bytesToVec 32 (secretBytes r 6)))] ∨
        st.oneTime = [(r.opkId, none)]))) ∧
    ∃ seen, st.kyberLastResort = [(r.kpkId, ⟨bytesToVec 1568 (r.opaqueBytes (setupPublic r 6)),
         bytesToVec 3168 (r.kyberSecB.drop 1),
         bytesToVec 64 (r.opaqueBytes (setupPublic r 7)), 0⟩, seen)] ∧
      (∀ q ∈ seen, q.1 = r.spkId) ∧
      (∀ bk : HwBytes, bk ∈ accepted ↔ ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (r.spkId, v) ∈ seen)
  session_reach : ∀ x g, st.session = some (x, g) →
    (∃ g₀, ReachablePqxdhSession P st.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session) ∧
    g.party = st.party
  dir_eq : d = filesOf (encodeDir P st)

/-- Responder directory invariant accounting for `bobOff` quarantine. -/
@[expose] def PqBobInv (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (accepted : List HwBytes) (bobOff : Bool) (stB : PqParty) (d : DirectorySnapshot) : Prop :=
  if bobOff then
    ∃ d₀, PqPartyInv interp P r accepted r.bob stB d₀ ∧
      ∀ q, SamePath q (sessionPathOf r r.bob) = false → d q = d₀ q
  else
    PqPartyInv interp P r accepted r.bob stB d

/-- Two-party CLI directory invariant coupling `t : CliTurn` to `accepted : List HwBytes`. -/
@[expose] def PqDirInv (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (t : CliTurn) (accepted : List HwBytes) : Prop :=
  (∃ stA, PqPartyInv interp P r accepted r.alice stA (t.dirs r.alice)) ∧
  (∃ stB, PqBobInv interp P r accepted t.bobOff stB (t.dirs r.bob)) ∧
  (∀ p, p ≠ r.alice → p ≠ r.bob → t.dirs p = fun _ => none)

theorem pqPartyInv_alice_accepted_iff {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {acc₁ acc₂ : List HwBytes} {st : PqParty} {d : DirectorySnapshot} :
    PqPartyInv interp P r acc₁ r.alice st d ↔ PqPartyInv interp P r acc₂ r.alice st d := by
  constructor <;> intro h <;> exact ⟨h.1, h.2, h.3, h.4, fun hne => absurd rfl hne, h.6, h.7⟩

private theorem optFold_eq_none_of_forall_ne :
    ∀ (files : List (String × HwBytes)) (p : String) (init : Option HwBytes),
      (∀ f ∈ files, (Arm64.normalizePath p == Arm64.normalizePath f.1) = false) →
      files.foldl (fun acc kv =>
        if Arm64.normalizePath p == Arm64.normalizePath kv.1 then some kv.2 else acc) init = init
  | [], _, _, _ => rfl
  | f :: tl, p, init, h => by
    simp only [List.foldl_cons, h f (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact optFold_eq_none_of_forall_ne tl p init fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem filesOf_eq_none_of_forall_ne {files : List (String × HwBytes)} (hreg : RegularFileList files)
    {p : String} (hne : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf files p = none := by
  rw [filesOf_eq_optFold hreg]
  exact optFold_eq_none_of_forall_ne files p none fun f hf => beq_false_of_ne (hne f hf)

theorem filesOf_eq_some_of_mem_nodup {files : List (String × HwBytes)} (hreg : RegularFileList files)
    (hnd : (files.map fun f => Arm64.normalizePath f.1).Nodup)
    {p q : String} {b : HwBytes} (hmem : (q, b) ∈ files)
    (heq : Arm64.normalizePath p = Arm64.normalizePath q) :
    filesOf files p = some b := by
  rw [filesOf_eq_optFold hreg]
  induction files with
  | nil => cases hmem
  | cons hd tl ih =>
    have hreg_tl : RegularFileList tl := fun f hf => hreg f (List.mem_cons_of_mem _ hf)
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.foldl_cons, heq, beq_self_eq_true, ↓reduceIte]
      exact optFold_eq_none_of_forall_ne tl q (some b) fun f hf =>
        beq_false_of_ne fun hc => hnd.1 (hc ▸ List.mem_map_of_mem (f := fun x => Arm64.normalizePath x.1) hf)
    · have hneq : (Arm64.normalizePath p == Arm64.normalizePath hd.1) = false :=
        beq_false_of_ne fun hc => hnd.1 ((heq.symm.trans hc).symm ▸
          List.mem_map_of_mem (f := fun x => Arm64.normalizePath x.1) htl)
      simp only [List.foldl_cons, hneq, Bool.false_eq_true, ↓reduceIte]
      exact ih hreg_tl hnd.2 htl

theorem baseKeysFile_norm_ne_lr (i j : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) ≠ Arm64.normalizePath (baseKeysFile j) := by
  intro h
  have h1 : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] := by
    simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
      (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)
  have h2 : Arm64.normalizePath (baseKeysFile j) =
      ["last-resort-kyber-pre-keys", toString j.toNat ++ ".base-keys"] := by
    simpa [baseKeysFile] using normalizePath_dir_nat_suf
      (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") j.toNat
      (by decide) (by decide) (by decide) (by decide)
  have hs := (List.cons.inj ((List.cons.inj (h1.symm.trans (h.trans h2))).2)).1
  exact (toString_nat_seg i.toNat).2.1
    (by rw [hs, String.toList_append]; exact List.mem_append_right _ (by decide))

theorem head_norm_dir_nat_suf (d suf : String) (n : Nat)
    (hd1 : '/' ∉ d.toList) (hd2 : d.isEmpty = false) (hd3 : (d != ".") = true)
    (hs1 : '/' ∉ suf.toList) :
    (Arm64.normalizePath (d ++ "/" ++ toString n ++ suf)).head? = some d := by
  rw [normalizePath_dir_nat_suf n hd1 hd2 hd3 hs1]; rfl

private theorem nodup_append_of_head_in {l₁ l₂ : List Arm64.FsPath} {s₁ s₂ : List String}
    (h₁ : l₁.Nodup ∧ ∀ p ∈ l₁, ∃ t ∈ s₁, p.head? = some t)
    (h₂ : l₂.Nodup ∧ ∀ q ∈ l₂, ∃ t ∈ s₂, q.head? = some t)
    (hdisj : ∀ t ∈ s₁, t ∉ s₂) :
    (l₁ ++ l₂).Nodup ∧ ∀ p ∈ l₁ ++ l₂, ∃ t ∈ s₁ ++ s₂, p.head? = some t := by
  refine ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, fun p hp q hq heq => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨t₁, ht₁, hp₁⟩ := h₁.2 p hp; obtain ⟨t₂, ht₂, hq₂⟩ := h₂.2 q hq
    rw [heq, hq₂] at hp₁; exact hdisj t₁ ht₁ ((Option.some.inj hp₁) ▸ ht₂)
  · rcases List.mem_append.mp hp with hp₁ | hp₂
    · obtain ⟨t, ht, hp'⟩ := h₁.2 p hp₁; exact ⟨t, List.mem_append_left _ ht, hp'⟩
    · obtain ⟨t, ht, hp'⟩ := h₂.2 p hp₂; exact ⟨t, List.mem_append_right _ ht, hp'⟩

private theorem nodup_head_of_le1 {α : Type} {l : List α} (hl : l.length ≤ 1)
    {f : α → String × HwBytes} {tag : String}
    (hf : ∀ a ∈ l, (Arm64.normalizePath (f a).1).head? = some tag) :
    ((l.map f).map fun x => Arm64.normalizePath x.1).Nodup ∧
      ∀ p ∈ (l.map f).map (fun x => Arm64.normalizePath x.1), ∃ t ∈ [tag], p.head? = some t := by
  rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩
  · simp
  · refine ⟨List.nodup_singleton _, fun p hp => ⟨tag, by simp, ?_⟩⟩
    rw [List.map_singleton, List.map_singleton, List.mem_singleton] at hp
    exact hp ▸ hf a (List.mem_cons_self ..)
  · simp at hl

private theorem encodeDirFor_norm_nodup_and_heads (W' : PEParams) {aA aB : Address}
    (hv : LibsignalBinary.UntrustedSpecs.Cli.ValidAddressPair aA aB) (st : PqParty)
    (hsig : st.signed.length ≤ 1) (hot : st.oneTime.length ≤ 1)
    (hkot : st.kyberOneTime = []) (hklr : st.kyberLastResort.length ≤ 1) :
    ((encodeDirFor W' aA aB st).map fun f => Arm64.normalizePath f.1).Nodup ∧
      ∀ p ∈ (encodeDirFor W' aA aB st).map (fun f => Arm64.normalizePath f.1),
        ∃ t ∈ ["address", "identity-key-pair", "registration-id", "identities"] ++
            (if st.session.isSome then ["sessions"] else []) ++
            ["signed-pre-keys", "one-time-pre-keys", "last-resort-kyber-pre-keys"],
          p.head? = some t := by
  let nf : String × HwBytes → Arm64.FsPath := fun f => Arm64.normalizePath f.1
  let peerAddr := addrOfParty aA aB st.party.other
  let l0 : List (String × HwBytes) :=
    [(addressFile, CryptoVerification.SignalSession.textBytes (addrOfParty aA aB st.party).text),
     (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W'.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
     (registrationIdFile, CryptoVerification.SignalSession.le32 st.me.regId)]
  let l1 := match st.peerId with | some k => [(identityFile peerAddr.name, k.serialize)] | none => []
  let l2 := match st.session with | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)] | none => []
  let l3 := st.signed.map fun (i, k) => (signedPreKeyFile i, signedRecordBytes W'.C i k)
  let l4 := st.oneTime.map fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W'.C i sk | none => [])
  let l5 := (st.kyberLastResort.map fun (i, k, seen) =>
    [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
  have hed : encodeDirFor W' aA aB st = l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 := by
    unfold encodeDirFor; rw [hkot]
    simp only [l0, l1, l2, l3, l4, l5, peerAddr, List.map_nil, List.append_nil]; rfl
  have h0 : (l0.map nf).Nodup ∧ ∀ p ∈ l0.map nf,
      ∃ t ∈ ["address", "identity-key-pair", "registration-id"], p.head? = some t := by
    dsimp only [l0, nf, List.map]; decide
  have h1 : (l1.map nf).Nodup ∧ ∀ p ∈ l1.map nf, ∃ t ∈ ["identities"], p.head? = some t := by
    dsimp only [l1]; cases st.peerId
    · simp
    · refine ⟨List.nodup_singleton _, fun p hp => ⟨"identities", by simp, ?_⟩⟩
      rw [List.mem_singleton.mp hp]; dsimp only [nf]
      rw [normalizePath_identityFile_of_valid (validCliAddress_addrOfParty hv _)]; rfl
  have h2 : (l2.map nf).Nodup ∧ ∀ p ∈ l2.map nf,
      ∃ t ∈ (if st.session.isSome then ["sessions"] else []), p.head? = some t := by
    dsimp only [l2]; cases st.session
    · simp
    · refine ⟨List.nodup_singleton _, fun p hp => ⟨"sessions", by simp, ?_⟩⟩
      rw [List.mem_singleton.mp hp]; dsimp only [nf]
      rw [normalizePath_sessionFile_of_valid (validCliAddress_addrOfParty hv _)]; rfl
  have h3 := nodup_head_of_le1 hsig (f := fun ik => (signedPreKeyFile ik.1, signedRecordBytes W'.C ik.1 ik.2))
    (tag := "signed-pre-keys") fun ⟨i, _⟩ _ => by
      simpa [signedPreKeyFile] using head_norm_dir_nat_suf "signed-pre-keys" "" i.toNat
        (by decide) (by decide) (by decide) (by decide)
  have h4 := nodup_head_of_le1 hot (f := fun ik =>
      (oneTimePreKeyFile ik.1, match ik.2 with | some sk => oneTimeRecordBytes W'.C ik.1 sk | none => []))
    (tag := "one-time-pre-keys") fun ⟨i, _⟩ _ => by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" i.toNat
        (by decide) (by decide) (by decide) (by decide)
  have h5 : (l5.map nf).Nodup ∧ ∀ p ∈ l5.map nf, ∃ t ∈ ["last-resort-kyber-pre-keys"], p.head? = some t := by
    dsimp only [l5]; rcases hk : st.kyberLastResort with _ | ⟨⟨i, _, _⟩, _ | _⟩
    · simp
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨by simp [nf, baseKeysFile_norm_ne_lr i i], fun p hp => ⟨"last-resort-kyber-pre-keys", by simp, ?_⟩⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · simpa [nf, lastResortKyberPreKeyFile] using head_norm_dir_nat_suf
          "last-resort-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide)
      · rw [List.mem_singleton.mp hp']
        simpa [nf, baseKeysFile] using head_norm_dir_nat_suf
          "last-resort-kyber-pre-keys" ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide)
    · rw [hk] at hklr; simp at hklr
  have hc := nodup_append_of_head_in
    (nodup_append_of_head_in (nodup_append_of_head_in (nodup_append_of_head_in
      (nodup_append_of_head_in h0 h1 (by decide)) h2 (by cases st.session.isSome <;> decide))
      h3 (by cases st.session.isSome <;> decide))
      h4 (by cases st.session.isSome <;> decide))
    h5 (by cases st.session.isSome <;> decide)
  rw [hed]; simp only [List.map_append, List.append_assoc] at hc ⊢; exact hc

theorem encodeDir_norm_nodup (W' : PEParams) (st : PqParty)
    (hsig : st.signed.length ≤ 1) (hot : st.oneTime.length ≤ 1)
    (hkot : st.kyberOneTime = []) (hklr : st.kyberLastResort.length ≤ 1) :
    ((encodeDir W' st).map fun f => Arm64.normalizePath f.1).Nodup := by
  rw [← encodeDirFor_partyAddress]
  exact (encodeDirFor_norm_nodup_and_heads W' validAddressPair_partyAddress st hsig hot hkot hklr).1

theorem pqPartyInv_store_bounds {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {accepted : List HwBytes} {p : Participant} {st : PqParty} {d : DirectorySnapshot}
    (h : PqPartyInv interp P r accepted p st d) :
    st.signed.length ≤ 1 ∧ st.oneTime.length ≤ 1 ∧ st.kyberOneTime = [] ∧ st.kyberLastResort.length ≤ 1 := by
  by_cases hp : p = r.alice
  · obtain ⟨hs, ho, hko, hkl⟩ := h.alice_stores hp; simp [hs, ho, hko, hkl]
  · obtain ⟨hs, hko, ho, ⟨_, hkl, _, _⟩⟩ := h.bob_stores hp
    refine ⟨by simp [hs], ?_, hko, by simp [hkl]⟩
    rcases ho with ⟨_, ho⟩ | ⟨_, ho | ho⟩ <;> simp [ho]

private theorem reachablePqxdhSessionWithAddrs_of_reachPq {W : PEParams}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (h : ReachablePqxdhSession W me x g) :
    LibsignalBinary.UntrustedSpecs.SignalSession.ReachablePqxdhSessionWithAddrs W
      (serializedAddressesFor uuidTryParse (partyAddress .A) (partyAddress .B))
      (serializedAddressesFor uuidTryParse (partyAddress .B) (partyAddress .A)) me x g := by
  have hF := reachablePqxdhSessionFor_partyAddress_iff.mpr h
  clear h
  induction hF with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

theorem wfPq_of_pqPartyInv {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {accepted : List HwBytes} {p : Participant} {st : PqParty} {d : DirectorySnapshot}
    (h : PqPartyInv interp P r accepted p st d) (hfb : FilesBounded d) :
    PqxdhPartyInSpecDomain P st := by
  apply pqxdhPartyInSpecDomainFor_partyAddress_iff.mp
  have hv := validAddressPair_partyAddress
  obtain ⟨hsig, hot, hkot, hklr⟩ := pqPartyInv_store_bounds h
  have hnd := (encodeDirFor_norm_nodup_and_heads P hv st hsig hot hkot hklr).1
  have hreg := regularFileList_encodeDirFor P hv st
  have htxt : (CryptoVerification.SignalSession.textBytes
      (addrOfParty (partyAddress .A) (partyAddress .B) st.party).text).length ≤ fileCapBytes := by
    have ha := validCliAddress_addrOfParty hv st.party
    rw [textBytes_validCliAddress ha]
    have := (validCliAddress_text_length ha).2
    simp only [Arm64.Process.bytesOfString, List.length_map, String.length_toList]
    unfold fileCapBytes; omega
  have hcap :=
    LibsignalBinary.UntrustedSpecs.SignalSession.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      P (addrOfParty (partyAddress .A) (partyAddress .B) st.party)
      (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other) htxt
      (serializedAddressesFor uuidTryParse (partyAddress .A) (partyAddress .B))
      (serializedAddressesFor uuidTryParse (partyAddress .B) (partyAddress .A)) st
      fun x g hsess => by
        obtain ⟨⟨g₀, hR₀, -, hs₀⟩, -⟩ := h.session_reach x g hsess
        exact ⟨g₀, reachablePqxdhSessionWithAddrs_of_reachPq hR₀, hs₀⟩
  have hdirF : d = filesOf (encodeDirFor P (partyAddress .A) (partyAddress .B) st) := by
    rw [encodeDirFor_partyAddress]; exact h.dir_eq
  have hfiles : ∀ f ∈ encodeDirFor P (partyAddress .A) (partyAddress .B) st,
      f.2.length < 2 ^ 31 ∧ ((∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes) := fun f hfm =>
    ⟨hfb f.1 f.2 (hdirF ▸ filesOf_eq_some_of_mem_nodup hreg hnd hfm rfl), hcap f hfm⟩
  have hnd1 : ∀ {α β : Type} (l : List (α × β)), l.length ≤ 1 → (l.map Prod.fst).Nodup := fun l hl => by
    rcases l with _ | ⟨_, _ | _⟩ <;> simp_all
  refine ⟨fun x g hsess => ?_, hfiles, hnd1 _ hsig, hnd1 _ hot, by simp [hkot], hnd1 _ hklr⟩
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp⟩ := h.session_reach x g hsess
  exact ⟨⟨g₀, reachablePqxdhSessionFor_partyAddress_iff.mpr hR₀, hp₀, hs₀⟩, hgp,
    (hfiles (sessionFile (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other),
      encodeRecordUnderExtras (fun _ => x) g) (by unfold encodeDirFor; simp [hsess])).1⟩

theorem encodeRecordX_ne_nil (x : RecordExtras) (g : GhostState HwBytes) :
    encodeRecordUnderExtras (fun _ => x) g ≠ [] := by
  rw [encodeRecordX_eq_encodeRecord_pqSession]
  unfold CryptoVerification.E2E.Record.encodeRecord CryptoVerification.E2E.Record.msgField
    CryptoVerification.E2E.Record.lenField encodeKey
  intro h; exact encodeVarint_ne_nil _ (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1

theorem oneTimeRecordBytes_ne_nil (C : Crypto) (id : BitVec 32) (sk : List.Vector (BitVec 8) 32) :
    oneTimeRecordBytes C id sk ≠ [] :=
  DY.Libsignal.Composed.Refinement.Cli.SDet.oneTimeRecordBytes_ne_nil C id sk

theorem not_mem_encodeDirFor_head_ne {W' : PEParams} {aA aB : Address}
    (hv : LibsignalBinary.UntrustedSpecs.Cli.ValidAddressPair aA aB)
    {st : PqParty} {p : String} (hhead : ∀ f ∈ encodeDirFor W' aA aB st,
      (Arm64.normalizePath p).head? ≠ (Arm64.normalizePath f.1).head?) :
    filesOf (encodeDirFor W' aA aB st) p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_encodeDirFor W' hv st) fun f hf heq =>
    hhead f hf (congrArg List.head? heq)

theorem encodeDirFor_none_session_head_ne (P : PEParams) {aA aB : Address}
    (hv : LibsignalBinary.UntrustedSpecs.Cli.ValidAddressPair aA aB)
    {st : PqParty} (hsig : st.signed.length ≤ 1) (hot : st.oneTime.length ≤ 1)
    (hkot : st.kyberOneTime = []) (hklr : st.kyberLastResort.length ≤ 1)
    (hsess : st.session = none) :
    ∀ f ∈ encodeDirFor P aA aB st, (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
  have hheads := (encodeDirFor_norm_nodup_and_heads P hv st hsig hot hkot hklr).2
  intro f hf heq
  obtain ⟨t, ht, hft⟩ := hheads _ (List.mem_map_of_mem (f := fun x => Arm64.normalizePath x.1) hf)
  rw [hsess] at ht; rw [heq] at hft; cases Option.some.inj hft; exact absurd ht (by decide)

theorem records_of_pqPartyInv {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {accepted : List HwBytes} {t : CliTurn} {p : Participant} {st : PqParty}
    (h : PqPartyInv interp P r accepted p st (t.dirs p)) :
    t.records r p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  have hv := validAddressPair_partyAddress
  obtain ⟨hsig, hot, hkot, hklr⟩ := pqPartyInv_store_bounds h
  have hnd := (encodeDirFor_norm_nodup_and_heads P hv st hsig hot hkot hklr).1
  have hreg := regularFileList_encodeDirFor P hv st
  have hdir : t.dirs p (sessionPathOf r p) =
      st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
    rw [h.dir_eq, ← encodeDirFor_partyAddress, sessionPathOf_eq_sessionFile, ← h.party_eq,
      ← addrOfParty_partyAddress st.party.other]
    cases hsess : st.session with
    | some xg => exact filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirFor; simp [hsess]) rfl
    | none =>
      refine not_mem_encodeDirFor_head_ne hv fun f hfm heq => ?_
      have hsh : (Arm64.normalizePath (sessionFile
          (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other))).head? = some "sessions" := by
        rw [normalizePath_sessionFile_of_valid (validCliAddress_addrOfParty hv _)]; rfl
      exact encodeDirFor_none_session_head_ne P hv hsig hot hkot hklr hsess f hfm (heq.symm.trans hsh)
  unfold CliTurn.records; rw [hdir]
  cases st.session with
  | none => rfl
  | some xg => simp [encodeRecordX_ne_nil xg.1 xg.2]

theorem opkUsed_of_pqPartyInv {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {accepted : List HwBytes} {t : CliTurn} {stB : PqParty}
    (hne : r.alice ≠ r.bob) (hB : PqPartyInv interp P r accepted r.bob stB (t.dirs r.bob)) :
    (r.withOpk = false → t.opkUsed r = false) ∧
    (r.withOpk = true →
      (t.opkUsed r = false ↔ stB.oneTime = [(r.opkId, some (bytesToVec 32 (secretBytes r 6)))]) ∧
      (t.opkUsed r = true ↔ stB.oneTime = [(r.opkId, none)])) := by
  refine ⟨fun hno => by simp [CliTurn.opkUsed, hno], fun hopk => ?_⟩
  have hv := validAddressPair_partyAddress
  obtain ⟨hsig, hot, hkot, hklr⟩ := pqPartyInv_store_bounds hB
  have hnd := (encodeDirFor_norm_nodup_and_heads P hv stB hsig hot hkot hklr).1
  have hreg := regularFileList_encodeDirFor P hv stB
  have hdirF : t.dirs r.bob = filesOf (encodeDirFor P (partyAddress .A) (partyAddress .B) stB) := by
    rw [encodeDirFor_partyAddress]; exact hB.dir_eq
  obtain ⟨_, _, ho, _⟩ := hB.bob_stores hne.symm
  rcases ho with ⟨hno, _⟩ | ⟨_, hot_some | hot_none⟩
  · cases hno.symm.trans hopk
  · have hlookup : t.dirs r.bob (oneTimePreKeyFile r.opkId) =
        some (oneTimeRecordBytes P.C r.opkId (bytesToVec 32 (secretBytes r 6))) :=
      hdirF ▸ filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirFor; simp [hot_some]) rfl
    have hu : t.opkUsed r = false := by
      simp [CliTurn.opkUsed, hopk, hlookup,
        oneTimeRecordBytes_ne_nil P.C r.opkId (bytesToVec 32 (secretBytes r 6))]
    simp [hu, hot_some]
  · have hlookup : t.dirs r.bob (oneTimePreKeyFile r.opkId) = some [] :=
      hdirF ▸ filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirFor; simp [hot_none]) rfl
    have hu : t.opkUsed r = true := by simp [CliTurn.opkUsed, hopk, hlookup]
    simp [hu, hot_none]

theorem opkUsed_of_pqBobInv {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {accepted : List HwBytes} {t : CliTurn} {stB : PqParty}
    (hne : r.alice ≠ r.bob) (hB : PqBobInv interp P r accepted t.bobOff stB (t.dirs r.bob)) :
    (r.withOpk = false → t.opkUsed r = false) ∧
    (r.withOpk = true →
      (t.opkUsed r = false ↔ stB.oneTime = [(r.opkId, some (bytesToVec 32 (secretBytes r 6)))]) ∧
      (t.opkUsed r = true ↔ stB.oneTime = [(r.opkId, none)])) := by
  unfold PqBobInv at hB
  cases hbo : t.bobOff
  · rw [hbo] at hB; exact opkUsed_of_pqPartyInv hne hB
  · rw [hbo] at hB; rcases hB with ⟨d₀, hB₀, hag⟩
    let t₀ : CliTurn := { t with dirs := fun q => if q = r.bob then d₀ else t.dirs q }
    have hsp : SamePath (oneTimePreKeyFile r.opkId) (sessionPathOf r r.bob) = false := by
      apply beq_false_of_ne; intro heq
      have h1 : (Arm64.normalizePath (oneTimePreKeyFile r.opkId)).head? = some "one-time-pre-keys" := by
        simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" r.opkId.toNat
          (by decide) (by decide) (by decide) (by decide)
      have h2 : (Arm64.normalizePath (sessionPathOf r r.bob)).head? = some "sessions" := by
        rw [sessionPathOf_eq_sessionFile, ← addrOfParty_partyAddress,
          normalizePath_sessionFile_of_valid (validCliAddress_addrOfParty validAddressPair_partyAddress _)]
        rfl
      have hhd := congrArg List.head? heq; rw [h1, h2] at hhd
      exact absurd (Option.some.inj hhd) (by decide)
    have hopk : t.opkUsed r = t₀.opkUsed r := by
      unfold CliTurn.opkUsed; simp only [t₀, ↓reduceIte, hag (oneTimePreKeyFile r.opkId) hsp]
    rw [hopk]; exact opkUsed_of_pqPartyInv hne (by simpa [t₀] using hB₀)

end Symbolic.Swarm.CREF.Cli
