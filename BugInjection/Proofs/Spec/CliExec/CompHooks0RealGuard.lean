/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.CliExec.CompHooks0
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealSha512 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.InputsInj
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.ModelCongr

/-!
# `RealHooksAgreeOnInput compHooks0` Witness Guard Lemmas

Proves `RealHooksAgreeOnInput compHooks0 i` (`ElfGuard.DirsAgreeOnInput ∧ ElfGuard.ModelAgreesOnInput`
against `realCliHooks`) across **all** matching `PqParty` states in `PqxdhPartyInSpecDomain` for
concrete witness `Inputs`:
* `realP0_eq_hybrid` equates `⟨realCliHooks.C, realCliHooks.Q⟩` to `realP0Hybrid` using the certified
  table-accelerated primitives in `CompHooks0Guard` and `CompHooks0Real{X25519,Sha512,Kyber,Mlkem}`;
* `DirsAgreeOnInput` extracts `PqPartyEquiv st st₀` for any matching `pqInputs` call, proves
  `encodeDir compP0 st = encodeDir realP0 st` from `checkPartyKeysInTable st₀ = true`, and transports
  `PqxdhPartyInSpecDomain compP0 st` to `PqxdhPartyInSpecDomain realP0 st`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard

open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey PublicKey SessionState initializeInitiatorSession
)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras
  UnreachedPqxdhPrimitives ReachablePqxdhSession initiateInput initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf modelPrims partyAddressName pqxdhSpqrSession u8Vec wirePrekey
)
open CryptoVerification.SignalSession (
  Inputs PqParty PqxdhPartyInSpecDomain baseKeysFile bundleDir coinsFile encodeDir filesOf
  lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes
  partyAddress pqInitInputs pqInputs pqRecvInputs pqSendInputs publicBundleOf signedPreKeyFile
  signedRecordBytes stdioPaths
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (
  BundleFilesFlat InputsEquiv RealHooksAgreeOnInput realCliHooks
)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (DirsAgreeOnInput preKeyOfBody?)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  PqPartyEquiv RegularFileList filesOf_append_of_regular mem_of_filesOf_eq_some
  normalizePath_dir_nat_suf regularFileList_bundle_files regularFileList_coins
  regularFileList_encodeDir
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  checkInitEqAt checkPartyWF checkRecvPrekeyEqAt checkSendEqAt compP0 dummyX initiateCoreFast
  initiateState_eq_of_checkInitEqAt inputsEquiv_symm inputsEquiv_trans
  modelAgreesOnInput_of_pqInitInputsAt modelAgreesOnInput_of_pqRecvPrekey_noneAt
  modelAgreesOnInput_of_pqSendInputsAt modelPrimsFast optEqBool pqPartyEquiv_of_checkPartyWF
  prodEqBool recvMap_eq_of_checkRecvPrekeyEqAt sendMap_eq_of_checkSendEqAt sessionStateEqBool
  sha256CompressTabled sha256CompressTabled_eq_spqr u8StrFast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0 (compHooks0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0 (compSecretIdx)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber (
  kyberDecapsHybrid kyberDecapsHybrid_eq kyberEncapsHybrid kyberEncapsHybrid_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealSha512 (
  sha512CompressTabled sha512CompressTabled_eq_ref
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  compLookupPub_eq_x25519Pubkey_of_secretIdx x25519DhFast x25519DhFast_eq_ref x25519PubFast
  x25519PubFast_eq_ref
)

public section
set_option autoImplicit false

/-! ## Certified Hybrid `PEParams` for `realCliHooks` -/

/-- `PEParams` view of `realCliHooks`. -/
@[expose] noncomputable def realP0 : PEParams := ⟨realCliHooks.C, realCliHooks.Q⟩

/-- Certified table-accelerated `PEParams` equal to `realP0`. -/
@[expose] noncomputable def realP0Hybrid : PEParams :=
  ⟨{ F := sha256CompressTabled
     E := CryptoGames.AES256.aes256Enc
     D := CryptoGames.AES256.aes256Dec
     X := x25519DhFast
     pubKey := x25519PubFast },
   { F512 := sha512CompressTabled
     encaps := kyberEncapsHybrid
     decaps := kyberDecapsHybrid
     K := mlkem768Hybrid }⟩

theorem realP0_eq_hybrid : realP0 = realP0Hybrid := by
  unfold realP0 realP0Hybrid realCliHooks
  dsimp only
  rw [sha256CompressTabled_eq_spqr, x25519DhFast_eq_ref, x25519PubFast_eq_ref,
      sha512CompressTabled_eq_ref, kyberEncapsHybrid_eq, kyberDecapsHybrid_eq, mlkem768Hybrid_eq]
  rfl

@[expose] noncomputable def checkInitEqReal := checkInitEqAt compP0 realP0Hybrid
@[expose] noncomputable def checkSendEqReal := checkSendEqAt compP0 realP0Hybrid
@[expose] noncomputable def checkRecvPrekeyEqReal := checkRecvPrekeyEqAt compP0 realP0Hybrid

/-! ## Fast String/Model Bridges for Concrete Reachability Checks -/

private theorem byteArray_loop_eq' (arr : Array UInt8) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i r = r.reverse ++ arr.toList.drop i := by
  unfold ByteArray.toList.loop; split
  · next h =>
    have hi : i < arr.size := h
    have his : i < arr.toList.length := by simpa using hi
    have hget : (ByteArray.mk arr).get! i = arr.toList[i]'his := by
      simp [ByteArray.get!, getElem!_pos arr i hi]
    rw [byteArray_loop_eq' arr (i + 1) ((ByteArray.mk arr).get! i :: r), hget,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons his]
  · next h =>
    have hi : arr.toList.length ≤ i := by have : ¬ i < arr.size := h; simp at *; omega
    rw [List.drop_eq_nil_of_le hi, List.append_nil]
termination_by arr.size - i
decreasing_by have : i < arr.size := ‹_›; omega

private theorem toUTF8_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have h1 : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
    ext1; exact List.data_toByteArray
  rw [ByteArray.toList.eq_1, h1, byteArray_loop_eq']; simp

private theorem info_pqxdh_eq_fast :
    SignalPqxdh.INFO_PQXDH = u8StrFast "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024" := by
  unfold SignalPqxdh.INFO_PQXDH
  rw [toUTF8_eq_flatMap]
  rfl

private theorem modelPrims_eq_fast' (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    modelPrims X W = modelPrimsFast X W := by
  have hkdf_eq : ∀ P : SignalPqxdh.Primitives, SignalPqxdh.hkdfDerive96Ref P = fun sec =>
      SignalPqxdh.hkdfExpand96Ref P (SignalPqxdh.hkdfExtractRef P none sec)
        (u8StrFast "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024") := by
    intro P; funext sec
    simp only [SignalPqxdh.hkdfDerive96Ref, info_pqxdh_eq_fast]
  unfold modelPrims modelPrimsFast; dsimp only; rw [hkdf_eq]

@[expose] def initiateStateFast (W : PEParams) (P : CryptoGames.Party) (me : LocalIdentity)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    Option (RecordExtras × GhostState HwBytes) :=
  (initiateCoreFast dummyX W me b t).map fun ((ekAPk, kemCt), st) =>
    (initiatorRecordExtras me b ⟨u8Vec 32 ekAPk⟩ (u8Vec 1568 kemCt),
     ⟨P, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩)

theorem initiateState_eq_fast (W : PEParams) (P : CryptoGames.Party) (me : LocalIdentity)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    initiateState dummyX W P me b t = initiateStateFast W P me b t := by
  unfold initiateState initiateStateFast initiateCoreFast
  dsimp only
  rw [modelPrims_eq_fast']
  cases SignalPqxdh.Model.initiateKeys (modelPrimsFast dummyX W) (initiateInput W me b t) with
  | none => rfl
  | some p =>
    rcases p with ⟨dk, hdr⟩
    dsimp only
    cases initializeInitiatorSession W.C (pqxdhSpqrSession W) _ _ _ _ _ _ _ <;> rfl

/-! ## Decidable Equality Reflection for `RecordExtras × GhostState` -/

private theorem eq_of_listEqBool {α : Type} {f : α → α → Bool}
    (hf : ∀ a b, f a b = true → a = b) :
    ∀ {l1 l2 : List α}, CompHooks0Guard.listEqBool f l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: t1, b :: t2, h => by
    dsimp only [CompHooks0Guard.listEqBool] at h
    obtain ⟨hab, htl⟩ := (Bool.and_eq_true _ _).mp h
    rw [hf a b hab, eq_of_listEqBool hf htl]

private theorem eq_of_sessionStateEqBool' {s₁ s₂ : SessionState HwBytes}
    (h : sessionStateEqBool s₁ s₂ = true) : s₁ = s₂ := by
  rcases s₁ with ⟨sv1, li1, ri1, rk1, pc1, sc1, rc1, ppk1, pq1⟩
  rcases s₂ with ⟨sv2, li2, ri2, rk2, pc2, sc2, rc2, ppk2, pq2⟩
  dsimp only [sessionStateEqBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hsv, hli⟩, hri⟩, hrk⟩, hpc⟩, hsc⟩, hrc⟩, hppk⟩, hpq⟩
  have hli' : li1 = li2 := by
    rcases li1 with ⟨⟨v1⟩⟩; rcases li2 with ⟨⟨v2⟩⟩
    dsimp only [CompHooks0Guard.idKeyEqBool, CompHooks0Guard.pubKeyEqBool] at hli
    exact congrArg (IdentityKey.mk ∘ PublicKey.mk) (List.Vector.eq _ _ (beq_iff_eq.mp hli))
  have hri' : ri1 = ri2 := by
    cases ri1 <;> cases ri2 <;> try cases hri
    · rfl
    · rename_i a b; rcases a with ⟨⟨v1⟩⟩; rcases b with ⟨⟨v2⟩⟩
      dsimp only [optEqBool, CompHooks0Guard.idKeyEqBool, CompHooks0Guard.pubKeyEqBool] at hri
      exact congrArg (some ∘ IdentityKey.mk ∘ PublicKey.mk) (List.Vector.eq _ _ (beq_iff_eq.mp hri))
  have hsc' : sc1 = sc2 := by
    cases sc1 <;> cases sc2 <;> try cases hsc
    · rfl
    · rename_i a b
      rcases a with ⟨⟨⟨vp1⟩, ⟨vs1⟩⟩, ⟨ck1, ci1⟩⟩
      rcases b with ⟨⟨⟨vp2⟩, ⟨vs2⟩⟩, ⟨ck2, ci2⟩⟩
      dsimp only [optEqBool, CompHooks0Guard.senderChainEqBool, CompHooks0Guard.keyPairEqBool,
        CompHooks0Guard.pubKeyEqBool, CompHooks0Guard.privKeyEqBool,
        CompHooks0Guard.chainKeyEqBool] at hsc
      simp only [Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨⟨hp, hs⟩, hck, hci⟩
      rw [List.Vector.eq _ _ hp, List.Vector.eq _ _ hs, hck, hci]
  have hrc' : rc1 = rc2 := by
    refine eq_of_listEqBool (fun c1 c2 hc => ?_) hrc
    rcases c1 with ⟨⟨sr1⟩, ck1, mk1⟩; rcases c2 with ⟨⟨sr2⟩, ck2, mk2⟩
    dsimp only [CompHooks0Guard.recvChainEqBool, CompHooks0Guard.pubKeyEqBool] at hc
    obtain ⟨⟨hsr, hck⟩, hmk⟩ := (Bool.and_eq_true _ _).mp hc |>.imp_left (Bool.and_eq_true _ _).mp
    have hsr' : sr1 = sr2 := List.Vector.eq _ _ (beq_iff_eq.mp hsr)
    have hck' : ck1 = ck2 := by
      cases ck1 <;> cases ck2 <;> try cases hck
      · rfl
      · rename_i k1 k2; rcases k1 with ⟨v1, i1⟩; rcases k2 with ⟨v2, i2⟩
        dsimp only [optEqBool, CompHooks0Guard.chainKeyEqBool] at hck
        obtain ⟨hv, hi⟩ := (Bool.and_eq_true _ _).mp hck
        rw [beq_iff_eq.mp hv, beq_iff_eq.mp hi]
    have hmk' : mk1 = mk2 := eq_of_listEqBool (fun g1 g2 h12 => by
      rcases g1 with ⟨sd1, ct1⟩; rcases g2 with ⟨sd2, ct2⟩
      dsimp only [CompHooks0Guard.msgKeyGenEqBool] at h12
      obtain ⟨hsd, hct⟩ := (Bool.and_eq_true _ _).mp h12
      rw [beq_iff_eq.mp hsd, beq_iff_eq.mp hct]) hmk
    rw [hsr', hck', hmk']
  subst hsv hli' hri' hrk hpc hsc' hrc' hppk hpq
  rfl

@[expose] def recordExtrasEqBool (a b : RecordExtras) : Bool :=
  (a.pending.preKeyId == b.pending.preKeyId) &&
  (a.pending.signedPreKeyId == b.pending.signedPreKeyId) &&
  (a.pending.baseKey.bytes.toList == b.pending.baseKey.bytes.toList) &&
  (a.pending.timestamp == b.pending.timestamp) &&
  optEqBool (fun k1 k2 => (k1.preKeyId == k2.preKeyId) && (k1.ciphertext == k2.ciphertext))
    a.kyber b.kyber &&
  (a.remoteRegistrationId == b.remoteRegistrationId) &&
  (a.localRegistrationId == b.localRegistrationId) &&
  (a.aliceBaseKey == b.aliceBaseKey)

private theorem eq_of_recordExtrasEqBool {a b : RecordExtras}
    (h : recordExtrasEqBool a b = true) : a = b := by
  rcases a with ⟨⟨pk1, sp1, ⟨bk1⟩, ts1⟩, ky1, rr1, lr1, ab1⟩
  rcases b with ⟨⟨pk2, sp2, ⟨bk2⟩, ts2⟩, ky2, rr2, lr2, ab2⟩
  dsimp only [recordExtrasEqBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hpk, hsp⟩, hbk⟩, hts⟩, hky⟩, hrr⟩, hlr⟩, hab⟩
  have hky' : ky1 = ky2 := by
    cases ky1 <;> cases ky2 <;> try cases hky
    · rfl
    · rename_i k1 k2; rcases k1 with ⟨i1, c1⟩; rcases k2 with ⟨i2, c2⟩
      dsimp only [optEqBool] at hky
      rcases (Bool.and_eq_true _ _).mp hky with ⟨hi, hc⟩
      rw [beq_iff_eq.mp hi, beq_iff_eq.mp hc]
  rw [hpk, hsp, List.Vector.eq _ _ hbk, hts, hky', hrr, hlr, hab]

@[expose] def ghostStateEqBool (a b : GhostState HwBytes) : Bool :=
  (a.party == b.party) && sessionStateEqBool a.session b.session &&
  (a.epoch == b.epoch) && (a.chainEpochs == b.chainEpochs)

private theorem eq_of_ghostStateEqBool {a b : GhostState HwBytes}
    (h : ghostStateEqBool a b = true) : a = b := by
  rcases a with ⟨p1, s1, e1, ce1⟩
  rcases b with ⟨p2, s2, e2, ce2⟩
  dsimp only [ghostStateEqBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, eq_of_sessionStateEqBool' h.1.1.2, h.1.2, h.2]

@[expose] def sessionPairOptEqBool :
    Option (RecordExtras × GhostState HwBytes) → Option (RecordExtras × GhostState HwBytes) → Bool :=
  optEqBool (prodEqBool recordExtrasEqBool ghostStateEqBool)

theorem eq_of_sessionPairOptEqBool {a b : Option (RecordExtras × GhostState HwBytes)}
    (h : sessionPairOptEqBool a b = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rfl
  · rename_i p1 p2; rcases p1 with ⟨x1, g1⟩; rcases p2 with ⟨x2, g2⟩
    dsimp only [sessionPairOptEqBool, optEqBool, prodEqBool] at h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hx, hg⟩
    rw [eq_of_recordExtrasEqBool hx, eq_of_ghostStateEqBool hg]

/-! ## Concrete `ReachablePqxdhSession realP0` Builder -/

theorem reachReal_of_init {stInit st₀ : PqParty} {b₀ : PreKeyBundleFields}
    {t₀ : List.Vector (BitVec 8) initiateTapeLen} {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    (hInitEq : checkInitEqReal stInit b₀ t₀ = true)
    (hsess : st₀.session = some (x₀, g₀))
    (hMe : st₀.me = stInit.me)
    (hStep : sessionPairOptEqBool (initiateStateFast compP0 stInit.party stInit.me b₀ t₀)
      st₀.session = true) :
    ∃ gR, ReachablePqxdhSession realP0 st₀.me x₀ gR ∧ gR.party = g₀.party ∧ gR.session = g₀.session := by
  have hComp : initiateState dummyX compP0 stInit.party stInit.me b₀ t₀ = some (x₀, g₀) := by
    rw [initiateState_eq_fast]
    exact (eq_of_sessionPairOptEqBool hStep).trans hsess
  have hReal : initiateState dummyX realP0 stInit.party stInit.me b₀ t₀ = some (x₀, g₀) :=
    (initiateState_eq_of_checkInitEqAt realP0_eq_hybrid hInitEq).symm.trans hComp
  exact ⟨g₀, hMe ▸ ReachablePqxdhSession.initiate dummyX stInit.party stInit.me b₀ t₀ x₀ g₀ hReal,
    rfl, rfl⟩

/-! ## Setup-Key Membership Transfer and `encodeDir compP0 st = encodeDir realP0 st` -/

@[expose] def checkSecretInTable (sk : List.Vector (BitVec 8) 32) : Bool :=
  (compSecretIdx (CryptoGames.Ratchet.clampScalar sk).toList).isSome

@[expose] def checkPartyKeysInTable (st₀ : PqParty) : Bool :=
  checkSecretInTable st₀.me.idPriv &&
  st₀.signed.all (fun (_, k) => checkSecretInTable k.priv) &&
  st₀.oneTime.all (fun (_, opt) => match opt with | some sk => checkSecretInTable sk | none => true)

private theorem lookup_eq_some_of_mem_nodup {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β},
      (l.map (·.1)).Nodup → (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, hmem => nomatch hmem
  | (k', v') :: tl, k, v, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · simp [List.lookup]
    · have hne : (k == k') = false := by
        apply beq_eq_false_iff_ne.mpr
        intro heq; subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      simp [List.lookup, hne, lookup_eq_some_of_mem_nodup hnd.2 htl]

private theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => nomatch h
  | (k', v') :: tl, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k')
    · rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [hk] at h; injection h with hv; rw [beq_iff_eq.mp hk, hv]; exact List.mem_cons_self ..

private theorem keyPairOf_eq_of_checkSecretInTable {sk : List.Vector (BitVec 8) 32}
    (h : checkSecretInTable sk = true) :
    keyPairOf compP0.C sk = keyPairOf realP0.C sk := by
  unfold checkSecretInTable at h
  cases hidx : compSecretIdx (CryptoGames.Ratchet.clampScalar sk).toList with
  | none => rw [hidx] at h; cases h
  | some i =>
    unfold keyPairOf
    dsimp only [compP0, realP0, compHooks0, realCliHooks, CryptoGames.RFC7748.x25519PubFromSecretRef]
    congr 2
    apply List.Vector.eq
    exact compLookupPub_eq_x25519Pubkey_of_secretIdx hidx

private theorem encodeDir_eq_real_of_pqPartyEquiv {st st₀ : PqParty}
    (hst : PqPartyEquiv st st₀) (hKeys : checkPartyKeysInTable st₀ = true) :
    encodeDir compP0 st = encodeDir realP0 st := by
  unfold checkPartyKeysInTable at hKeys
  simp only [Bool.and_eq_true, List.all_eq_true] at hKeys
  rcases hKeys with ⟨⟨hMeKey, hSigKeys⟩, hOtKeys⟩
  unfold encodeDir
  have hMeEq : keyPairOf compP0.C st.me.idPriv = keyPairOf realP0.C st.me.idPriv := by
    rw [hst.me_eq]; exact keyPairOf_eq_of_checkSecretInTable hMeKey
  have hSigEq : st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes compP0.C i k)) =
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes realP0.C i k)) := by
    apply List.map_congr_left
    rintro ⟨id, k⟩ hmem
    have hlk : st₀.signed.lookup id = some k :=
      (hst.signed_lookup id).symm.trans (lookup_eq_some_of_mem_nodup hst.signed_nodup.1 hmem)
    have hkp := keyPairOf_eq_of_checkSecretInTable (hSigKeys (id, k) (mem_of_lookup_eq_some hlk))
    simp only [signedRecordBytes, hkp]
  have hOtEq : st.oneTime.map (fun x =>
        (oneTimePreKeyFile x.1, match x.2 with | some sk => oneTimeRecordBytes compP0.C x.1 sk | none => [])) =
      st.oneTime.map (fun x =>
        (oneTimePreKeyFile x.1, match x.2 with | some sk => oneTimeRecordBytes realP0.C x.1 sk | none => [])) := by
    apply List.map_congr_left
    rintro ⟨id, opt⟩ hmem
    cases opt with
    | none => rfl
    | some sk =>
      have hlk : st₀.oneTime.lookup id = some (some sk) :=
        (hst.oneTime_lookup id).symm.trans (lookup_eq_some_of_mem_nodup hst.oneTime_nodup.1 hmem)
      have hkp := keyPairOf_eq_of_checkSecretInTable (hOtKeys (id, some sk) (mem_of_lookup_eq_some hlk))
      simp only [oneTimeRecordBytes, hkp]
  rw [hMeEq]
  exact congrArg₂ List.append
    (congrArg₂ List.append
      (congrArg₂ List.append (congrArg₂ List.append rfl hSigEq) hOtEq)
      rfl)
    rfl

private theorem filesOf_eq_none_of_forall_ne'' {files : List (String × HwBytes)} {p : String}
    (hreg : RegularFileList files)
    (hne : ∀ f ∈ files, Arm64.normalizePath f.1 ≠ Arm64.normalizePath p) :
    filesOf files p = none := by
  cases hf : filesOf files p with
  | none => rfl
  | some b =>
    obtain ⟨f, hmem, hp, _⟩ := mem_of_filesOf_eq_some hreg hf
    exact False.elim (hne f hmem hp)

private theorem toString_one_local : toString (1 : Nat) = "1" := by
  change Nat.repr 1 = "1"
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]
  rfl

private theorem regularFileList_of_bundleFilesFlat' {files : List (String × HwBytes)}
    (hflat : BundleFilesFlat files) : RegularFileList files := by
  intro f hf
  obtain ⟨⟨name, hnorm⟩, _⟩ := hflat f hf
  refine ⟨by rw [hnorm]; simp, ?_, ?_, ?_⟩
  · have hstdio : stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by
      decide
    rw [hstdio, hnorm]; simp
  · intro d _ h; rw [hnorm] at h; nomatch (List.cons.inj h).2
  · intro pref hp
    rw [hnorm] at hp
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map, List.dropLast, List.mem_singleton] at hp
    exact ⟨"bundle", by decide, hp⟩

private theorem encodeDir_norm_ne_coins_and_bundle'' (P : PEParams) (st : PqParty)
    {f : String × HwBytes} (hf : f ∈ encodeDir P st) :
    Arm64.normalizePath f.1 ≠ ["coins"] ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" := by
  have hdir_ne : ∀ d suf (n : Nat),
      '/' ∉ d.toList → d.isEmpty = false → (d != ".") = true → '/' ∉ suf.toList →
      d ≠ "coins" → d ≠ "bundle" →
      Arm64.normalizePath (d ++ "/" ++ toString n ++ suf) ≠ ["coins"] ∧
      (Arm64.normalizePath (d ++ "/" ++ toString n ++ suf)).head? ≠ some "bundle" := by
    intro d suf n h1 h2 h3 h4 hnc hnb
    have hnorm := normalizePath_dir_nat_suf (d := d) (suf := suf) n h1 h2 h3 h4
    rw [hnorm]
    exact ⟨fun he => hnc (List.cons.inj he).1, fun he => hnb (Option.some.inj he)⟩
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some k => simp only [hp, List.mem_singleton] at h; subst h; dsimp only; cases st.party <;> decide
  · cases hs : st.session with
    | none => simp [hs] at h
    | some xg =>
      simp only [hs, List.mem_singleton] at h; subst h; dsimp only
      cases st.party <;>
        simp only [CryptoVerification.SignalSession.sessionFile, partyAddress,
          CryptoVerification.SignalSession.Address.text, partyAddressName, toString_one_local] <;>
        decide
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    simpa [signedPreKeyFile] using
      hdir_ne "signed-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    simpa [oneTimePreKeyFile] using
      hdir_ne "one-time-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    simpa [oneTimeKyberPreKeyFile] using
      hdir_ne "one-time-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [lastResortKyberPreKeyFile] using
        hdir_ne "last-resort-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [baseKeysFile] using
        hdir_ne "last-resort-kyber-pre-keys" ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem strip_init_filesOf {P : PEParams} {st₀ st : PqParty}
    {b₀ : PreKeyBundleFields} {t₀ : List.Vector (BitVec 8) initiateTapeLen}
    {peer : CryptoVerification.SignalSession.Address}
    {extra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hflat : BundleFilesFlat extra)
    (h : InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqInputs P st (.init peer bundleDir) extra coins stdin)) :
    ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st) p := by
  intro p
  have hregB₀ := regularFileList_bundle_files (publicBundleOf b₀)
  have hreg₀ := (regularFileList_encodeDir P st₀).append hregB₀
  have hreg₁ := (regularFileList_encodeDir P st).append (regularFileList_of_bundleFilesFlat' hflat)
  by_cases hpc : Arm64.normalizePath p = ["coins"]
  · rw [filesOf_eq_none_of_forall_ne'' (regularFileList_encodeDir P st₀)
          (fun _ hf => by rw [hpc]; exact (encodeDir_norm_ne_coins_and_bundle'' P st₀ hf).1),
        filesOf_eq_none_of_forall_ne'' (regularFileList_encodeDir P st)
          (fun _ hf => by rw [hpc]; exact (encodeDir_norm_ne_coins_and_bundle'' P st hf).1)]
  · by_cases hpb : (Arm64.normalizePath p).head? = some "bundle"
    · rw [filesOf_eq_none_of_forall_ne'' (regularFileList_encodeDir P st₀)
            (fun _ hf he => (encodeDir_norm_ne_coins_and_bundle'' P st₀ hf).2 (he ▸ hpb)),
          filesOf_eq_none_of_forall_ne'' (regularFileList_encodeDir P st)
            (fun _ hf he => (encodeDir_norm_ne_coins_and_bundle'' P st hf).2 (he ▸ hpb))]
    · have hp := h.2.2.2 p
      change filesOf (encodeDir P st₀ ++ (publicBundleOf b₀).files bundleDir ++ [(coinsFile, t₀.toList)]) p =
             filesOf (encodeDir P st ++ extra ++ [(coinsFile, coins)]) p at hp
      have hcNone : ∀ c : HwBytes, filesOf [(coinsFile, c)] p = none := fun c =>
        filesOf_eq_none_of_forall_ne'' (regularFileList_coins c) fun f hf he => by
          rw [List.mem_singleton] at hf; subst hf
          exact hpc (he.symm.trans (by decide : Arm64.normalizePath coinsFile = ["coins"]))
      have hb₀None : filesOf ((publicBundleOf b₀).files bundleDir) p = none :=
        filesOf_eq_none_of_forall_ne'' hregB₀ fun f hf he => by
          unfold CryptoVerification.SignalSession.PublicBundle.files at hf
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl) | ho
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · cases hot : (publicBundleOf b₀).oneTime with
            | none => simp [hot] at ho
            | some ik =>
              rcases ik with ⟨_, _⟩; simp only [hot, List.mem_singleton] at ho; subst ho
              exact hpb (he ▸ by dsimp only; decide)
      have hb₁None : filesOf extra p = none :=
        filesOf_eq_none_of_forall_ne'' (regularFileList_of_bundleFilesFlat' hflat) fun f hf he => by
          obtain ⟨⟨name, hnorm⟩, _⟩ := hflat f hf
          exact hpb (he ▸ by rw [hnorm]; rfl)
      rw [filesOf_append_of_regular hreg₀ (regularFileList_coins t₀.toList),
          filesOf_append_of_regular hreg₁ (regularFileList_coins coins),
          hcNone t₀.toList, hcNone coins, Option.none_or, Option.none_or,
          filesOf_append_of_regular (regularFileList_encodeDir P st₀) hregB₀,
          filesOf_append_of_regular (regularFileList_encodeDir P st) (regularFileList_of_bundleFilesFlat' hflat),
          hb₀None, hb₁None, Option.none_or, Option.none_or] at hp
      exact hp

private theorem specDomain_real_of_none {st st₀ : PqParty}
    (hwf : PqxdhPartyInSpecDomain compP0 st)
    (hst : PqPartyEquiv st st₀) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTable st₀ = true) :
    encodeDir compP0 st = encodeDir realP0 st ∧ PqxdhPartyInSpecDomain realP0 st := by
  have henc := encodeDir_eq_real_of_pqPartyEquiv hst hKeys
  have hsNone : st.session = none := by
    have hrel := hst.session_rel; rw [hsess₀] at hrel
    cases hs : st.session with | none => rfl | some _ => rw [hs] at hrel; cases hrel
  refine ⟨henc, ⟨(fun _ _ hs => by nomatch (hsNone.symm.trans hs)), fun f hf => ?_, hwf.2.2⟩⟩
  rw [← henc] at hf
  exact hwf.2.1 f hf

/-! ## Top-Level `RealHooksAgreeOnInput compHooks0` Theorems -/

theorem dirsAgreeOnInput_of_pqInitInputs {i : Inputs} {st₀ : PqParty}
    {b₀ : PreKeyBundleFields} {t₀ : List.Vector (BitVec 8) initiateTapeLen}
    (hwf₀ : checkPartyWF compP0 st₀ = true) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTable st₀ = true)
    (heq₀ : InputsEquiv i (pqInitInputs compP0 st₀ b₀ t₀)) :
    DirsAgreeOnInput compP0 realP0 i := by
  intro st cmd extra coins stdin hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "init" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "init" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv _ => have h0 : (some "init" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | init peer d =>
    rcases hcmd with ⟨rfl, hflat⟩
    have hdir := strip_init_filesOf hflat h
    have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hdir p).symm)
    exact specDomain_real_of_none hwf hst hsess₀ hKeys

theorem realHooksAgreeOnInput_of_pqInitInputs {i : Inputs} {st₀ : PqParty}
    {b₀ : PreKeyBundleFields} {t₀ : List.Vector (BitVec 8) initiateTapeLen}
    (hwf₀ : checkPartyWF compP0 st₀ = true) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTable st₀ = true)
    (heq₀ : InputsEquiv i (pqInitInputs compP0 st₀ b₀ t₀))
    (hEvalBool : checkInitEqReal st₀ b₀ t₀ = true) :
    RealHooksAgreeOnInput compHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqInitInputs hwf₀ hsess₀ hKeys heq₀,
   modelAgreesOnInput_of_pqInitInputsAt hwf₀ heq₀
     (initiateState_eq_of_checkInitEqAt realP0_eq_hybrid hEvalBool)⟩

theorem dirsAgreeOnInput_of_pqSendInputs_pending {i : Inputs} {st₀ : PqParty}
    {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hwf₀ : checkPartyWF compP0 st₀ = true)
    (hsess₀ : st₀.session = some (x₀, g₀))
    (hppk₀ : g₀.session.pendingPreKey = true)
    (hKeys : checkPartyKeysInTable st₀ = true)
    (hReach₀ : ∃ gR, ReachablePqxdhSession realP0 st₀.me x₀ gR ∧
      gR.party = g₀.party ∧ gR.session = g₀.session)
    (heq₀ : InputsEquiv i (pqSendInputs compP0 st₀ m₀ r₀)) :
    DirsAgreeOnInput compP0 realP0 i := by
  intro st cmd extra coins stdin hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | recv _ => have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | send peer =>
    subst hcmd
    have hdir := (InputsInjAux.strip_coins_filesOf compP0 st₀ st r₀.toList coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hdir p).symm)
    have henc := encodeDir_eq_real_of_pqPartyEquiv hst hKeys
    refine ⟨henc, ⟨?_, fun f hf => by rw [← henc] at hf; exact hwf.2.1 f hf, hwf.2.2⟩⟩
    intro x g hs
    have hrel := hst.session_rel; rw [hs, hsess₀] at hrel
    cases hrel with
    | some hse =>
      dsimp only at hse
      have hxEq : x = x₀ :=
        hse.pending_eq ((congrArg SessionState.pendingPreKey hse.session_eq).trans hppk₀)
      obtain ⟨gR, hR, hpR, hsR⟩ := hReach₀
      exact ⟨⟨gR, (by rw [hst.me_eq, hxEq]; exact hR), hpR.trans hse.party_eq.symm,
          hsR.trans hse.session_eq.symm⟩,
        (hwf.1 x g hs).2⟩

theorem realHooksAgreeOnInput_of_pqSendInputs_pending {i : Inputs} {st₀ : PqParty}
    {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hwf₀ : checkPartyWF compP0 st₀ = true)
    (hsess₀ : st₀.session = some (x₀, g₀))
    (hppk₀ : g₀.session.pendingPreKey = true)
    (hKeys : checkPartyKeysInTable st₀ = true)
    (hReach₀ : ∃ gR, ReachablePqxdhSession realP0 st₀.me x₀ gR ∧
      gR.party = g₀.party ∧ gR.session = g₀.session)
    (heq₀ : InputsEquiv i (pqSendInputs compP0 st₀ m₀ r₀))
    (hEvalBool : checkSendEqReal st₀ m₀ r₀ = true) :
    RealHooksAgreeOnInput compHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_pending hwf₀ hsess₀ hppk₀ hKeys hReach₀ heq₀,
   modelAgreesOnInput_of_pqSendInputsAt hwf₀ (by simp [hsess₀]) heq₀
     (sendMap_eq_of_checkSendEqAt realP0_eq_hybrid hEvalBool)⟩

theorem dirsAgreeOnInput_of_pqRecvPrekey_none {i : Inputs} {st₀ : PqParty}
    {body₀ : HwBytes} {rc₀ : BitVec 256}
    (hwf₀ : checkPartyWF compP0 st₀ = true) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTable st₀ = true)
    (heq₀ : InputsEquiv i (pqRecvInputs compP0 st₀ (wirePrekey :: body₀) rc₀)) :
    DirsAgreeOnInput compP0 realP0 i := by
  intro st cmd extra coins stdin hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "recv" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "recv" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv peer =>
    subst hcmd
    have hdir := (InputsInjAux.strip_coins_filesOf compP0 st₀ st (keyToBytes32 rc₀) coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hdir p).symm)
    exact specDomain_real_of_none hwf hst hsess₀ hKeys

theorem realHooksAgreeOnInput_of_pqRecvPrekey_none {i : Inputs} {st₀ : PqParty}
    {body₀ : HwBytes} {m₀ : PreKeyMessageFields} {rc₀ : BitVec 256}
    (hwf₀ : checkPartyWF compP0 st₀ = true) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTable st₀ = true)
    (heq₀ : InputsEquiv i (pqRecvInputs compP0 st₀ (wirePrekey :: body₀) rc₀))
    (hm₀ : preKeyOfBody? body₀ = some m₀)
    (hEvalBool : checkRecvPrekeyEqReal st₀ m₀ rc₀ = true) :
    RealHooksAgreeOnInput compHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvPrekey_none hwf₀ hsess₀ hKeys heq₀,
   modelAgreesOnInput_of_pqRecvPrekey_noneAt hwf₀ hsess₀ heq₀ hm₀
     (recvMap_eq_of_checkRecvPrekeyEqAt realP0_eq_hybrid st₀.party st₀.me rfl rfl hEvalBool)⟩

end

end Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard
