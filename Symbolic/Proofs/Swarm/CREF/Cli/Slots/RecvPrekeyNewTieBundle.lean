/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewWire -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecord.DRBound -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewParams -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBinPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Cli.AddressParamsDefs
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Refinement.X25519Covered
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewContract
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewDecrypt
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewInv
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTie
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieCrypto
import Symbolic.Proofs.Swarm.CREF.Grow.PqInit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# Fresh Pre-Key Receive Accept Bundle

Assembles `HonestIdentity`, base-key freshness, `RecvAcceptContractPure`, `RpkAcceptBin`, and
`AcceptD.AcceptTieD` (`rpkNew_accept_tie_bundle`) for Bob's fresh pre-key `recv` acceptance step.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open CryptoVerification.E2E (acceptInput modelPrims pqxdhSpqrSession)
open DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOf mlkemOf)
open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.SignalSession
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (StateAndMessage)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.Cli
open LibsignalBinary.UntrustedSpecs.Cli
  (addrOfParty pqxdhSessionParamsFor recvPrekeyStateFor ReachablePqxdhSessionFor
   encodeDirFor PqxdhPartyInSpecDomainFor serializedAddressesFor
   pqxdhPartyInSpecDomainFor_partyAddress_iff)

theorem theirId_eq_of_idPub_toList {interp : ExternInterpretation} {r : ProtocolSetup}
    {m : PreKeyMessageFields} (h : m.idPub.toList = pubBytes interp (secretBytes r 0)) :
    (⟨⟨m.idPub⟩⟩ : IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 0)).getD i.val 0#8)⟩⟩ := by
  congr 2; exact vector32_eq_ofFn_getD h

theorem version_eq_four_of_st0_eq {v : BitVec 8} (hv4 : (4#32 : BitVec 32).toNat = v.toNat) :
    v = 4#8 :=
  BitVec.eq_of_toNat_eq hv4.symm

/-- Minimal `PqParty` carrying `stB`'s identity and `session := some (x, g)` with empty key stores,
discharging `PqxdhPartyInSpecDomain` without bounding the post-accept `.base-keys` store. -/
@[expose] def minSessionParty (stB : PqParty) (x : RecordExtras) (g : GhostState HwBytes) :
    PqParty :=
  { party := stB.party, me := stB.me, peerId := none, session := some (x, g),
    signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }

private theorem reachPqWithAddrs_of_reachPqFor {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (hr : ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.UntrustedSpecs.SignalSession.ReachablePqxdhSessionWithAddrs
      W (serializedAddressesFor CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (serializedAddressesFor CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA)
      me x g := by
  induction hr with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

theorem wfPqFor_minSessionParty
    {W : PEParams} {aA aB : Address} {stB : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    (hwfB : PqxdhPartyInSpecDomainFor W aA aB stB)
    (hrpq : ReachablePqxdhSessionFor W aA aB stB.me x g)
    (hparty : g.party = stB.party)
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31) :
    PqxdhPartyInSpecDomainFor W aA aB (minSessionParty stB x g) := by
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x' g' hs; simp only [minSessionParty, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩; exact ⟨⟨g, hrpq, rfl, rfl⟩, hparty, hrec_lt⟩
  · intro f hf
    change f ∈ [(addressFile, CryptoVerification.SignalSession.textBytes (addrOfParty aA aB stB.party).text),
      (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C stB.me.idPriv).publicKey.bytes, stB.me.idPriv.toList⟩),
      (registrationIdFile, CryptoVerification.SignalSession.le32 stB.me.regId),
      (sessionFile (addrOfParty aA aB stB.party.other), encodeRecordUnderExtras (fun _ => x) g)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hwfB.2.1 _ (by unfold encodeDirFor; simp)
    · exact hwfB.2.1 _ (by unfold encodeDirFor; simp)
    · exact hwfB.2.1 _ (by unfold encodeDirFor; simp)
    · exact ⟨hrec_lt, fun _ =>
        LibsignalBinary.UntrustedSpecs.SignalSession.reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
          (reachPqWithAddrs_of_reachPqFor hrpq)⟩

theorem encodeRecordX_lt_2_31_of_pqRatchetState_le_for
    {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (hrpq : ReachablePqxdhSessionFor W aA aB me x g) (_hppk : g.session.pendingPreKey = false)
    (_hpq : g.session.pqRatchetState.length ≤ 2 ^ 20) :
    (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 := by
  have h := LibsignalBinary.UntrustedSpecs.SignalSession.reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
    (reachPqWithAddrs_of_reachPqFor hrpq)
  unfold fileCapBytes at h; omega

theorem spqrInitOf_b2a_ooo_and_len_le (interp : ExternInterpretation) {k : HwBytes}
    (hk : k.length = 32) :
    Grow.SpqrOooBounded (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp k [1#8]) ∧
    (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp k [1#8]).length ≤ 1208 := by
  refine ⟨(RpkCli.spqrOooBounded_spqrInitOf_b2a interp k (by omega)).1, ?_⟩
  rw [Symbolic.Swarm.CREF.Grow.spqrInitOf_b2a_eq_is1StateRaw]
  have h1 := CryptoVerification.SpqrV1.Top.StateSize.SymP3.encodeState_length_le_rawPqState
    (is1StateRaw (sha256CompressFunction interp) .b2a k)
  have h2 := is1StateRaw_rawPqState_le (sha256CompressFunction interp) .b2a k
  change (CryptoVerification.LibsignalSpqrV1.PqRatchetState.encodeRaw _).length ≤ _ at h1; omega

private theorem rpkNew_bobKdf
    {interp : ExternInterpretation} {P : PEParams} {X : UnreachedPqxdhPrimitives}
    {r : ProtocolSetup} {used : Bool} (hr : ProtocolSetupWF r) (hagree : ModelAgree interp P)
    (hmlkem : mlkemOf interp = P.Q.K)
    (hhmac : hmacFnOf interp = Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha P.C.F)
    {me : LocalIdentity} {m : PreKeyMessageFields} (inner : SignalMessage)
    {k : ResponderPreKeySecrets} {dk : SignalPqxdh.DRKey}
    (hid_me : me.idPriv = bytesToVec 32 (secretBytes r 1))
    (hid_pub : m.idPub.toList = pubBytes interp (secretBytes r 0))
    (hk_post : BobKeysForPost r used m k)
    (hacc : SignalPqxdh.Model.acceptKeys (modelPrims X P) (acceptInput P me k m) = some dk) :
    let pf := rpkNew_preKeyFieldsOf m inner
    let kdf := TR.pqxdhKdfBytes (sha256CompressFunction interp) (TR.pqxdhIkmBytes
      (TR.dhAgreeBytes interp (secretBytes r 2) (pubBytes interp (secretBytes r 0)))
      (TR.dhAgreeBytes interp (secretBytes r 1) (TR.ekBytes pf))
      (TR.dhAgreeBytes interp (secretBytes r 2) (TR.ekBytes pf))
      (pf.preKeyId.map (fun _ => TR.dhAgreeBytes interp (secretBytes r 6) (TR.ekBytes pf)))
      ((kyberDecapsBytes interp r m.kyberCt.toList).getD []))
    ofU8 dk.rootKey = kdf.1 ∧ ofU8 dk.chainKey = kdf.2.1 ∧
    (pqxdhSpqrSession P).init .b2a (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)) =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp kdf.2.2 [1#8] ∧
    kdf.2.2.length = 32 := by
  intro pf kdf
  have hsk1 := (secretBytes_length_bob hr).2.1
  have hsk2 := secretBytes_2_length hr
  have hopk_in : (pf.preKeyId = none ∧ (acceptInput P me k m).hdr.opkId? = none ∧
      (acceptInput P me k m).opkBSk? = none) ∨
      ∃ id1 id2 opkSk, pf.preKeyId = some id1 ∧ (acceptInput P me k m).hdr.opkId? = some id2 ∧
        (acceptInput P me k m).opkBSk? = some opkSk ∧
        ofU8 ((modelPrims X P).x25519 opkSk (acceptInput P me k m).hdr.ekAPk) =
          TR.dhAgreeBytes interp (secretBytes r 6) (TR.ekBytes pf) := by
    rcases hk_post.opk_cases with ⟨hm_none, hk_none⟩ | ⟨hyes, _, hm_some, hk_some⟩
    · exact .inl ⟨hm_none, by simp [acceptInput, hm_none], by simp [acceptInput, hk_none, hm_none]⟩
    · refine .inr ⟨r.opkId, CryptoVerification.E2E.u32 r.opkId,
        vecU8 (keyPairOf P.C (bytesToVec 32 (secretBytes r 6))).privateKey.bytes, hm_some,
        by simp [acceptInput, hm_some], by simp [acceptInput, hk_some, hm_some], ?_⟩
      dsimp only [acceptInput]
      rw [x25519_modelPrims_keyPairOf_bytesToVec hagree X (secretBytes_6_length hr hyes) m.baseKey,
        ← ekBytes_preKeyFieldsOf m inner]
  obtain ⟨hrk_eq, hck_eq, hpqr_eq, _, _, hpqr_len⟩ := rpkNew_acceptKeys_eq_pqxdhKdfBytes hagree
    (by dsimp only [acceptInput]; rw [hk_post.k_spkPriv_eq,
      x25519_modelPrims_keyPairOf_bytesToVec hagree X hsk2 m.idPub, hid_pub])
    (by dsimp only [acceptInput]; rw [hid_me,
      x25519_modelPrims_keyPairOf_bytesToVec hagree X hsk1 m.baseKey, ← ekBytes_preKeyFieldsOf m inner])
    (by dsimp only [acceptInput]; rw [hk_post.k_spkPriv_eq,
      x25519_modelPrims_keyPairOf_bytesToVec hagree X hsk2 m.baseKey, ← ekBytes_preKeyFieldsOf m inner])
    hopk_in
    (by dsimp only [acceptInput]; rw [hk_post.k_kpkSec_eq]
        exact kemDecaps_modelPrims_bob_bytesToVec hagree hr X m.kyberCt) hacc
  have hpq_init := spqrPq_init_b2a_eq_spqrInitOf hagree hmlkem hhmac hpqr_len
  conv at hpq_init => lhs; rw [← hpqr_eq]
  exact ⟨hrk_eq, hck_eq, hpq_init, hpqr_len⟩

private theorem rpkNew_accept_recTie
    {P : PEParams} {aA aB : Address} {r : ProtocolSetup} {stB' : PqParty} {me : LocalIdentity}
    {m : PreKeyMessageFields} {inner : SignalMessage} {st' : SessionState HwBytes}
    {x : RecordExtras} {g : GhostState HwBytes} {pt : HwBytes}
    (hwf_st' : PqxdhPartyInSpecDomainFor P aA aB stB')
    (hsess' : stB'.session = some (x, g)) (hx : x = responderRecordExtras me m)
    (hregB : me.regId = r.regIdB) (hg : g = ⟨.B, st', 1, [1]⟩)
    (hppk : st'.pendingPreKey = false)
    (hcl' : ∀ sc, st'.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes) :
    let pf := rpkNew_preKeyFieldsOf m inner
    let sm : StateAndMessage :=
      ⟨encodeRecordUnderExtras (fun _ => x) g, preKeyStoreEventsBytes m ++ pt⟩
    AcceptRecTie r pf (pf.baseKey.take 33) st' sm ∧ RpkAcceptBin pf sm ∧
    sm.state.length < 2 ^ 64 ∧ (sm.message[opkRemovedIdx]?).any (· != 0#8) = pf.preKeyId.isSome := by
  intro pf sm
  have hppk_g : g.session.pendingPreKey = false := by rw [hg]; exact hppk
  obtain ⟨hscopeP, hbin, hlen31, henc_eq, _⟩ := rpkNew_record_facts_of_wfPqFor hwf_st' hsess' hppk_g
  have hbase_take : pf.baseKey.take 33 = djbKey m.baseKey :=
    List.take_of_length_le (by simp [pf, rpkNew_preKeyFieldsOf, djbKey])
  have hpq_eq : pqSession x g = bobNewSession st' (pf.baseKey.take 33) m.regId r.regIdB := by
    have h1 := pqSession_pendingPreKey_of_false x g hppk_g
    have h2 := pqSession_pendingKyberPreKey_of_false x g hppk_g
    unfold bobNewSession; cases hpq : pqSession x g
    rw [hpq] at h1 h2; dsimp only at h1 h2; subst h1 h2
    have hstate : (pqSession x g).state = st' := by rw [hg]; rfl
    have habk : (pqSession x g).aliceBaseKey = pf.baseKey.take 33 := by
      rw [pqSession_aliceBaseKey, hx, hbase_take]; rfl
    have hrreg : (pqSession x g).remoteRegistrationId = m.regId := by rw [hx]; rfl
    have hlreg : (pqSession x g).localRegistrationId = r.regIdB := by rw [hx, ← hregB]; rfl
    rw [hpq] at hstate habk hrreg hlreg; dsimp only at hstate habk hrreg hlreg
    subst hstate habk hrreg hlreg; rfl
  rw [hpq_eq] at hscopeP hbin henc_eq
  refine ⟨⟨rfl, m.regId, hscopeP, hbin, henc_eq⟩,
    ⟨⟨st', m.regId, r.regIdB, hscopeP, hbin, hcl', henc_eq⟩, eventsBytes_append_getElem?_zero m pt,
      by change ((preKeyStoreEventsBytes m ++ pt).drop 9).take 33 = pf.baseKey.take 33
         rw [eventsBytes_append_slice_9_33, hbase_take]⟩,
    by change (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 64; omega,
    eventsBytes_append_getElem?_42 m pt⟩

/-- Derives `HonestIdentity`, base-key freshness, state length bound, `opkRemovedIdx` agreement,
`RecvAcceptContractPure`, `RpkAcceptBin`, and `AcceptD.AcceptTieD` from a model fresh pre-key accept. -/
theorem rpkNew_accept_tie_bundle
    {interp : ExternInterpretation} {P : PEParams} {X : UnreachedPqxdhPrimitives} {r : ProtocolSetup}
    (hr : ProtocolSetupWF r) (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hBridge : RpkModelHookBridge interp P) (hmlkem : mlkemOf interp = P.Q.K)
    (hhmac : hmacFnOf interp = Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha P.C.F)
    {t : CliTurn} {accepted : List HwBytes} {stB st1 : PqParty}
    {m : PreKeyMessageFields} {inner : SignalMessage} {k : ResponderPreKeySecrets}
    {x : RecordExtras} {g : GhostState HwBytes} {coins pt : HwBytes}
    (hwfB : PqxdhPartyInSpecDomain P stB)
    (hB : PqPartyInv interp P r accepted r.bob stB (t.dirs r.bob)) (hcoins : coins.length = 32)
    (hlt : m.inner.length + 2048 < 2 ^ 32)
    (htf : SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner)
    (htrust : stB.trusts ⟨⟨m.idPub⟩⟩ = true) (hk : preKeysNamedBy stB m = some k)
    (hdec : recvPrekeyState X P stB.party stB.me k m (CryptoGames.HKDF.bytesToKey32 coins) =
      some (some (x, g, pt)))
    (hmk : markKyberUsed stB m = some st1) :
    let pf := rpkNew_preKeyFieldsOf m inner
    let sm : StateAndMessage :=
      ⟨encodeRecordUnderExtras (fun _ => x) g, preKeyStoreEventsBytes m ++ pt⟩
    ∃ ct_wire : HwBytes,
      HonestIdentity interp r (wirePrekey :: m.bytes) ∧
      (∀ q, parsePreKeyWire (wirePrekey :: m.bytes) = some q → q.baseKey.take 33 ∉ accepted) ∧
      sm.state.length < 2 ^ 64 ∧
      (sm.message[opkRemovedIdx]?).any (· != 0#8) = pf.preKeyId.isSome ∧
      RecvAcceptContractPure interp r (t.opkUsed r) (wirePrekey :: m.bytes) sm pf coins ct_wire pt ∧
      RpkAcceptBin pf sm ∧
      AcceptD.AcceptTieD interp r pf coins pt sm := by
  intro pf sm
  have hlen64 : m.inner.length < 2 ^ 64 := by omega
  obtain ⟨_, hid_pub, hhon⟩ := pqPartyInv_bob_honestIdentity hr hagree hB hlen64 htrust
  have hk_post := pqPartyInv_bob_keysFor_inv hr.1 hB hk
  have hwfBF := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwfB
  have hpartyB : stB.party = .B := by rw [hB.party_eq]; unfold partyOf; simp [hr.1.symm]
  have hid_me : stB.me.idPriv = bytesToVec 32 (secretBytes r 1) := by
    rw [hB.me_eq]; unfold idSecret ProtocolSetup.ikBSecBytes; simp [hr.1.symm]
  have hreg_me : stB.me.regId = r.regIdB := by rw [hB.me_eq]; unfold regIdOf; simp [hr.1.symm]
  have hfresh := fresh_of_parse_preKeyMsgE hlen64
    (pqPartyInv_bob_markKyberUsed_inv hr.1 hB hk_post.spkId_eq hk_post.kpkId_eq hmk).1
  obtain ⟨inner', dk, st', htf', _, _, hacc, hdec_rec, hx, hg, hrpq⟩ :=
    recvPrekeyStateFor_some_some_inv (aA := partyAddress .A) (aB := partyAddress .B) (hpartyB ▸ hdec)
  cases Except.ok.inj (htf.symm.trans htf')
  have hsk0 := rpkNew_secretBytes_0_length hr
  have hsk1 := (secretBytes_length_bob hr).2.1
  have hsk2 := secretBytes_2_length hr
  obtain ⟨hrk_eq, hck_eq, hpq_init, _⟩ :=
    rpkNew_bobKdf hr hagree hmlkem hhmac inner hid_me hid_pub hk_post hacc
  have hbase := rpkNew_acceptKeys_baseKey_ok_of_idPriv hagree hext hr hid_me
    (preKeyFieldsOf_baseKey_take_33 m inner) hacc
  have hmsg := signalMessage_tryFrom_ok_serialized_and_len htf
  have hour : (⟨(keyPairOf P.C stB.me.idPriv).publicKey⟩ : IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 1)).getD i.val 0#8)⟩⟩ := by
    rw [hid_me]
    exact congrArg IdentityKey.mk (congrArg PublicKey.mk
      (vector32_eq_ofFn_getD (List.cons.inj (ecKey_pubBytes_eq_djbKey_keyPairOf hagree hsk1).symm).2))
  have hspk_priv : (keyPairOf P.C k.spkPriv).privateKey.bytes = List.Vector.ofFn (fun i =>
      (DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)).getD i.val 0#8) := by
    rw [hk_post.k_spkPriv_eq]; exact keyPairOf_bytesToVec_privateKey_eq_ofFn P.C hsk2
  set st0 := initializeRecipientSession (pqxdhSpqrSession P)
    ⟨(keyPairOf P.C stB.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩ (keyPairOf P.C k.spkPriv)
    (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
    (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
    (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
  have hv_st0 : st0.version = 4#32 := rfl
  obtain ⟨hinv0, hsc0⟩ := acceptSt0ModelInvs_of_initializeRecipientSession (pqxdhSpqrSession P)
    (rk0 := ofU8 dk.rootKey) (ck0 := ofU8 dk.chainKey) (pqr0 := ofU8 dk.pqrKey)
    rfl m.kyberCt.2 hbase hmsg (theirId_eq_of_idPub_toList hid_pub) hour hspk_priv
    ⟨hrk_eq, hck_eq, hpq_init⟩
  obtain ⟨hver0_eq, hdecW, hdec_empty⟩ := tryDecryptFromRecord_ok_to_emptyAsNone hext hBridge hdec_rec
  obtain ⟨hppk, hcl', hctr_le, hpq_ne, hbase', hlow, hmsg', ct_wire, hct', hct_len', hmac_all,
    hdec_all⟩ := bobSaltSeed_keys_of_st0Invs hext hsk2 hinv0 hdecW
  have hrec_lt31 : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 := by
    have h := LibsignalBinary.UntrustedSpecs.SignalSession.reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
      (reachPqWithAddrs_of_reachPqFor hrpq)
    unfold fileCapBytes at h; omega
  have hwf_min := wfPqFor_minSessionParty hwfBF hrpq (by rw [hg, hpartyB]) hrec_lt31
  obtain ⟨hrecTie, hBin, hst_lt64, hopk_rem⟩ :=
    rpkNew_accept_recTie hwf_min rfl hx hreg_me hg hppk hcl'
  refine ⟨ct_wire, hhon, hfresh, hst_lt64, hopk_rem,
    { parse := parsePreKeyWire_preKeyMsgE_ok m inner hlen64 htf
      outer_ver := rfl, spkId_eq := hk_post.spkId_eq, kpkId_eq := congrArg some hk_post.kpkId_eq
      kyber_ct := hct', ct_len := hct_len', d_len := hcoins
      opk_ok := opk_ok_of_bobKeysForPost inner hk_post
      opk_removed := fun hq => by rw [hopk_rem, hq, Bool.or_true]
      counter_le := hctr_le, pqRatchet_ne_nil := hpq_ne
      version := version_eq_four_of_st0_eq (by rw [← hv_st0]; exact hver0_eq)
      baseKey_ok := hbase', ratchetKey_ok := hlow
      mac_eq := fun S hS => verifyMac_true_imp_bobExpectedMacBytes
        (pubBytes_length_of_modelAgree hagree hsk0) (pubBytes_length_of_modelAgree hagree hsk1)
        hmsg'.1 (hmac_all S hS)
      dec_eq := hdec_all },
    hBin,
    ⟨st0, st', (pqxdhSessionParamsFor P (partyAddress .A) (partyAddress .B)).expectedAddrs .B,
      hrecTie, hinv0, hsc0, by rw [coinsOf_eq_bytesToKey32 hcoins]; exact hdec_empty⟩⟩

end Symbolic.Swarm.CREF.Cli.Slots
