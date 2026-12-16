/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPure -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
import Symbolic.Proofs.Swarm.CREF.SendWire.GhostInvariance
import Symbolic.Proofs.Swarm.CREF.SendWire.RecvSimV3SendPure
import Symbolic.Proofs.Swarm.CREF.SendWire.StateInv
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer
import Symbolic.Proofs.Swarm.TRREF.EncodeRecordPqInj
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg

/-!
# Pending-PreKey `SendWire` Record Canonicality and `COooAll` Preservation

Defines `PendingWireRecCanon` and proves `recordCanonical_of_sendPending_step`,
`PreKeySignalMessage` protobuf correspondence, `sentBody` agreement, and `COooAll` preservation
(`sndP_ret_cOooAll`) for returning pending-prekey sends.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.SndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.SendWire
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.Pure (slots_RecordCanonical_Q slots_NonEmptyV1Q slots_RecordInScopeP
  slots_RecordScopeP)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (pureEvalSendWire pureEvalSendWire_some_inv
  spqrModelOf_send_growth_pure)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Refinement (FieldItem EncodingVariation WireFields trWireBytes encodeWith
  paddedVarint FieldWF WireTypeOk HonestWF lastWithTag knownValue? tryFrom_encodeWith)
open DY.Libsignal.Composed.Refinement.Cli (prostUint32Field_eq_encodeUint32Field
  prostBytesField_eq_encodeBytesField)
open DY.TrWire (canonicalVariation)
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E.Record (encodeRecord encSession lenField)
open CryptoVerification.LibsignalProtoCodec
open Proofs.libsignal.SR (interpW)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

@[expose] def PendingWireRecCanon (bs : HwBytes) : Prop :=
  ∃ sess : Session (List (BitVec 8)),
    slots_RecordCanonical_Q slots_NonEmptyV1Q bs sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome = true ∧ bs.length < 2 ^ 62

theorem sndW_encSession_length_le_encodeRecord (s) :
    (encSession s).length ≤ (encodeRecord ⟨some s⟩).length := by
  unfold encodeRecord CryptoVerification.E2E.Record.msgField lenField
  simp only [Option.map_some, List.length_append]; omega

theorem recordCanonical_of_sendPending_step
    {recBytes smState : HwBytes} {sess : Session (List (BitVec 8))} {sc : SenderChain}
    {nextCk : CryptoGames.LibsignalSession.ChainKey} {newPqState : HwBytes}
    (hrc : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess)
    (hscope1 : slots_RecordInScopeP ⟨some sess⟩)
    (_hscope2 : slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩)
    (hsc : sess.state.senderChain = some sc) (hwc : PendingWireRecCanon smState)
    (hstate_eq : smState = encodeRecord ⟨some { sess with state := { sess.state with
      senderChain := some { sc with chainKey := nextCk }, pqRatchetState := newPqState } }⟩) :
    let sess' : Session (List (BitVec 8)) :=
      { sess with state := { sess.state with
        senderChain := some { sc with chainKey := nextCk }, pqRatchetState := newPqState } };
    slots_RecordCanonical_Q slots_NonEmptyV1Q smState sess' ∧
      slots_RecordInScopeP ⟨some sess'⟩ ∧ slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess'⟩ := by
  intro sess'
  obtain ⟨sess₁, hrc₁, _, hq₁, _, h62₁⟩ := hwc
  have hpq_eq : sess₁.state.pqRatchetState = newPqState :=
    Symbolic.Swarm.TRREF.EncodeRecordPqInj.encodeRecord_pq_inj_of_eq hrc₁.1 hstate_eq h62₁
  have hpq_lt : newPqState.length < 2 ^ 32 := hpq_eq ▸ hq₁ sess₁ rfl
  have hscope1' : slots_RecordInScopeP ⟨some sess'⟩ := fun _ hs => by cases hs; exact hscope1 sess rfl
  have hscope2' : slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess'⟩ := fun _ hs => by
    cases hs; exact hpq_lt
  obtain ⟨_, hs₀, hss₀⟩ := hrc.2.1.2; cases hs₀
  obtain ⟨hwf, hrc_len, hrc_mk, halice, hkyber, _, _⟩ := hrc.2.2
  exact ⟨⟨hstate_eq, ⟨⟨hscope1', hscope2', fun _ hs => by
      cases hs; have hrep := hrc.2.1.1.2.2 sess rfl
      exact ⟨hrep.1, fun _ hsc₀ => by cases hsc₀; exact hrep.2.1 sc hsc, hrep.2.2.1, hrep.2.2.2⟩⟩,
    ⟨sess', rfl, hss₀⟩⟩,
    ⟨by dsimp [Session.Wf, sess']; exact hwf, hrc_len, hrc_mk, halice, hkyber, hpq_lt,
      Nat.lt_of_le_of_lt (sndW_encSession_length_le_encodeRecord sess') (hstate_eq ▸ h62₁)⟩⟩,
    hscope1', hscope2'⟩

private theorem fieldWF_sndP {t : Nat} {v : DY.TrWire.PbValue} (hv : v.head < 2 ^ 64)
    (ht1 : 1 ≤ t := by decide) (ht6 : t ≤ 6 := by decide)
    (hwt : v.wireType.toNat < 8 := by simp [DY.TrWire.PbValue.wireType]; decide)
    (hw : WireTypeOk t v := by simp [WireTypeOk]) : FieldWF t 0 0 v where
  tag_pos := ht1
  tag_lt := by omega
  key_len := by
    rw [Swarm.Phase0WholeFunctionBridge.paddedVarint_zero_eq_encodeVarint _ (by omega)]
    exact Swarm.Phase0WholeFunctionBridge.encodeVarint_length_le_10 _
  head_lt := hv
  head_len := by
    rw [Swarm.Phase0WholeFunctionBridge.paddedVarint_zero_eq_encodeVarint _ hv]
    exact Swarm.Phase0WholeFunctionBridge.encodeVarint_length_le_10 _
  wireType := hw

private def honestExtras_sndP (addr pq : HwBytes) : List FieldItem :=
  (if pq = [] then [] else [.extra 5 (.bytes pq) 0 0]) ++
    (if addr = [] then [] else [.extra 6 (.bytes addr) 0 0])

private def honestVar_sndP (addr pq : HwBytes) : EncodingVariation :=
  ⟨4, [], 0, 0,
   [.known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0] ++ honestExtras_sndP addr pq⟩

private theorem honestWF_honestVar_sndP (addr pq : HwBytes) (f : WireFields) (hv : f.version = 4)
    (hrk : f.ratchetKey.length = 32) (hc : f.counter < 2 ^ 32) (hpc : f.previousCounter < 2 ^ 32)
    (hct : f.ciphertext.length < 2 ^ 64) (hpq : pq.length < 2 ^ 64) (ha : addr.length < 2 ^ 64) :
    HonestWF (honestVar_sndP addr pq) f := by
  have hlast : ∀ t, t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 →
      lastWithTag t (honestVar_sndP addr pq).fields = some (.known t 0 0) := fun t ht => by
    rcases ht with rfl | rfl | rfl | rfl <;> by_cases h1 : pq = [] <;> by_cases h2 : addr = [] <;>
      simp [lastWithTag, honestVar_sndP, honestExtras_sndP, FieldItem.tag, h1, h2]
  exact ⟨by omega, hrk, hc, hpc, fun it hit => by
      have hk : ∀ it ∈ honestExtras_sndP addr pq,
          it = .extra 5 (.bytes pq) 0 0 ∨ it = .extra 6 (.bytes addr) 0 0 := fun _ h => by
        unfold honestExtras_sndP at h; split at h <;> split at h <;> simp_all
      simp only [honestVar_sndP, List.cons_append, List.mem_cons, List.nil_append] at hit
      rcases hit with rfl | rfl | rfl | rfl | hit
      · exact ⟨_, rfl, fieldWF_sndP (by simp [honestVar_sndP, DY.TrWire.PbValue.head, hrk])⟩
      · exact ⟨_, rfl, fieldWF_sndP (by dsimp [honestVar_sndP, DY.TrWire.PbValue.head]; omega)⟩
      · exact ⟨_, rfl, fieldWF_sndP (by dsimp [honestVar_sndP, DY.TrWire.PbValue.head]; omega)⟩
      · exact ⟨_, rfl, fieldWF_sndP hct⟩
      · rcases hk it hit with rfl | rfl
        · exact fieldWF_sndP hpq
        · exact fieldWF_sndP ha,
    ⟨0, 0, hlast 1 (by omega)⟩, ⟨0, 0, hlast 2 (by omega)⟩,
    .inl ⟨0, 0, hlast 3 (by omega)⟩, ⟨0, 0, hlast 4 (by omega)⟩⟩

theorem preKeySignalMessage_serialized_eq_preKeyWire
    (regId : BitVec 32) (preKeyId : Option (BitVec 32)) (spkId kpkId : BitVec 32)
    (ek ct : HwBytes) (baseKey : PublicKey) (localId : IdentityKey) (ik : HwBytes)
    (msg : SignalMessage) (hbk : baseKey.serialize = ecKey ek)
    (hik : localId.serialize = ik) (hct_lt : (kyberKey ct).length < 2 ^ 64)
    (hmsg_lt : msg.serialized.length < 2 ^ 64) :
    wirePrekeyTag :: (PreKeySignalMessage.new 4#8 regId preKeyId spkId
      (some ⟨kpkId, kyberKey ct⟩) baseKey localId msg).serialized =
      preKeyWire preKeyId spkId kpkId regId ik ek ct msg.serialized := by
  unfold PreKeySignalMessage.new preKeyWire
  dsimp only [Option.map_some, ProtoPreKeySignalMessage.encode]; rw [hbk, hik]
  have hbk_lt : (ecKey ek).length < 2 ^ 64 := by rw [← hbk]; simp [PublicKey.serialize]
  have hik_lt : ik.length < 2 ^ 64 := by rw [← hik]; simp [IdentityKey.serialize, PublicKey.serialize]
  congr 2
  rw [prostUint32Field_eq_encodeUint32Field (by decide),
      prostBytesField_eq_encodeBytesField (by decide) _ (by rintro _ ⟨rfl⟩; exact hbk_lt),
      prostBytesField_eq_encodeBytesField (by decide) _ (by rintro _ ⟨rfl⟩; exact hik_lt),
      prostBytesField_eq_encodeBytesField (by decide) _ (by rintro _ ⟨rfl⟩; exact hmsg_lt),
      prostUint32Field_eq_encodeUint32Field (by decide),
      prostUint32Field_eq_encodeUint32Field (by decide),
      prostUint32Field_eq_encodeUint32Field (by decide),
      prostBytesField_eq_encodeBytesField (by decide) _ (by rintro _ ⟨rfl⟩; exact hct_lt)]
  rfl

theorem sentBody_pending_wire (F : ShaCompress) (regId : BitVec 32)
    (preKeyId : Option (BitVec 32)) (spkId kpkId : BitVec 32) (ct : HwBytes)
    (baseKey : PublicKey) (localId remote : IdentityKey) (macKey)
    (rk : PublicKey) (counter prevCounter : BitVec 32) (ctext pqMsgBytes : HwBytes)
    (hw_lt : (wirePrekeyTag :: (PreKeySignalMessage.new 4#8 regId preKeyId spkId
      (some ⟨kpkId, kyberKey ct⟩) baseKey localId
      (SignalMessage.new F protoSignalCodec 4#8 macKey (some pqHarnessAddrBytes)
        rk counter prevCounter ctext localId remote pqMsgBytes)).serialized).length < 2 ^ 64) :
    ∃ body, (sentBody (wirePrekeyTag :: (PreKeySignalMessage.new 4#8 regId preKeyId spkId
      (some ⟨kpkId, kyberKey ct⟩) baseKey localId
      (SignalMessage.new F protoSignalCodec 4#8 macKey (some pqHarnessAddrBytes)
        rk counter prevCounter ctext localId remote pqMsgBytes)).serialized)).toList = [body] := by
  set innerMsg := SignalMessage.new F protoSignalCodec 4#8 macKey (some pqHarnessAddrBytes)
    rk counter prevCounter ctext localId remote pqMsgBytes
  obtain ⟨hct_lt, hinner_lt⟩ := psm_field_lengths_lt_of_wire_lt regId preKeyId spkId kpkId
    (kyberKey ct) baseKey localId innerMsg hw_lt
  obtain ⟨hctext_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt F macKey rk counter prevCounter
    ctext pqMsgBytes localId remote hinner_lt
  have hwire_eq := preKeySignalMessage_serialized_eq_preKeyWire regId preKeyId spkId kpkId
    baseKey.bytes.toList ct baseKey localId (ecKey localId.publicKey.bytes.toList)
    innerMsg rfl rfl hct_lt hinner_lt
  have htr_enc : trWireBytes pqHarnessAddrBytes canonicalVariation
        ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ pqMsgBytes =
      encodeWith (honestVar_sndP pqHarnessAddrBytes pqMsgBytes)
        ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ := by
    rw [DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
    by_cases hpq : pqMsgBytes = [] <;> by_cases ha : pqHarnessAddrBytes = [] <;>
      simp [encodeWith, honestVar_sndP, honestExtras_sndP, canonicalVariation,
        FieldItem.encode, knownValue?, hpq, ha]
  let mac := computeMac F localId remote macKey (serializeContent protoSignalCodec 4#8 rk counter
    prevCounter ctext pqMsgBytes (some pqHarnessAddrBytes))
  have hser_eq : innerMsg.serialized = encodeWith (honestVar_sndP pqHarnessAddrBytes pqMsgBytes)
      ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ ++ mac :=
    congrArg (· ++ mac) ((serializeContent_pending_eq_trWireBytes rk counter prevCounter
      ctext pqMsgBytes hctext_lt hpq_lt).trans htr_enc)
  obtain ⟨_, htry, -⟩ := tryFrom_encodeWith (honestVar_sndP pqHarnessAddrBytes pqMsgBytes)
    ⟨4, rk.bytes.toList, counter.toNat, prevCounter.toNat, ctext⟩ mac
    (by unfold mac computeMac hmacSha256Trunc8 macLength; simp [hmacWith])
    (honestWF_honestVar_sndP pqHarnessAddrBytes pqMsgBytes _ rfl rk.bytes.toList_length
      counter.isLt prevCounter.isLt hctext_lt hpq_lt (by decide))
  rw [← hser_eq] at htry
  have hik_len : (ecKey localId.publicKey.bytes.toList).length = 33 := by
    simp [ecKey, localId.publicKey.bytes.toList_length]
  have hbk_len : baseKey.bytes.toList.length = 32 := baseKey.bytes.toList_length
  exact ⟨innerMsg.serialized, by
    rw [hwire_eq]
    exact congrArg Option.toList (TR.SrHonestVer.sentBody_preKeyWire (preKeyId := preKeyId)
      (spkId := spkId) (kpkId := kpkId) (regId := regId) (ik := ecKey localId.publicKey.bytes.toList)
      (ek := baseKey.bytes.toList) (ct := ct) (by omega) (by omega)
      (TR.SrHonestVer.ecKeyParses_ecKey_of_32 localId.publicKey.bytes.toList_length)
      (by omega) (by simpa [kyberKey] using hct_lt) hinner_lt htry)⟩

theorem sndP_ret_cOooAll {interpretation : ExternInterpretation}
    {records : Participant → Option HwBytes} {p : Participant}
    {recBytes retState retMessage : HwBytes} {sess : Session HwBytes} {pt coins : HwBytes}
    (hall : COooAll records) (hcanon : PendingRecordCanon recBytes)
    (hrc : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess)
    (hwcanon : PendingWireRecCanon retState)
    (hev : pureEvalSendWire (cryptoOf' interpretation) (interpW interpretation)
      (spqrModelOf interpretation) sess (some pqHarnessAddrBytes) pt coins =
      some (retState, retMessage)) :
    COooAll (fun q => if q = p then some retState else records q) := by
  obtain ⟨_, st', salt, msgPq, hsend, _, henc⟩ := pureEvalSendWire_some_inv hev
  obtain ⟨hooo, hpqlen⟩ := ooo_of_pendingRecordCanon hcanon hrc
  obtain ⟨sess₁, hrc₁, -, -, -, h62⟩ := hwcanon
  have hpq := Symbolic.Swarm.TRREF.EncodeRecordPqInj.encodeRecord_pq_inj_of_eq hrc₁.1 henc h62
  exact cOOO_step_update hall (by
    rw [pqStateOf_of_canonical_Q_pend hrc₁, hpq]
    exact (spqrModelOf_send_growth_pure interpretation sess.state.pqRatchetState coins
      st'.pqRatchetState salt msgPq hooo hpqlen hsend).1)

end Symbolic.Swarm.CREF.CliPure.SndPure

namespace Symbolic.Swarm.CREF.AliceIk

cref_open
open DY DY.Libsignal DY.DiffieHellman DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (serializedIk)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

private def aliceSpec (a : Participant) : EntrySpec where
  Bound _ := True
  PTR _ _ p st := p = a → st.myIk = serializedIk (dhPk (randTerm 0 32))
  PPQ _ _ p st := p = a → st.kind = .identity → st.sk = randTerm 0 32
  PEv _ _ _ := True
  bound_le _ h := h
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem aliceHooks (a₀ : Participant) : MoveHooks (aliceSpec a₀) :=
  { nonReg := fun _ _ _ _ => trivial
    aliceStart := fun _ a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ _ _ => trivial) a b idStateIdx regIdxB bh
        fun _ _ _ o _ _ _ hppq _ _ _ _ _ hikA _ _ _ _ _ _ _ ha => by
          have h := hppq ha rfl; dsimp only at h
          show serializedIk o.ikA = serializedIk (dhPk (randTerm 0 32)); rw [hikA, h]
    bobStart := fun _ b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ _ _ => trivial) b a kh regIdxA mh pqIdx spqrMsgIdx
        fun _ _ _ _ _ o _ _ _ _ _ _ _ _ _ _ hppq_ik _ _ _ _ _ _ _ _ _ _ hikB _ _ _ _ _ _ _ _ _ _ _ hb => by
          have h := hppq_ik hb rfl; dsimp only at h
          show serializedIk o.ikB = serializedIk (dhPk (randTerm 0 32)); rw [hikB, h]
    encrypt := fun _ _ _ _ _ _ _ hst _ _ hp => hst hp
    noRatchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ hp => hst hp
    ratchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ _ hp => hst hp
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ hp => hst hp }

/-- Every stored `TRState` snapshot for `r₀.alice` along `ModelRun r₀ ms` has
`st.myIk = serializedIk (setupPublic r₀ 0)`. -/
theorem alice_myIk_of_getLocalState {r₀ : ProtocolSetup} (hNe : r₀.alice ≠ r₀.bob) {ms : List Move}
    {stateIdx : Nat} {st : TRState} (hrun : ModelRun r₀ ms)
    (hst : ((PersistentLocalState.getLocalState r₀.alice stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) :
    st.myIk = serializedIk (setupPublic r₀ 0) := by
  have hsetup : (aliceSpec r₀.alice).TraceOk (setupTrace r₀) := by
    let S := aliceSpec r₀.alice
    have hnb : ∀ {a b : Prop}, r₀.bob = r₀.alice → a → b := fun h _ => False.elim (hNe h.symm)
    have h1 : S.TraceOk (TR.setupTr1 r₀.alice) := (runs_registerIdentity_a r₀.alice).2 ▸
      (TracefulAt.registerIdentity_of (S := S) r₀.alice (fun _ _ _ => trivial)
        (fun _ _ _ _ _ => by rw [DY.Trace.length_eq_1]) (EntrySpec.TraceOk.nil S) trivial).1
    have h2 : S.TraceOk (TR.setupTr2 r₀.alice r₀.bob) := (runs_registerIdentity_b hNe).2 ▸
      (TracefulAt.registerIdentity_of (S := S) r₀.bob (fun _ _ _ => trivial)
        (fun _ _ _ hba => hnb hba) h1 trivial).1
    have h3 : S.TraceOk (TR.setupTr3 r₀.alice r₀.bob) := (runs_genSignedPrekey r₀.alice r₀.bob).2 ▸
      (TracefulAt.genSignedPrekey_of (S := S) r₀.bob 9 (fun _ _ _ => trivial)
        (fun _ _ _ hba => hnb hba) h2 trivial).1
    have h4 : S.TraceOk (TR.setupTr4 r₀.alice r₀.bob) := (runs_genPQPrekey r₀.alice r₀.bob).2 ▸
      (TracefulAt.genPQPrekey_of (S := S) r₀.bob 9 (fun _ _ _ => trivial)
        (fun _ _ _ hba => hnb hba) h3 trivial).1
    have h5 : S.TraceOk (TR.setupTr5 r₀.alice r₀.bob) := (runs_genOneTimePrekey r₀.alice r₀.bob).2 ▸
      (TracefulAt.genOneTimePrekey_of (S := S) r₀.bob (fun _ _ _ => trivial)
        (fun _ _ _ hba => hnb hba) h4 trivial).1
    rw [setupTrace_eq r₀ hNe]; cases r₀.withOpk <;> assumption
  have htr_ik : (aliceSpec r₀.alice).TraceOk (runTraceMoves r₀ ms) := by
    rw [runTraceMoves, runMoves, setupMove_next_nil]
    exact (aliceSpec r₀.alice).runMoves_nonSetup_of
      (fun _ _ hm h _ => (aliceHooks r₀.alice).move_next_nonSetup hm h trivial)
      ms (setupTrace r₀) hrun.2.1 hsetup trivial
  have hik := ((TracefulAt.getLocalState_tr (S := aliceSpec r₀.alice) r₀.alice stateIdx
    htr_ik trivial).2 st hst).2.2 rfl
  rwa [(setupPublic_eq r₀ hNe).1, (setupSecret_eq r₀ hNe).1]

end Symbolic.Swarm.CREF.AliceIk

namespace Symbolic.Swarm.CREF.CliPure.SndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.IniSndPure
open Symbolic.Swarm.CREF.SendWire
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.Pure (TRRecordCanon slots_RecordCanonical_Q slots_NonEmptyV1Q
  slots_RecordInScopeP slots_RecordScopeP)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (pureEvalSendWire SpqrInitA2BKdf
  pureEvalSendWire_stateRel_and_message_64 pureEvalSendWire_some_send_isSome
  gamma_spqrSend_bridge spqrInitA2B32_of_kdf pureEvalSendWire_exec_pending
  sessionToRecordRecPending recordBytes_sessionToRecordRecPending_of_canonical_Q gamma_kdfCk_fst_tr
  keyToBytes32_bytesToKey32_c rec_eq_sessionToRecordRec_of_canonical_Q
  stateRel_sessionToRecordRecPending_iff stateRel_normPending_iff
  stateRel_sessionToRecordRec_advance_TR)
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli)
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoGames.HMAC CryptoGames.HKDF
open CryptoVerification.LibsignalProtoCodec
open Proofs.libsignal.SR
open Proofs.libsignal.Hooks2 (cryptoOf' cryptoOf'_F)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

/-- Pure postcondition of an exit-`0` `send_wire` call on a canonical Whisper record. -/
structure SndWhisperRetOut (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (p : Participant) (recBytes pt coins_cli : HwBytes)
    (mid : List MachineEvent) (retState retMessage : HwBytes) : Prop where
  state_lt : retState.length < 2 ^ 64
  msg_lt : retMessage.length < 2 ^ 64
  canon_out : TRRecordCanon r p recBytes →
    retState.length < 2 ^ 32 - 2 ^ 20 → TRRecordCanon r p retState
  eval : TRRecordCanon r p recBytes → ∃ (sess : Session HwBytes) (coins : HwBytes),
      slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess ∧
      ((coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) ∧ coins <+: coins_cli ∧
      pureEvalSendWire (cryptoOf' interpretation) (interpW interpretation)
        (spqrModelOf interpretation) sess none pt coins = some (retState, retMessage)

/-- Pure postcondition of an exit-`0` `send_wire` call on Alice's pending-prekey record. -/
structure SndPendingRetOut (interpretation : ExternInterpretation) (_r : ProtocolSetup)
    (recBytes pt coins_cli : HwBytes) (mid : List MachineEvent)
    (retState retMessage : HwBytes) : Prop where
  msg_lt : retMessage.length < 2 ^ 64
  eval : ∀ (sess : Session HwBytes),
    slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess →
    slots_RecordInScopeP ⟨some sess⟩ → slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ →
    sess.state.remoteIdentity.isSome = true →
    recBytes.length < 2 ^ 62 → recBytes.length < 2 ^ 32 - 2 ^ 20 →
    SpqrOooBounded sess.state.pqRatchetState →
    PendingWireRecCanon retState ∧
    ∃ (coins : HwBytes),
      ((coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) ∧ coins <+: coins_cli ∧
      pureEvalSendWire (cryptoOf' interpretation) (interpW interpretation)
        (spqrModelOf interpretation) sess (some pqHarnessAddrBytes) pt coins =
        some (retState, retMessage)

theorem pureCRel_trRecordStateInv (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (records : Participant → Option HwBytes) (sent accepted : List HwBytes)
    (acc : List MachineEvent) (g : Ghost) (ms : List Move) (p : Participant) (rec : HwBytes)
    (hrel : PureCRel interpretation r S who ok records sent accepted acc)
    (hc : Clean interpretation r S who ok g ms acc) (hrec : records p = some rec)
    (hss : SingleSession rec)
    (hnp : ¬ (p = r.alice ∧ PureAliceInitPending interpretation r S g ms rec)) :
    TR.PureTRRecordStateInv interpretation r S (pureTrSlots r) g ms
      (fun q => if q = p then some rec else none) ∧
    CBook interpretation r S g ms sent accepted acc ∧
    CHist interpretation r S g ms ∧ RoleSnapshots r (runTraceMoves r ms) := by
  obtain ⟨⟨hrecs, hbook, hhist, hrole⟩, _⟩ := hrel.clean g ms hc
  exact ⟨Or.resolve_right (pureCRecRelH_single (hrecs p rec hrec).2.2 hss) hnp, hbook, hhist, hrole⟩

theorem not_alice_and_aliceInitPending_of_not_recPending {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {p : Participant} {rec : HwBytes} (hnpend : ¬ PureRecPending rec) :
    ¬ (p = r.alice ∧ PureAliceInitPending interpretation r S g ms rec) :=
  fun ⟨_, hp⟩ => not_aliceInitPending_of_not_recPending hnpend hp

private theorem matchedPrefix_snoc_encrypt_gen {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g' : Ghost}
    {ms₁ : List Move} {acc mid : List MachineEvent} {p : Participant} {stateIdx : Nat}
    {wrap : Option (Nat × Nat)} {pt msg coins : HwBytes} {vSend : VisEntry}
    (hmp' : MatchedPrefix interpretation r₀ S who g' ms₁ acc)
    (hwho : who[(callStarts acc).length]? = some p)
    (hcur : TripleRatchet.isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hpt : gamma interpretation S g' (randTerm (runTraceMoves r₀ ms₁).length 32) = pt)
    (hcoins : coins.length ≠ 0 →
      gamma interpretation S g' (randTerm ((runTraceMoves r₀ ms₁).length + 1) coins.length) = coins)
    (hvis : (Move.encrypt p stateIdx coins.length ((runTraceMoves r₀ ms₁).length + 2) wrap).vis
        (runTraceMoves r₀ ms₁) =
      encDraws [(randTerm (runTraceMoves r₀ ms₁).length 32, 32),
                (randTerm ((runTraceMoves r₀ ms₁).length + 1) coins.length, coins.length)] ++ [vSend])
    (hkind : vSend.kind ≠ .recv)
    (hsend : EventMatchesEntry interpretation r₀ S g' (.send msg) vSend) :
    MatchedPrefix interpretation r₀ S who g'
      (ms₁ ++ [Move.encrypt p stateIdx coins.length ((runTraceMoves r₀ ms₁).length + 2) wrap])
      (acc ++ ((.pt pt :: mid) ++ [.send msg])) := by
  have hbase := matchedPrefix_snoc_send hmp'
    (modelRun_snoc_encrypt_wrap (p := p) (coinsLen := coins.length) (wrap := wrap) hmp'.2.1 hcur)
    rfl hwho rfl (snd_callStarts_ret pt msg ⟨coins, hmid⟩)
  rcases hmid with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩
  · have hv : (Move.encrypt p stateIdx 0 ((runTraceMoves r₀ ms₁).length + 2) wrap).vis
        (runTraceMoves r₀ ms₁) = [trEntry .pt (randTerm (runTraceMoves r₀ ms₁).length 32), vSend] := by
      simpa [encDraws, trEntry, trLayout] using hvis
    exact hbase (fun v h => by
        rw [List.length_nil, hv] at h; simp at h; exact h.elim (fun h => by subst h; nofun) (· ▸ hkind))
      (by rw [List.length_nil, hv]; exact .cons ⟨rfl, congrArg (· :: []) hpt⟩ (.cons hsend .nil))
  · have hcl : coins.length ≠ 0 := fun h => hc (List.eq_nil_of_length_eq_zero h)
    have hv : (Move.encrypt p stateIdx coins.length ((runTraceMoves r₀ ms₁).length + 2) wrap).vis
        (runTraceMoves r₀ ms₁) =
        [trEntry .pt (randTerm (runTraceMoves r₀ ms₁).length 32),
         trEntry .rng (randTerm ((runTraceMoves r₀ ms₁).length + 1) coins.length), vSend] := by
      simpa [encDraws, hcl, rngEntry, trEntry, trLayout] using hvis
    exact hbase (fun v h => by
        rw [hv] at h; simp at h
        exact h.elim (fun h => by subst h; nofun)
          (fun h => h.elim (fun h => by subst h; nofun) (· ▸ hkind)))
      (by
        rw [hv]; exact .cons ⟨rfl, congrArg (· :: []) hpt⟩
          (.cons ⟨rfl, congrArg (· :: []) (hcoins hcl)⟩ (.cons hsend .nil)))

theorem matchedPrefix_snoc_encrypt {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ : List Move}
    {τ₁ evs mid : List MachineEvent} {p : Participant} {stateIdx : Nat}
    {st : TripleRatchet.TRState} {pt msg coins : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ (τ₁ ++ evs))
    (hwho : who[(callStarts (τ₁ ++ evs)).length]? = some p)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TripleRatchet.TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hcur : TripleRatchet.isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hns : st.ns ≠ TripleRatchet.u32Max)
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hmsg : msg = wireWhisperTag :: gamma interpretation S
      (sendGhost g (runTraceMoves r₀ ms₁).length pt coins)
      (encMsg st coins.length (runTraceMoves r₀ ms₁).length)) :
    MatchedPrefix interpretation r₀ S who (sendGhost g (runTraceMoves r₀ ms₁).length pt coins)
      (ms₁ ++ [Move.encrypt p stateIdx coins.length ((runTraceMoves r₀ ms₁).length + 2) none])
      (τ₁ ++ (evs ++ ((.pt pt :: mid) ++ [.send msg]))) := by
  rw [← List.append_assoc]
  exact matchedPrefix_snoc_encrypt_gen (matchedPrefix_sendGhost hmp pt coins) hwho hcur hmid
    (gamma_sendGhost_pt ..) (gamma_sendGhost_coins _ _ _ _ _ _)
    (visOf_encrypt_aux hst hns) (by nofun) ⟨rfl, _, rfl, hmsg⟩

theorem snd_ret_eval_clause (interpretation : ExternInterpretation)
    (hext : ExternContractsHoldCli interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (S : OpaqueSymbolSemantics) (hSeq : S = compSemOf interpretation r)
    {p : Participant} {recBytes pt coins_cli retState retMessage : HwBytes}
    {mid : List MachineEvent} (g : Ghost) (ms₁ : List Move)
    (hcanon : TRRecordCanon r p recBytes) (hnpend : ¬ PureRecPending recBytes)
    (hout : SndWhisperRetOut interpretation r p recBytes pt coins_cli mid retState retMessage) :
    (retState.length < 2 ^ 32 - 2 ^ 20 → TRRecordCanon r p retState) ∧
    ∃ coins : HwBytes,
      ((coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) ∧ coins <+: coins_cli ∧
      (∀ (rec : RecordRec) (st : TripleRatchet.TRState), recBytes = recordBytes rec →
        TR.StateRel interpretation S (sendGhost g (runTraceMoves r ms₁).length pt coins) st rec →
        TR.TRKeyShape interpretation S (sendGhost g (runTraceMoves r ms₁).length pt coins) st →
        SpqrInitA2BKdf st.spqr →
        ∃ rec' : RecordRec, retState = recordBytes rec' ∧
          TR.StateRel interpretation S (sendGhost g (runTraceMoves r ms₁).length pt coins)
            (TR.SendRetCoinsCliPure.encSt st coins.length (runTraceMoves r ms₁).length) rec' ∧
          rec'.current.receiverChains = rec.current.receiverChains ∧
          retMessage = wireWhisperTag :: gamma interpretation S
              (sendGhost g (runTraceMoves r ms₁).length pt coins)
              (TR.SendRetCoinsCliPure.encMsg st coins.length (runTraceMoves r ms₁).length)) := by
  obtain ⟨sess, coins, hrc, hmid, hpref, hev⟩ := hout.eval hcanon
  have hppk : sess.pendingPreKey = none := by
    cases h : sess.pendingPreKey with
    | none => rfl | some _ => exact False.elim (hnpend ⟨sess, hrc, by rw [h]; rfl⟩)
  refine ⟨hout.canon_out hcanon, coins, hmid, hpref, fun rec st hrecBytes hrel hks hinit_kdf => ?_⟩
  subst hSeq
  exact pureEvalSendWire_stateRel_and_message_64 interpretation r hwf
    ⟨hext.1.x25519_public_key_length (clamp (secretBytes r 0)),
     hext.1.x25519_public_key_length (clamp (secretBytes r 2))⟩
    (compSemOf interpretation r) rfl hext.1 p recBytes pt coins g ms₁ retState retMessage
    hout.msg_lt hout.state_lt sess hrc hppk hev rec st hrecBytes hrel hks hinit_kdf

/-- Shared `PureCRelAt` step across a returning `send_wire` `XplBlock` (both Whisper and
pending-prekey paths): unpacks the single `Move.encrypt` step, lifts `RoleSnapshots`, `CHist`,
`bobDoneBaseKeys`, `sentBodies`, `TRNsBound`, and non-caller records, and lifts the caller's
post-encrypt record invariant across the quiet tail. -/
theorem snd_ret_pureCRelAt_core {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {acc mid : List MachineEvent} {p : Participant} {pt retState retMessage coins : HwBytes}
    {g : Ghost} {ms₀ δ : List Move} (hp : p = r.alice ∨ p = r.bob)
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hB : XplBlock interpretation r S who g ms₀ δ acc ((.pt pt :: mid) ++ [.send retMessage]))
    (hfaith : DeltaFaithful p (runTraceMoves r ms₀) δ)
    (hrel₀ : PureCRelAt interpretation r S g ms₀ records sent accepted acc)
    (hself : ∀ (pre : List Move) (stateIdx cLen : Nat) (st_m : TripleRatchet.TRState),
      MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre →
      ((PersistentLocalState.getLocalState p stateIdx : Traceful TripleRatchet.TRState).run
        (runTraceMoves r (ms₀ ++ pre))).1 = some st_m →
      st_m.ns ≠ TripleRatchet.u32Max →
      gamma interpretation S g (randTerm ((runTraceMoves r (ms₀ ++ pre)).length + 1) cLen) =
        coins →
      TripleRatchet.isCurrentSnapshot (runTraceMoves r (ms₀ ++ pre)) stateIdx = true →
      RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)) →
      retState ≠ [] ∧ (∃ body, (sentBody retMessage).toList = [body]) ∧
      (TR.PureTRRecordStateInv interpretation r S (pureTrSlots r) g
          ((ms₀ ++ pre) ++ [.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2)
            none])
          (fun x => if x = p then some retState else none) ∨
        (p = r.alice ∧ PureAliceInitPending interpretation r S g
          ((ms₀ ++ pre) ++ [.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2)
            none])
          retState))) :
    PureCRelAt interpretation r S g (ms₀ ++ δ)
      (fun q => if q = p then some retState else records q)
      (sent ++ (sentBody retMessage).toList) accepted
      (acc ++ ((.pt pt :: mid) ++ [.send retMessage])) := by
  have hshape := snd_ret_blockShape pt retMessage mid ⟨coins, hmid⟩
  have hrole_out : RoleSnapshots r (runTraceMoves r (ms₀ ++ δ)) := by
    rw [TR.runTrace_append]
    refine roleSnapshots_of_oneMove (fun _ m hm hr => ?_) (xplInv_send hB hfaith hshape) hrel₀.2.2.2
    have hsb := hm.1; clear hm; cases m <;> try exact False.elim hsb
    case encrypt me si cl pq w => exact roleSnapshots_encrypt me si cl pq w hr
    case encryptAbort me si => exact roleSnapshots_encryptAbort me si hr
    case encryptFail me si cl => exact roleSnapshots_encryptFail me si cl hr
  obtain ⟨pre, m, post, rfl, hpre, ⟨hsb, hsend⟩, hpost⟩ := xplInv_send hB hfaith hshape
  obtain ⟨me, stateIdx, cLen, pqIdx, wrap, rfl⟩ := hsend ⟨.send retMessage, by simp, rfl⟩
  have hme_eq : p = me := hsb.symm; subst me
  have hpq : pqIdx = (runTraceMoves r (ms₀ ++ pre)).length + 2 :=
    snd_encrypt_pqIdx hB.run.2.2.2.2.1
  subst hpq; rw [← TR.runTrace_append r ms₀ pre] at hpost
  set tr₁ := runTraceMoves r (ms₀ ++ pre)
  set mv0 := Move.encrypt p stateIdx cLen (tr₁.length + 2) none
  set mv := Move.encrypt p stateIdx cLen (tr₁.length + 2) wrap
  have hm_vis : List.Forall₂ (EventMatchesEntry interpretation r S g)
      ((.pt pt :: mid) ++ [.send retMessage]) (mv.vis tr₁) := by
    have hfor := hB.matched
    rw [TR.runMoves_append, (snd_invisible_runMoves hpre).1, List.nil_append,
        ← TR.runTrace_append] at hfor
    simpa [runMoves, tr₁, mv, (snd_invisible_runMoves hpost).1] using hfor
  obtain ⟨⟨st_m, hst_m, hns_m⟩, _, hcoins_gam⟩ := snd_encrypt_vis_match hm_vis hmid
  have hcur_m := snd_isCurrentSnapshot_of_encrypt hB.run.2.2.1.1 hst_m hns_m
  have hrole₁ := snd_roleSnapshots_quiet (movesFrom_mono (fun _ _ h => h.2) _ _ hpre) hrel₀.2.2.2
  have hq2 : XplQuiet.QuietExt (runTraceMoves r ((ms₀ ++ pre) ++ [mv0]))
      (runTraceMoves r (((ms₀ ++ pre) ++ [mv]) ++ post)) := by
    rw [show runTraceMoves r ((ms₀ ++ pre) ++ [mv0]) = runTraceMoves r ((ms₀ ++ pre) ++ [mv]) by
          rw [TR.runTrace_snoc, TR.runTrace_snoc]; rfl,
        TR.runTrace_append r _ post]
    exact XplQuiet.quietExt_of_movesFrom _ post
      (movesFrom_mono (P := InvisibleNoEffect) (fun _ _ h => h.2) _ _ (by rwa [TR.runTrace_snoc]))
  have hms_eq : ms₀ ++ (pre ++ mv :: post) = ((ms₀ ++ pre) ++ [mv]) ++ post := by simp
  obtain ⟨hne, ⟨body, hbody_eq⟩, hrec_enc⟩ :=
    hself pre stateIdx cLen st_m hpre hst_m hns_m hcoins_gam hcur_m hrole₁
  have hbd_eq := snd_frame_bobDoneBaseKeys hpre hst_m hns_m hpost
  refine ⟨fun q b hqb => ?_, ⟨?_, ?_, hbd_eq ▸ hrel₀.2.1.2.2.1, hbd_eq ▸ hrel₀.2.1.2.2.2⟩,
    snd_cHist_step interpretation r S g ms₀ pre post p stateIdx cLen _ wrap hpre hpost
      hrel₀.2.2.1, hrole_out⟩
  · dsimp only at hqb; by_cases hqp : q = p
    · subst q; simp only [↓reduceIte, Option.some.injEq] at hqb; subst b
      refine ⟨hp, hne, Or.inl ?_⟩; rw [hms_eq]
      rcases hrec_enc with htr | ⟨hpa, hpend⟩
      · exact Or.inl (XplQuiet.quiet_trRecordStateInv hq2 htr)
      · exact Or.inr ⟨hpa, XplQuiet.quiet_pureAliceInitPending hq2 hpend⟩
    · simp only [hqp, ↓reduceIte] at hqb; obtain ⟨hq_ab, hb_ne, hrec_q⟩ := hrel₀.1 q b hqb
      exact ⟨hq_ab, hb_ne,
        ini_pureCRecRelH_mono (fun _ => snd_frame_other hpre hst_m hns_m hpost hqp) hrec_q⟩
  · rcases hmid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (simp [TR.sentBodies, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
         hrel₀.2.1.1]; cases sentBody retMessage <;> rfl)
  · rw [hbody_eq, hms_eq]
    exact XplQuiet.quiet_trNsBound hq2
      (trNsBound_snoc_encrypt_wrap (wrap := none) body
        (XplQuiet.quiet_trNsBound (by
          rw [TR.runTrace_append]
          exact XplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre))
          hrel₀.2.1.2.1) hst_m hns_m)

theorem snd_ret_eval_and_matchedPrefix (interpretation : ExternInterpretation)
    (hext : ExternContractsHoldCli interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (S : OpaqueSymbolSemantics) (hSeq : S = compSemOf interpretation r) (who : List Participant)
    (records : Participant → Option HwBytes) (sent accepted : List HwBytes)
    (rec pt coins_cli retState retMessage : HwBytes) (acc mid : List MachineEvent)
    (g₀ : Ghost) (ms₀ : List Move)
    (hmp₀ : MatchedPrefix interpretation r S who g₀ ms₀ acc)
    (hwho₀ : who[(callStarts acc).length]? = some r.alice)
    (hpend₀ : PureAliceInitPending interpretation r S g₀ ms₀ rec)
    (hbook₀ : CBook interpretation r S g₀ ms₀ sent accepted acc) (hoooAll : COooAll records)
    (hrec : records r.alice = some rec) (hreclen : rec.length < 2 ^ 32 - 2 ^ 20)
    (hsent_lt : sent.length < 2 ^ 32 - 1)
    (hout : SndPendingRetOut interpretation r rec pt coins_cli mid retState retMessage) :
    PendingRecordCanon rec ∧ PendingWireRecCanon retState ∧
    ∃ (sess : Session HwBytes) (coins : HwBytes),
      slots_RecordCanonical_Q slots_NonEmptyV1Q rec sess ∧
      ((coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) ∧ coins <+: coins_cli ∧
      pureEvalSendWire (cryptoOf' interpretation) (interpW interpretation)
        (spqrModelOf interpretation) sess (some pqHarnessAddrBytes) pt coins =
        some (retState, retMessage) ∧
      ∃ stateIdx ekIdx ctIdx, TripleRatchet.isCurrentSnapshot (runTraceMoves r ms₀) stateIdx = true ∧
        MatchedPrefix interpretation r S who
          (sendPendingGhost g₀ (runTraceMoves r ms₀).length pt coins)
          (ms₀ ++ [Move.encrypt r.alice stateIdx coins.length ((runTraceMoves r ms₀).length + 2)
            (some (ekIdx, ctIdx))])
          (acc ++ ((.pt pt :: mid) ++ [.send retMessage])) := by
  have hcanon := pendingRecordCanon_of_aliceInitPending interpretation r S g₀ ms₀ rec
    hpend₀ hreclen (hoooAll r.alice rec hrec)
  obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
    hrc, hscope1, hscope2, hget, hcur, _, _, hek, hct, hreg, hver, hpn, hlid, hrem, hrem_ser,
    hsc, hrk, hck, hidx, hppk, _, hbk, hkpk, hct_ser, hpq, _⟩ := hpend₀
  obtain ⟨hwc, coins, hmid, hpref, hev⟩ := hout.eval sess hrc hscope1 hscope2
    (by rw [hrem]; rfl) (by omega) hreclen (pqStateOf_of_canonical_Q_pend hrc ▸ hoooAll r.alice rec hrec)
  refine ⟨hcanon, hwc, sess, coins, hrc, hmid, hpref, hev, stateIdx, ekIdx, ctIdx, hcur, ?_⟩
  let ts := (runTraceMoves r ms₀).length; let g' := sendPendingGhost g₀ ts pt coins
  have htr := TR.FreshSigma.traceEntriesLt_of_reachable interpretation S g₀ ts
    hmp₀.2.1.2.2.1.1 (Nat.le_refl _)
  have hst_lt := TR.FreshSigma.traceEntriesLt_at?_st htr
    (TR.FreshSigma.at?_eq_some_of_getLocalState_some hget)
  have hgr : ∀ {a : HwBytes} {u : DY.Bytes}, TR.FreshSigma.StampsLt interpretation S g₀ ts u →
      a = gamma interpretation S g₀ u → a = gamma interpretation S g' u :=
    fun hu h => h.trans (gamma_sendPendingGhost_of_stampsLt hu).symm
  have hct_ser' : kpk.ciphertext = kyberKey (gamma interpretation S g' ct) := by
    rw [gamma_sendPendingGhost_of_stampsLt (stampsLt_of_getMessageSentAt htr hct)]; exact hct_ser
  have hns := ns_ne_u32Max_of_trNsBound hbook₀.2.1 hsent_lt hget
  obtain ⟨⟨newPqState, salt?, pqMsgBytes⟩, hsend⟩ := Option.isSome_iff_exists.mp
    (pureEvalSendWire_some_send_isSome _ _ _ sess (some pqHarnessAddrBytes) pt coins _ hev)
  obtain ⟨_, hexec⟩ := pureEvalSendWire_exec_pending (cryptoOf' interpretation)
    (interpW interpretation) (spqrModelOf interpretation) sess (some pqHarnessAddrBytes) pt coins
    (retState, retMessage) sc remote items kpk newPqState pqMsgBytes salt?
    hev hver hsc hrem hppk hkpk hsend
  rw [cryptoOf'_F] at hexec; injection hexec with _ hmsg_eq
  set F := DY.Libsignal.Refinement.sha256CompressFunction interpretation
  set mk := (sc.chainKey.messageKeys F).generateKeys F salt?
  set innerMsg := SignalMessage.new F protoSignalCodec 4#8 mk.macKey (some pqHarnessAddrBytes)
    sc.ratchetKey.publicKey sc.chainKey.index sess.state.previousCounter
    ((interpW interpretation).enc mk.cipherKey mk.iv pt) sess.state.localIdentity remote pqMsgBytes
  obtain ⟨hct_lt, hinner_lt⟩ := psm_field_lengths_lt_of_wire_lt r.regIdA items.preKeyId
    items.signedPreKeyId kpk.preKeyId kpk.ciphertext items.baseKey sess.state.localIdentity
    innerMsg (by rw [← hreg, ← hmsg_eq]; exact hout.msg_lt)
  have hinner_eq := innerMsg_serialized_eq_gamma_encMsg interpretation r hext.1 g₀ ts pt coins st
    sc sess.state.localIdentity remote sess.state.previousCounter newPqState pqMsgBytes salt?
    (TR.spqrInitA2BKdf_of_getLocalState hget)
    (by rw [← hSeq, ← hgr hst_lt.2.2.2.2.2.1 hpq]; exact hsend)
    hidx hpn (hSeq ▸ hgr hst_lt.2.2.2.2.1 hck)
    (hSeq ▸ hgr ((TR.FreshSigma.stampsLt_dhPk_pack interpretation S g₀ ts ⟨st.dhs⟩).mpr
      hst_lt.2.2.2.1) hrk)
    (hSeq ▸ hgr hst_lt.1 hlid) (hSeq ▸ hgr hst_lt.2.1 hrem_ser) hinner_lt
  have hpub_a : gamma interpretation S g' st.myIk =
      ecKey (pubBytes interpretation (secretBytes r 0)) := by
    rw [AliceIk.alice_myIk_of_getLocalState hwf.1 hmp₀.2.1 hget, TR.gamma_serializedIk,
      (TR.gamma_setupPublic_0_2_6 interpretation r S g'
        (matchedPrefix_sendPendingGhost hmp₀ pt coins).1 hwf.1).1]
  have hwire_eq := preKeySignalMessage_serialized_eq_preKeyWire r.regIdA items.preKeyId
    items.signedPreKeyId kpk.preKeyId (gamma interpretation S g' ek) (gamma interpretation S g' ct)
    items.baseKey sess.state.localIdentity (ecKey (pubBytes interpretation (secretBytes r 0)))
    innerMsg (by rw [gamma_sendPendingGhost_of_stampsLt (stampsLt_of_getMessageSentAt htr hek)]; exact hbk)
    ((hgr hst_lt.1 hlid).trans hpub_a) (hct_ser' ▸ hct_lt) hinner_lt
  refine matchedPrefix_snoc_encrypt_gen
    (vSend := ⟨.send, [ek, ct, encMsg st coins.length ts], .preKeySend, none⟩)
    (matchedPrefix_sendPendingGhost hmp₀ pt coins) hwho₀ hcur
    hmid (gamma_sendPendingGhost_pt ..) (gamma_sendPendingGhost_coins _ _ _ _ _ _)
    (by rw [visOf_encrypt_aux hget hns]; simp [received, hek, hct]; rfl) (by nofun)
    ⟨rfl, (items.preKeyId, items.signedPreKeyId, kpk.preKeyId), ?_⟩
  rw [hmsg_eq, hreg, hct_ser', hwire_eq, show innerMsg.serialized =
    gamma interpretation S g' (TR.SendRetCoinsCliPure.encMsg st coins.length ts) by
    rw [hSeq]; exact hinner_eq.2.2]
  exact sendMatches_of_preKeyWire_comp interpretation r S g' items.preKeyId items.signedPreKeyId
    kpk.preKeyId ek ct _

theorem sndP_ret_pureCRelAt_of_faithful (interpretation : ExternInterpretation)
    (hext : ExternContractsHoldCli interpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (hSeq : S = compSemOf interpretation r)
    {who : List Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {acc mid : List MachineEvent}
    {recBytes pt coins_cli retState retMessage coins : HwBytes} {g : Ghost} {ms₀ δ : List Move}
    (hrec : records r.alice = some recBytes) (hpend_rec : PureRecPending recBytes)
    (hreclen : recBytes.length < 2 ^ 32 - 2 ^ 20)
    (hout : SndPendingRetOut interpretation r recBytes pt coins_cli mid retState retMessage)
    (hcanon : PendingRecordCanon recBytes) (hwc : PendingWireRecCanon retState)
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hdf : DeltaFaithful r.alice (runTraceMoves r ms₀) δ)
    (hB : XplBlock interpretation r S who g ms₀ δ acc ((.pt pt :: mid) ++ [.send retMessage]))
    (hrel₀ : PureCRelAt interpretation r S g ms₀ records sent accepted acc) :
    PureCRelAt interpretation r S g (ms₀ ++ δ)
      (fun q => if q = r.alice then some retState else records q)
      (sent ++ (sentBody retMessage).toList) accepted
      (acc ++ ((.pt pt :: mid) ++ [.send retMessage])) := by
  refine snd_ret_pureCRelAt_core (Or.inl rfl) hmid hB hdf hrel₀
    fun pre stateIdx cLen st_m hpre hst_m hns_m hcoins_gam hcur_m hrole₁ => ?_
  obtain ⟨_, hpend₀⟩ := recPending_imp_alice_pending_of_recRel interpretation r S r.alice
    recBytes g ms₀ hreclen hpend_rec (hrel₀.1 r.alice recBytes hrec).2.2
  obtain ⟨sess, sc, remote, items, kpk, st₀, stateIdx₀, ekIdx, ctIdx, ek, ct,
    hrc, hscope1, hscope2, hget, hcur, his_a, hpeer, hek, hct, hreg, hver, hpn, hlid, hrem,
    hrem_ser, hsc, hrk, hck, hidx, hppk, hts_z, hbk, hkpk, hct_ser, hpq, recR, hrecR, hrel,
    hks, hmk, hnd⟩ := XplQuiet.quiet_pureAliceInitPending (by
      rw [TR.runTrace_append]
      exact XplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)) hpend₀
  obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role hrole₁ hst_m hget hcur_m hcur
  obtain ⟨hooo, _⟩ := ooo_of_pendingRecordCanon hcanon hrc
  obtain ⟨_, coins', hmid', _, hev⟩ := hout.eval sess hrc hscope1 hscope2
    (by rw [hrem]; rfl) (by omega) hreclen hooo
  have hcoins_eq : coins = coins' := snd_coins_eq_of_mid hmid hmid'; subst hcoins_eq
  obtain ⟨⟨newPqState, salt?, pqMsgBytes⟩, hsend_spqr⟩ := Option.isSome_iff_exists.mp
    (pureEvalSendWire_some_send_isSome _ _ _ sess (some pqHarnessAddrBytes) pt coins _ hev)
  obtain ⟨_, hexec⟩ := pureEvalSendWire_exec_pending (cryptoOf' interpretation)
    (interpW interpretation) (spqrModelOf interpretation) sess (some pqHarnessAddrBytes) pt coins
    (retState, retMessage) sc remote items kpk newPqState pqMsgBytes salt?
    hev hver hsc hrem hppk hkpk hsend_spqr
  rw [cryptoOf'_F] at hexec; injection hexec with hstate_eq hmsg_eq
  set F := DY.Libsignal.Refinement.sha256CompressFunction interpretation
  set mk := (sc.chainKey.messageKeys F).generateKeys F salt?
  have hmsg_eq' : retMessage = wirePrekeyTag :: (PreKeySignalMessage.new 4#8 r.regIdA items.preKeyId
      items.signedPreKeyId (some ⟨kpk.preKeyId, kyberKey (gamma interpretation S g ct)⟩)
      items.baseKey sess.state.localIdentity
      (SignalMessage.new F protoSignalCodec 4#8 mk.macKey (some pqHarnessAddrBytes)
        sc.ratchetKey.publicKey sc.chainKey.index sess.state.previousCounter
        ((interpW interpretation).enc mk.cipherKey mk.iv pt)
        sess.state.localIdentity remote pqMsgBytes)).serialized := by rw [hmsg_eq, hreg, hct_ser]
  have hbody := hmsg_eq' ▸ sentBody_pending_wire F r.regIdA items.preKeyId items.signedPreKeyId
    kpk.preKeyId (gamma interpretation S g ct) items.baseKey sess.state.localIdentity remote
    mk.macKey sc.ratchetKey.publicKey sc.chainKey.index sess.state.previousCounter _ pqMsgBytes
    (hmsg_eq' ▸ hout.msg_lt)
  set ts := (runTraceMoves r (ms₀ ++ pre)).length
  set nextCk : ChainKey := ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac F sc.chainKey.key
    CryptoGames.Ratchet.chainKeySeed), sc.chainKey.index + 1⟩
  set sc' : SenderChain := { sc with chainKey := nextCk }
  set sess' : Session HwBytes :=
    { sess with state := { sess.state with senderChain := some sc', pqRatchetState := newPqState } }
  obtain ⟨hrc', hscope1', hscope2'⟩ :=
    recordCanonical_of_sendPending_step hrc hscope1 hscope2 hsc hwc hstate_eq
  have hsm_bytes : retState = recordBytes (sessionToRecordRecPending sess') := by
    rw [hrc'.1, ← recordBytes_sessionToRecordRecPending_of_canonical_Q hrc']
  refine ⟨hsm_bytes ▸ snd_recordBytes_ne_nil _, hbody, Or.inr ⟨rfl, ?_⟩⟩
  have htr_enc : runTraceMoves r ((ms₀ ++ pre) ++ [.encrypt r.alice stateIdx cLen (ts + 2) none]) =
      encTr (runTraceMoves r (ms₀ ++ pre)) r.alice stateIdx cLen st_m := by
    rw [TR.runTrace_snoc]; exact encrypt_next_of_some hst_m hns_m
  have hspqr1_S : gamma interpretation S g
      (DY.Spqr.spqrSend st_m.spqr (randTerm (ts + 1) cLen)).1 = newPqState :=
    hSeq ▸ (gamma_spqrSend_bridge interpretation hext.1 r g st_m.spqr (randTerm (ts + 1) cLen)
      (spqrInitA2B32_of_kdf interpretation _ g (TR.spqrInitA2BKdf_of_getLocalState hst_m))
      (show (spqrModelOf interpretation).send
          (gamma interpretation (compSemOf interpretation r) g st_m.spqr)
          (gamma interpretation (compSemOf interpretation r) g (randTerm (ts + 1) cLen)) = _ by
        rw [← hSeq, ← hpq, hcoins_gam]; exact hsend_spqr)).1
  have hlen_cks' : (gamma interpretation S g (TripleRatchet.kdfCk st_m.cks).1).length = 32 := by
    rw [gamma_kdfCk_fst_tr]; exact TR.length_hmacWith _ _ _
  have hck'_key : keyToBytes32 nextCk.key =
      gamma interpretation S g (TripleRatchet.kdfCk st_m.cks).1 := by
    have hstep : gamma interpretation S g (TripleRatchet.kdfCk st_m.cks).1 =
        CryptoGames.Ratchet.chainHmac F sc.chainKey.key CryptoGames.Ratchet.chainKeySeed := by
      rw [gamma_kdfCk_fst_tr, ← hck]; rfl
    dsimp only [nextCk]; rw [← hstep, keyToBytes32_bytesToKey32_c _ hlen_cks']
  obtain ⟨hnorm_eq, _, _⟩ := rec_eq_sessionToRecordRec_of_canonical_Q hrecR hrc
  have hrel'_sess := stateRel_sessionToRecordRec_advance_TR interpretation S g st_m sess sc nextCk
    (TripleRatchet.kdfCk st_m.cks).1 (DY.Spqr.spqrSend st_m.spqr (randTerm (ts + 1) cLen)).1
    newPqState (by rw [← stateRel_sessionToRecordRecPending_iff, ← stateRel_normPending_iff,
      ← hnorm_eq, stateRel_normPending_iff]; exact hrel) hsc
    (by dsimp only [nextCk]; rw [hidx]; rfl) hck'_key hspqr1_S.symm
  have hchains_eq : (sessionToRecordRecPending sess').current.receiverChains =
      recR.current.receiverChains := by
    simpa [TR.normPending, TR.normPendingS, sessionToRecordRecPending,
      Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, sess'] using
      (congrArg (fun x => x.current.receiverChains) hnorm_eq).symm
  exact ⟨sess', sc', remote, items, kpk, TR.SendRetCoinsCliPure.encSt st_m cLen ts, ts + 5,
    ekIdx, ctIdx, ek, ct, hrc', hscope1', hscope2',
    by rw [htr_enc, getLocalState_fst_encTr_new], by rw [htr_enc, isCurrentSnapshot_encTr_new],
    his_a, hpeer, htr_enc ▸ getMessageSentAt_encTr_of_some hek,
    htr_enc ▸ getMessageSentAt_encTr_of_some hct,
    hreg, hver, hpn, hlid, hrem, hrem_ser, rfl, hrk, hck'_key,
    by dsimp only [sc', nextCk, TR.SendRetCoinsCliPure.encSt]; rw [hidx]; rfl,
    hppk, hts_z, hbk, hkpk, hct_ser, hspqr1_S.symm, sessionToRecordRecPending sess', hsm_bytes,
    (stateRel_sessionToRecordRecPending_iff _ _ _ _ _).mpr hrel'_sess,
    ⟨hks.dhs_len, hlen_cks', hks.myIk_ser, hks.peerIk_ser⟩,
    hchains_eq ▸ hmk, hchains_eq ▸ hnd⟩

end Symbolic.Swarm.CREF.CliPure.SndPure
