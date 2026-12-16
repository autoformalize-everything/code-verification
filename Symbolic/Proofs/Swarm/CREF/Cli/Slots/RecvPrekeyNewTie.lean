/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewWire -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBinPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewParams -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieAuxPure -- proof-setup: allow-public-import
import Symbolic.Proofs.RngG.R3ModelInv
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewDecrypt
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieCrypto
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure -- shake: keep
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Refinement.X25519Covered

/-!
# Fresh Pre-Key Receive Acceptance Tie Helpers

Connects Bob's accepting `pqRecvPrekeyModel` execution to `AcceptRecTie`, `RpkAcceptBin`,
`AcceptSt0ModelInvs`, and the MAC/AES-CBC cryptographic postconditions of a fresh pre-key decrypt.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.E2E CryptoVerification.E2E.RecordX CryptoVerification.SignalSession
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (StateAndMessage)
open DY.Libsignal.Refinement (sha256CompressFunction aesCbcDecryptSymbol)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.Cli

open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.SessionModel (chainStepN)
open DY.Libsignal.TripleRatchet.Refinement (clamp)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOf mlkemOf)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrInitOf)

theorem vector_eq_ofFn_getD_of_toList_eq {n : Nat} (v : List.Vector (BitVec 8) n) (l : HwBytes)
    (h : v.toList = l) : v = List.Vector.ofFn (fun i => l.getD i.val 0#8) := by
  apply List.Vector.eq; rw [h, List.Vector.toList_ofFn]
  apply List.ext_getElem (by rw [List.length_ofFn, ← h]; exact v.2)
  intro j hj1 _
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]

/-- Combines `AcceptSt0ModelInvs` and `tryDecryptWithStateW_nil_unpack` to derive the cryptographic
postconditions for Bob's fresh pre-key decrypt. -/
theorem bobSaltSeed_keys_of_st0Invs
    {interp : ExternInterpretation} (hExt : ExternContractsHoldCli interp)
    {r : ProtocolSetup} (hspk_len : (secretBytes r 2).length = 32)
    {pf : PreKeyFields} {expected : Option HwBytes}
    {coins : BitVec 256} {st0 st' : SessionState HwBytes} {pt : HwBytes}
    (hinv : AcceptSt0ModelInvs interp r pf st0)
    (hok : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interp) (Proofs.libsignal.SR.interpW interp)
      (Symbolic.Swarm.CREF.Cli.pureSpqrOf interp) expected pf.inner .preKey coins) st0 =
      (.ok pt, st')) :
    st'.pendingPreKey = false ∧
    (∀ sc1, st'.senderChain = some sc1 →
      Ratchet.clampScalar sc1.ratchetKey.privateKey.bytes = sc1.ratchetKey.privateKey.bytes) ∧
    pf.inner.counter.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps ∧
    pf.inner.pqRatchet ≠ [] ∧
    (((pf.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((pf.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((pf.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree ((pf.baseKey.take 33).drop 1)) ∧
    DY.X25519.isLowOrderKey (pf.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false ∧
    (pf.inner.serialized = pf.message ∧ pf.message.length ≥ 8) ∧
    ∃ ct_wire : HwBytes, pf.kyberCiphertext = some (kyberKey ct_wire) ∧ ct_wire.length = 1568 ∧
      (∀ S : OpaqueSymbolSemantics, S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp →
        pf.inner.verifyMac (sha256CompressFunction interp)
          ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 0)).getD i.val 0#8)⟩⟩
          ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 1)).getD i.val 0#8)⟩⟩
          (bytesToKey32 (TR.trMacKeyBytes (sha256CompressFunction interp)
            (TR.bobSaltSeedBytes interp r S pf ct_wire).1
            (TR.bobSaltSeedBytes interp r S pf ct_wire).2)) = true) ∧
      (∀ S : OpaqueSymbolSemantics, S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp →
        interp aesCbcDecryptSymbol [pf.inner.ciphertext,
          TR.trCipherKeyBytes (sha256CompressFunction interp)
            (TR.bobSaltSeedBytes interp r S pf ct_wire).1
            (TR.bobSaltSeedBytes interp r S pf ct_wire).2,
          (TR.trIvBytes (sha256CompressFunction interp)
            (TR.bobSaltSeedBytes interp r S pf ct_wire).1
            (TR.bobSaltSeedBytes interp r S pf ct_wire).2).take 16] = some pt) := by
  obtain ⟨ct_wire, _, hr0, hct, hct_len, hbase, hmsg, hrem0, hloc0, hrk0, ⟨_, hsc0_eq⟩, hpq0⟩ := hinv
  obtain ⟨hppk, hst'_cl, hctr_le, remIk, sc0, newRk, ck, newPqrState, pqrKey,
    hrem1, hsc0_1, hrc1, hspqr, hmac, hdec⟩ := tryDecryptWithStateW_nil_unpack hr0 hok
  have hrem_eq := Option.some.inj (hrem1.symm.trans hrem0)
  have hsc0_val := Option.some.inj (hsc0_1.symm.trans hsc0_eq)
  set F := sha256CompressFunction interp
  set spkBytes := secretBytes r 2
  set ek := TR.ekBytes pf
  set kdf := TR.pqxdhKdfBytes F (TR.pqxdhIkmBytes
    (TR.dhAgreeBytes interp spkBytes (pubBytes interp (secretBytes r 0)))
    (TR.dhAgreeBytes interp (secretBytes r 1) ek) (TR.dhAgreeBytes interp spkBytes ek)
    (pf.preKeyId.map (fun _ => TR.dhAgreeBytes interp (secretBytes r 6) ek))
    ((kyberDecapsBytes interp r ct_wire).getD []))
  have hsc0_cl : (Ratchet.clampScalar sc0.ratchetKey.privateKey.bytes).toList = clamp spkBytes := by
    rw [hsc0_val]; exact clampScalar_ofFn_clamp_toList hspk_len
  rw [hrk0] at hrc1
  obtain ⟨hlow, hck_eq, hck0_len⟩ := rootCreateChain_ok_bytes_and_not_lowOrder hExt
    (TR.length_hmacWith F _ _) hspk_len hsc0_cl hrc1
  have hseed_eq : ((chainStepN F pf.inner.counter.toNat ck).messageKeys F).seed =
      TR.recvSeedBytes F
        (TR.createChainKeyBytes interp kdf.1 pf.inner.senderRatchetKey.bytes.toList spkBytes)
        pf.inner.counter.toNat := by
    rw [hck_eq]
    exact chainStepN_messageKeys_seed_eq_recvSeedBytes F pf.inner.counter.toNat _ 0 hck0_len
  have hspqr_sem : (Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac F (mlkemOf interp)
        (hmacFnOf interp)).recv
      (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB F (mlkemOf interp)
        (hmacFnOf interp) kdf.2.2 [1#8]) pf.inner.pqRatchet = .ok (newPqrState, pqrKey) := by
    rwa [hpq0, spqrModelOf_eq_hookAuth_of_ext hExt] at hspqr
  have hprk_bss : ∀ S : OpaqueSymbolSemantics,
      S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp →
      CryptoGames.HKDF.hkdfExtract F pqrKey
        ((chainStepN F pf.inner.counter.toNat ck).messageKeys F).seed =
      CryptoGames.HMAC.hmacWith F (TR.bobSaltSeedBytes interp r S pf ct_wire).1
        (TR.bobSaltSeedBytes interp r S pf ct_wire).2 := fun S hS_ck => by
    have hprk := spqr_hkdfExtract_eq_hmacWith_spqrSaltBytes_sem interp S hS_ck pf kdf.2.2
      newPqrState pqrKey ((chainStepN F pf.inner.counter.toNat ck).messageKeys F).seed
      (TR.length_hmacWith F _ _) hspqr_sem
    dsimp only [TR.bobSaltSeedBytes]; rw [hseed_eq] at hprk ⊢; exact hprk
  refine ⟨hppk, hst'_cl, hctr_le,
    spqrV1WithMac_recv_spqrInitB_ok_pqRatchet_ne_nil (TR.length_hmacWith F _ _) hspqr_sem,
    hbase, hlow, hmsg, ct_wire, hct, hct_len, fun S hS_ck => ?_, fun S hS_ck => ?_⟩
  · obtain ⟨_, _, _, hm_key⟩ := generateKeys_eq_trMsgKeys_of_prk F _ pqrKey _ _ (hprk_bss S hS_ck)
    rw [← hm_key, ← hrem_eq, ← hloc0]; exact hmac
  · obtain ⟨hc_key, _, hiv_blk, _⟩ :=
      generateKeys_eq_trMsgKeys_of_prk F _ pqrKey _ _ (hprk_bss S hS_ck)
    rw [← hc_key, ← hiv_blk]; exact hdec

theorem tryDecryptFromRecord_ok_to_emptyAsNone
    {interp : ExternInterpretation} {P : PEParams}
    (hExt : ExternContractsHoldCli interp) (hb : RpkModelHookBridge interp P)
    {expected : Option HwBytes} {msg : SignalMessage} {ty : MessageType}
    {coins : BitVec 256} {st0 st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P) expected msg ty coins st0 =
      (.ok pt, st')) :
    st0.version.toNat = msg.messageVersion.toNat ∧
    Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interp) (Proofs.libsignal.SR.interpW interp)
      (Symbolic.Swarm.CREF.Cli.pureSpqrOf interp) expected msg ty coins) st0 = (.ok pt, st') ∧
    Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interp) (Proofs.libsignal.SR.interpW interp)
      (Symbolic.Swarm.CREF.CliPure.pureSpqrEmptyAsNone (sha256CompressFunction interp) (mlkemOf interp)
        (hmacFnOf interp)) expected msg ty coins) st0 = (.ok pt, st') := by
  rw [tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_rpkBridge hb] at hdec
  obtain ⟨hver, hdecW⟩ := Proofs.libsignal.RngG.R3.tryDecryptFromRecordW_ok_inv hdec
  have hsm := spqrModelOf_eq_hookAuth_of_ext hExt
  exact ⟨hver, hdecW, tryDecryptWithStateW_emptyAsNone_of_spqrV1WithMac_ok hdecW
    (by show _ = (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interp).recvPanics; rw [hsm]; rfl)
    (by show (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interp).recv = _; rw [hsm]) rfl⟩

theorem signalMessage_tryFrom_ok_serialized_and_len
    {codec : SignalMessageProtoCodec} {value : HwBytes} {inner : SignalMessage}
    (hok : SignalMessage.tryFrom codec value = .ok inner) :
    inner.serialized = value ∧ value.length ≥ 8 := by
  unfold SignalMessage.tryFrom at hok
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  split at hok; · cases hok
  rename_i hlen; have hm : macLength = 8 := rfl
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok
  · split at hok
    · rcases hrk : PublicKey.deserialize _ with _ | v
      · rw [hrk] at hok; cases hok
      · rw [hrk] at hok; dsimp only at hok
        split at hok
        · split at hok
          · injection hok with h; subst h; exact ⟨rfl, by omega⟩
          · cases hok
        · cases hok
    · cases hok
  · cases hok

theorem initializeRecipientSession_fields {PQ PQC : Type}
    (spqr : Spqr PQ PQC) (ourId theirId : IdentityKey) (ourSpk : KeyPair) (rk ck pqr : BitVec 256) :
    let st0 := initializeRecipientSession spqr ourId theirId ourSpk rk ck pqr
    st0.sessionVersion = 4#32 ∧ st0.receiverChains = [] ∧ st0.localIdentity = ourId ∧
    st0.remoteIdentity = some theirId ∧ st0.rootKey = rk ∧
    st0.senderChain = some ⟨ourSpk, ⟨ck, 0#32⟩⟩ ∧ st0.pqRatchetState = spqr.init .b2a pqr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem verifyMac_true_imp_bobExpectedMacBytes
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {pf : PreKeyFields} {ct_wire : HwBytes}
    (hp0 : (pubBytes interp (secretBytes r 0)).length = 32)
    (hp1 : (pubBytes interp (secretBytes r 1)).length = 32) (hser : pf.inner.serialized = pf.message)
    (hv : pf.inner.verifyMac (sha256CompressFunction interp)
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 0)).getD i.val 0#8)⟩⟩
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 1)).getD i.val 0#8)⟩⟩
      (bytesToKey32 (TR.trMacKeyBytes (sha256CompressFunction interp)
        (TR.bobSaltSeedBytes interp r S pf ct_wire).1
        (TR.bobSaltSeedBytes interp r S pf ct_wire).2)) = true) :
    TR.bobExpectedMacBytes interp r S pf ct_wire = pf.message.drop (pf.message.length - 8) := by
  set F := sha256CompressFunction interp
  set mk := TR.trMacKeyBytes F (TR.bobSaltSeedBytes interp r S pf ct_wire).1
    (TR.bobSaltSeedBytes interp r S pf ct_wire).2
  have hm_eq := beq_iff_eq.mp (by unfold SignalMessage.verifyMac at hv; rwa [hser] at hv)
  have hser_ec : ∀ {b : HwBytes}, b.length = 32 →
      (IdentityKey.mk ⟨List.Vector.ofFn (n := 32) (fun i => b.getD i.val 0#8)⟩).serialize =
        ecKey b := fun {b} hb => by
    unfold IdentityKey.serialize PublicKey.serialize djbType ecKey
    have htl : (List.Vector.ofFn (n := 32) (fun i => b.getD i.val 0#8)).toList = b := by
      rw [List.Vector.toList_ofFn]; apply List.ext_getElem (by rw [List.length_ofFn, hb])
      intro j _ hj2
      rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
    rw [htl]; rfl
  unfold CryptoGames.LibsignalSession.computeMac CryptoGames.HMAC.hmacSha256Trunc8 at hm_eq
  rw [show ∀ a b : IdentityKey, (CryptoGames.LibsignalSession.macIds a b).toList =
        a.serialize ++ b.serialize from fun _ _ => rfl,
    Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 mk
      (TR.length_hmacWith F _ _),
    hser_ec hp0, hser_ec hp1,
    show CryptoGames.HMAC.hmacWith = ByteSpecs.hmacWith from rfl] at hm_eq
  dsimp only [TR.bobExpectedMacBytes, TR.bobSaltSeedBytes]
  simpa [TR.computeMacBytes, macLength, List.append_assoc, F, mk, TR.bobSaltSeedBytes] using hm_eq

theorem keyPairOf_bytesToVec_privateKey_eq_ofFn (C : Crypto) {b : HwBytes} (hb : b.length = 32) :
    (keyPairOf C (Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 b)).privateKey.bytes =
      List.Vector.ofFn (fun i => (clamp b).getD i.val 0#8) := by
  apply vector_eq_ofFn_getD_of_toList_eq; unfold keyPairOf
  rw [Proofs.libsignal.RngG.CliPure.DecCrypto.clampScalar_toList_eq_clamp_toList,
      bytesToVec_toList_of_len hb]

/-- Establishes `AcceptSt0ModelInvs` and the clamped sender-chain private-key invariant for
`initializeRecipientSession`. -/
theorem acceptSt0ModelInvs_of_initializeRecipientSession
    {PQC : Type} (spqr : Spqr HwBytes PQC)
    {interp : ExternInterpretation} {r : ProtocolSetup} {p : PreKeyFields}
    {ourId theirId : IdentityKey} {ourSpk : KeyPair}
    {rk0 ck0 pqr0 ct_wire : HwBytes}
    (hct : p.kyberCiphertext = some (kyberKey ct_wire)) (hct_len : ct_wire.length = 1568)
    (hbase : ((p.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((p.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((p.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree ((p.baseKey.take 33).drop 1))
    (hmsg : p.inner.serialized = p.message ∧ p.message.length ≥ 8)
    (htheir : theirId =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 0)).getD i.val 0#8)⟩⟩)
    (hour : ourId =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp (secretBytes r 1)).getD i.val 0#8)⟩⟩)
    (hspk_priv : ourSpk.privateKey.bytes =
      List.Vector.ofFn (fun i => (clamp (secretBytes r 2)).getD i.val 0#8))
    (hkdf :
      let F := sha256CompressFunction interp
      let dh1 := TR.dhAgreeBytes interp (secretBytes r 2) (pubBytes interp (secretBytes r 0))
      let dh2 := TR.dhAgreeBytes interp (secretBytes r 1) (TR.ekBytes p)
      let dh3 := TR.dhAgreeBytes interp (secretBytes r 2) (TR.ekBytes p)
      let dh4 := p.preKeyId.map (fun _ => TR.dhAgreeBytes interp (secretBytes r 6) (TR.ekBytes p))
      let ss := (kyberDecapsBytes interp r ct_wire).getD []
      let kdf := TR.pqxdhKdfBytes F (TR.pqxdhIkmBytes dh1 dh2 dh3 dh4 ss)
      rk0 = kdf.1 ∧ ck0 = kdf.2.1 ∧
      spqr.init .b2a (bytesToKey32 pqr0) = spqrInitOf interp kdf.2.2 [1#8]) :
    let st0 := initializeRecipientSession spqr ourId theirId ourSpk (bytesToKey32 rk0)
      (bytesToKey32 ck0) (bytesToKey32 pqr0)
    AcceptSt0ModelInvs interp r p st0 ∧
    (∀ sc, st0.senderChain = some sc →
      sc.ratchetKey.privateKey.bytes =
        List.Vector.ofFn (fun i => (clamp (secretBytes r 2)).getD i.val 0#8)) := by
  intro st0
  obtain ⟨hv, hrc, hloc, hrem, hrk_st0, hsc_st0, hpq_st0⟩ :=
    initializeRecipientSession_fields spqr ourId theirId ourSpk (bytesToKey32 rk0)
      (bytesToKey32 ck0) (bytesToKey32 pqr0)
  dsimp only at hkdf; obtain ⟨hrk_eq, hck_eq, hpq_eq⟩ := hkdf
  refine ⟨⟨ct_wire, hv, hrc, hct, hct_len, hbase, hmsg, hrem.trans (congrArg some htheir),
      hloc.trans hour, hrk_st0.trans (congrArg bytesToKey32 hrk_eq), ⟨ourSpk.publicKey, ?_⟩,
      hpq_st0.trans hpq_eq⟩,
    fun sc hsc => by
      change st0.senderChain = some sc at hsc; rw [hsc_st0] at hsc
      injection hsc with hsc'; rw [← hsc']; exact hspk_priv⟩
  change st0.senderChain = _; rw [hsc_st0, hck_eq]
  rcases ourSpk with ⟨pub, ⟨bytes⟩⟩; dsimp only at hspk_priv; subst hspk_priv; rfl

theorem spqrPq_init_b2a_eq_spqrInitOf
    {interp : ExternInterpretation} {P : PEParams} (hagree : ModelAgree interp P)
    (hmlkem : mlkemOf interp = P.Q.K)
    (hhmac : hmacFnOf interp = Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha P.C.F)
    {pqr : HwBytes} (hpqr : pqr.length = 32) :
    (pqxdhSpqrSession P).init .b2a (bytesToKey32 pqr) = spqrInitOf interp pqr [1#8] := by
  unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    CryptoVerification.LibsignalSpqrV1.spqrV1Init
    CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor
    spqrInitOf Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB
  dsimp only
  rw [show Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? [1#8] = some .b2a from rfl,
    hhmac, hmlkem, ← hagree.1, Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
  dsimp only [CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
    CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection]
  rw [Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 pqr hpqr]
  rfl

end Symbolic.Swarm.CREF.Cli.Slots
