/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (CliSpecDirReadEquivTotal, wkgAdv in hopA_keygen_to_projCoinLogged)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
-- proof-setup: allow-public-import (cliPqExpProjCoinLogged, sendTapesOfInputs in hopA_keygen_to_projCoinLogged)
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
public import VCVio.EvalDist.EvalDistEq
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
import Computational.Proofs.LibsignalCli.Keygen.TapeCoupling
import Computational.Proofs.LibsignalCli.CliCapsCompleteness
import Computational.Proofs.LibsignalCli.CliPqRetainedDirEq
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.Entry.CliPqEntryBridges
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.SpecLemmas.Game.StatementPq
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession

/-!
# Hop A3 & Composed Hop A (`DirBridgeHopA3`): `keygenLazyModelExpCoinLogged` → `cliPqExpProjCoinLogged (wkgAdv A)`

Proves `hopA_keygen_to_projCoinLogged` by composing
`DirBridgeHopA.hopA012_flagged_sendTapes_eq_lazyModelCoinLogged` with Hop A3
(`keygenLazyModelExpCoinLogged =ᵈ cliPqExpProjCoinLogged (wkgAdv S ℓ qStart A)`), established via
synchronous clamping (`liftKst`), `±1` pre-key ID shifting, and `regId` / `RecordExtras` /
`PreKey↔Whisper` wire bisimulation over `A.run` bounded by `qStart` `startDR` queries (`hA.2.1`).
-/

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3

open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey SignalMessage)
open _root_.CryptoGames.Ratchet (padOrTruncatePlain)
open _root_.CryptoGames.RFC7748 (x25519DecT x25519EncT)
open _root_.CryptoGames.SM (ConfigR GameState)
open _root_.CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1 (coinBytes coinBytes_length)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Fixed64Field encodeProto3Uint32Field
)
open CryptoVerification.E2E (
  BHDrvMode BinState Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  ModelDriverInstance ModelDriverInstanceMeta ModelDriverState PEParams PreKeyBundleFields
  RecordExtras SetupMatchesKeygen allTestedSessionsFresh appendInitiateTape bhAlignTransForBob
  bhDecodePreKeyMsgE bhExpectedPreKeyMsg bhHdrOfPreKeyMsg bhIsBobRecvSMQuery bhNoExtWithSpqr
  bhPartneredInTransitA bhPartneredInnerBytes bhSmDefaultWithSpqr cliKeygenLenOk
  cliOracleImplRM cliPqxdhExpFlaggedWithKeygen djbKey encodeRecordUnderExtras keyPairOf
  kyberKey liftQueryImplStateT2 liftStateT modelPrimsWithKeygen smSchemeCoinLogged toU8 u8Vec
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh CliSpecPqxdhKeygen PqParty PqStep PqxdhPartyInSpecDomain addressFile
  baseKeysBytes encodeDir fileCapBytes keygenTapeLen kyberRecordBytes le32 msgTypePreKey
  msgTypeWhisper oneTimeRecordBytes partyAddress pqInitModel pqKeygenModel pqRecvPrekeyModel
  pqRecvWhisperModel pqSendModel realPEParams realPEParamsWithKeygen signedRecordBytes textBytes
)
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open Computational.Proofs.LibsignalCli.CliCapsCompleteness (
  honest_send_ciphertext_le_stdinCap
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  BHDrvMCoinLogged CoinLogM cliDrvImplCoinLogged cliDrvSMCoinLogged cliPqExpProjCoinLogged
  cliRunStdSMCoinLogged cliStepLocalSMCoinLogged sendTapesOfInputs
)
open Computational.Proofs.LibsignalCli.Oom.Faithful (instLawfulMonadWriterTList)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  CliSpecDirReadEquivTotal WkgInstMeta WkgState bv256LowU32 clampScalar25519_32
  guardPromoteWkg keygenExtrasA keygenExtrasB rewrapSessionRecord
  rewrapSessionRecord_encodeRecordUnderExtras shiftBundleDown shiftBundleUp shiftHdrDown
  shiftHdrUp stepWkgMirrorNonInit translateKeyIndQDown translateKeyIndRUp wkgAdv wkgHandle
  wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.TapeCoupling (
  clamping_invariance_realCrypto_xeddsa
)
open LibsignalBinary.UntrustedSpecs.SignalSession (pqKeygenModel_inSpecDomain)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA (
  KgModDriverState KgModDrvM KgModInst KgModPartyState bhDecodePreKeyMsgE_eq_some_imp_kg
  bhDecodePreKeyMsgE_head_ne_kg bhDecodePreKeyMsgE_wirePrekey_kg clampScalar25519_32_vecU8
  clampScalar_get_a2 hopA012_flagged_sendTapes_eq_lazyModelCoinLogged
  keygenLazyModelExpCoinLogged kgLazyDrvImpl kgLazyDrvKeygenKiM kgModAcceptNoOpkM
  kgModAcceptOpkM kgModConfigSpkS kgModDriverSomeInstanceWon kgModDrvCtl kgModDrvGuard
  kgModDrvInstClean kgModDrvKeygenStartM kgModDrvMirror kgModDrvSM kgModInit kgModInitiateM
  kgModInstIkACorrupted kgModMetaAfterSM kgModReceive kgModRecv kgModRecvModel kgModRunStdSM
  kgModScheme kgModSend kgModStepLocalSM kgWriterT_run_bind kgWriterT_run_liftM
  kgWriterT_run_liftM_bind kgWriterT_run_map_liftM_pure_bind kgWriterT_run_pure
  kgWriterT_run_tell_bind modelPrimsWithKeygen_sigSign norm_addressFile norm_baseKeysFile
  prost_key_lt128_kg simulateQ_twoState_coinLogged_cps st2_run_bind st2_run_get_bind
  st2_run_liftQueryImplStateT2_bhNoExt_bind st2_run_lift_get_bind st2_run_lift_liftStateT_bind
  st2_run_lift_prob st2_run_lift_prob_bind st2_run_lift_set_bind st2_run_modify_bind
  st2_run_set_bind stateT_run_lift_bind_kg
)

/-! ## 4. Hop A3: Synchronous Clamping, `±1` ID & Wire Bisimulation -/

private noncomputable abbrev X_a3 := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
private noncomputable abbrev P_a3 := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
private abbrev CliSpec (S : Setup) (ℓ : ℕ) := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)
private abbrev SmSpec (ℓ : ℕ) := CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)

private theorem list_find?_map_pred {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (hp : ∀ a, p (f a) = q a) (l : List α) : (l.map f).find? p = (l.find? q).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons, hp]
    cases q hd <;> [exact ih; rfl]

private theorem list_find?_cons_ne_of_any_false {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k k' : α} {v : β}
    (hnot : l.any (fun (a, _) => a == k) = false)
    (hf : l.find? (fun (a, _) => a == k') = some (k', v)) : (k == k') = false := by
  by_contra h
  have heq : k = k' := beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h)
  have hany : l.any (fun (a, _) => a == k) = true :=
    List.any_eq_true.mpr ⟨(k', v), List.mem_of_find?_eq_some hf, by simp [heq]⟩
  rw [hany] at hnot
  cases hnot

private theorem list_any_iff_of_len {α β : Type} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length) {p₁ : α → Bool} {p₂ : β → Bool}
    (h : ∀ j (hj : j < l₂.length), p₁ (l₁[j]'(by omega)) = p₂ (l₂[j]'hj)) :
    l₁.any p₁ = l₂.any p₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hp⟩
    exact ⟨l₂[j]'(by omega), ⟨j, by omega, rfl⟩, (h j (by omega)).symm.trans hp⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, hp⟩
    exact ⟨l₁[j]'(by omega), ⟨j, by omega, rfl⟩, (h j hj).trans hp⟩

/-! ### 4.1 Clamping, `UInt32` ±1 shift, and `PreKeyMessageFields` length helpers -/

private theorem clampScalar_idem_a3 (v : List.Vector (BitVec 8) 32) :
    CryptoGames.Ratchet.clampScalar (CryptoGames.Ratchet.clampScalar v) =
      CryptoGames.Ratchet.clampScalar v := by
  apply List.Vector.ext
  intro i
  rw [clampScalar_get_a2, clampScalar_get_a2]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, clampScalar_get_a2]
    ext j hj : 1
    simp only [BitVec.getElem_and]
    generalize (v.get 0)[j] = bit
    revert bit j hj
    decide
  · by_cases h31 : i = 31
    · subst h31
      have h31_0 : ¬((31 : Fin 32) = 0) := by decide
      simp only [h31_0, ↓reduceIte, clampScalar_get_a2]
      ext j hj : 1
      simp only [BitVec.getElem_or, BitVec.getElem_and]
      generalize (v.get 31)[j] = bit
      revert bit j hj
      decide
    · simp only [h0, h31, ↓reduceIte, clampScalar_get_a2]

private theorem keyPairOf_clampScalar_a3 (C : Crypto) (v : List.Vector (BitVec 8) 32) :
    keyPairOf C (CryptoGames.Ratchet.clampScalar v) = keyPairOf C v := by
  unfold keyPairOf
  rw [clampScalar_idem_a3]

private theorem clampScalar25519_32_eq_vecU8_clamp_a3 (sk : SignalPqxdh.Bytes) (h : sk.length = 32) :
    clampScalar25519_32 sk =
      CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (u8Vec 32 sk)) := by
  conv_lhs => rw [← CryptoVerification.E2E.vecU8_u8Vec_of_len h]
  exact clampScalar25519_32_vecU8 (u8Vec 32 sk)

private theorem u8Vec_clampScalar25519_32_a3 (sk : SignalPqxdh.Bytes) (h : sk.length = 32) :
    u8Vec 32 (clampScalar25519_32 sk) = CryptoGames.Ratchet.clampScalar (u8Vec 32 sk) := by
  rw [clampScalar25519_32_eq_vecU8_clamp_a3 sk h, CryptoVerification.E2E.u8Vec_vecU8_eq]

private theorem modelPrimsWithKeygen_x25519_clamp32_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (sk pk : SignalPqxdh.Bytes) : P_a3.x25519 (clampScalar25519_32 sk) pk = P_a3.x25519 sk pk := by
  unfold clampScalar25519_32
  split_ifs
  · exact hP.x25519_clamp sk pk
  · rfl

private theorem modelPrimsWithKeygen_x25519Base_clamp32_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (sk : SignalPqxdh.Bytes) : P_a3.x25519Base (clampScalar25519_32 sk) = P_a3.x25519Base sk := by
  unfold clampScalar25519_32
  split_ifs
  · exact hP.x25519Base_clamp sk
  · rfl

private theorem modelPrimsWithKeygen_sigSign_clamp32_a3 (sk msg r : SignalPqxdh.Bytes)
    (h : sk.length = 32) : P_a3.sigSign (clampScalar25519_32 sk) msg r = P_a3.sigSign sk msg r := by
  rw [modelPrimsWithKeygen_sigSign, clampScalar25519_32_eq_vecU8_clamp_a3 sk h,
    (clamping_invariance_realCrypto_xeddsa (u8Vec 32 sk) (u8Vec 32 sk) msg r).2.2,
    CryptoVerification.E2E.vecU8_u8Vec_of_len h]

private theorem u32_sub_add_one_a3 (x : UInt32) : (x - 1) + 1 = x :=
  UInt32.eq_of_toBitVec_eq (BitVec.sub_add_cancel x.toBitVec 1#32)

private theorem u32_add_sub_one_a3 (x : UInt32) : (x + 1) - 1 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have := x.toBitVec.isLt
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem u32_add_one_eq_iff_a3 (a b : UInt32) : (a + 1 == b + 1) = (a == b) := by
  cases h : (a == b)
  · refine beq_eq_false_iff_ne.mpr fun heq => (beq_eq_false_iff_ne.mp h) ?_
    have := congrArg (· - 1) heq
    simpa only [u32_add_sub_one_a3] using this
  · have := beq_iff_eq.mp h
    subst this
    simp

private theorem u32_ofNat_add_one_a3 (n : Nat) : UInt32.ofNat (n + 1) = UInt32.ofNat n + 1 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt32.toBitVec_ofNat, UInt32.toBitVec_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem u32_sub_one_eq_ofNat_iff_a3 (x : UInt32) (n : Nat) :
    (x - 1 == UInt32.ofNat n) = (x == UInt32.ofNat (n + 1)) := by
  rw [← u32_add_one_eq_iff_a3 (x - 1) (UInt32.ofNat n), u32_sub_add_one_a3, u32_ofNat_add_one_a3]

private theorem shiftHdrUp_down_a3 (h : SignalPqxdh.HandshakeHdr) :
    shiftHdrUp (shiftHdrDown h) = h := by
  cases h with | mk _ _ _ opk _ _ =>
    simp only [shiftHdrUp, shiftHdrDown, u32_sub_add_one_a3]
    congr 1
    cases opk <;> simp

private theorem shiftBundleUp_down_a3 (b : SignalPqxdh.PreKeyBundleInput) :
    shiftBundleUp (shiftBundleDown b) = b := by
  cases b with | mk _ _ _ _ opk _ _ _ =>
    simp only [shiftBundleUp, shiftBundleDown, u32_sub_add_one_a3]
    congr 1
    cases opk <;> simp

private theorem prost_varint_len_le5_a3 (n : ℕ) (hn : n < 2 ^ 32) :
    (CryptoGames.LibsignalSessionApi.Prost.varint n).length ≤ 5 := by
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  split_ifs
  · simp
  simp only [List.length_cons]
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  split_ifs
  · simp
  simp only [List.length_cons]
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  split_ifs
  · simp
  simp only [List.length_cons]
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  split_ifs
  · simp
  simp only [List.length_cons]
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  have hlt : n / 128 / 128 / 128 / 128 < 128 := by omega
  simp [hlt]

private theorem preKeyMsgFields_wire_len_le_a3 (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hin : m.inner.length < 2 ^ 32) :
    (CryptoVerification.E2E.wirePrekey :: m.bytes).length ≤ m.inner.length + 1717 := by
  have hu : ∀ (tag : ℕ) (_ : 8 * tag < 128) (v : Option (BitVec 32)),
      (CryptoGames.LibsignalSessionApi.Prost.uint32Field tag v).length ≤ 6 := by
    intro tag ht v
    cases v with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
    | some x =>
        unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
        rw [prost_key_lt128_kg tag 0 (by omega)]
        simp only [List.length_append, List.length_singleton]
        have := prost_varint_len_le5_a3 x.toNat x.isLt
        omega
  have hbf : ∀ (tag : ℕ) (_ : 8 * tag + 2 < 128) (bs : Bytes) (_ : bs.length < 2 ^ 32),
      (CryptoGames.LibsignalSessionApi.Prost.bytesField tag (some bs)).length ≤ bs.length + 6 := by
    intro tag ht bs hbs
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [prost_key_lt128_kg tag 2 ht]
    simp only [List.length_append, List.length_singleton]
    have := prost_varint_len_le5_a3 bs.length hbs
    omega
  unfold CryptoVerification.E2E.PreKeyMessageFields.bytes
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
  simp only [List.length_cons, List.length_append]
  have hf1 := hu 1 (by omega) m.opkId
  have hf5 := hu 5 (by omega) (some m.regId)
  have hf6 := hu 6 (by omega) (some m.spkId)
  have hf7 := hu 7 (by omega) (some m.kpkId)
  have hdjb : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := by simp [djbKey]
  have hkyb : ∀ v : List.Vector (BitVec 8) 1568, (kyberKey v).length = 1569 := by simp [kyberKey]
  have hf2 := hbf 2 (by omega) (djbKey m.baseKey) (by rw [hdjb]; omega)
  have hf3 := hbf 3 (by omega) (djbKey m.idPub) (by rw [hdjb]; omega)
  have hf4 := hbf 4 (by omega) m.inner hin
  have hf8 := hbf 8 (by omega) (kyberKey m.kyberCt) (by rw [hkyb]; omega)
  rw [hdjb] at hf2 hf3
  rw [hkyb] at hf8
  omega

private theorem whisper_inner_len_le_preKey_wire_a3
    (m : CryptoVerification.E2E.PreKeyMessageFields) :
    (CryptoVerification.E2E.wireWhisper :: m.inner).length ≤
      (CryptoVerification.E2E.wirePrekey :: m.bytes).length := by
  unfold CryptoVerification.E2E.PreKeyMessageFields.bytes
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
    CryptoGames.LibsignalSessionApi.Prost.bytesField
  simp only [List.length_cons, List.length_append]
  omega

/-! ### 4.2 Functional `liftKst` and `KeyInd` invariance lemmas -/

private def liftPrinEntry (e : SignalPqxdh.PrincipalEntry) : SignalPqxdh.PrincipalEntry :=
  { e with secIKA0 := clampScalar25519_32 e.secIKA0, secIKAsign := clampScalar25519_32 e.secIKAsign }

private def liftSpkEntry (e : SignalPqxdh.SpkBundleEntry) : SignalPqxdh.SpkBundleEntry :=
  { e with spkSk := clampScalar25519_32 e.spkSk }

private def liftOpkEntry (e : SignalPqxdh.OpkEntry) : SignalPqxdh.OpkEntry :=
  { e with opkSk := clampScalar25519_32 e.opkSk }

private def liftInitEntry {S : Setup} (e : SignalPqxdh.KeyIndInitiatorEntry S) :
    SignalPqxdh.KeyIndInitiatorEntry S := { e with hdr := shiftHdrUp e.hdr }

private def liftRespEntry {S : Setup} (e : SignalPqxdh.KeyIndRespEntry S) :
    SignalPqxdh.KeyIndRespEntry S := { e with hdr := shiftHdrUp e.hdr }

private def liftKst {S : Setup} (st : SignalPqxdh.KeyIndState S) : SignalPqxdh.KeyIndState S :=
  { st with
    principals := st.principals.map fun (idx, e) => (idx, liftPrinEntry e)
    spkBundles := st.spkBundles.map fun (idx, e) => (idx, liftSpkEntry e)
    opkEntries := st.opkEntries.map fun (idx, e) => (idx, liftOpkEntry e)
    sessions := st.sessions.map liftInitEntry
    respSessions := st.respSessions.map liftRespEntry
    seenKyberBaseKeys := st.seenKyberBaseKeys.map fun (k, pqId, sId, ek) =>
      (k, pqId + 1, sId + 1, ek) }

private theorem findHonestPrincipal_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (ikB : SignalPqxdh.Bytes) :
    SignalPqxdh.findHonestPrincipal P (liftKst st).principals ikB =
      (SignalPqxdh.findHonestPrincipal P st.principals ikB).map fun (k, e) => (k, liftPrinEntry e) :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.principals

private theorem resolveSigPk_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (ikB : SignalPqxdh.Bytes) :
    SignalPqxdh.resolveSigPk P (liftKst st).principals ikB =
      SignalPqxdh.resolveSigPk P st.principals ikB := by
  unfold SignalPqxdh.resolveSigPk
  rw [findHonestPrincipal_liftKst]
  cases SignalPqxdh.findHonestPrincipal P st.principals ikB <;> rfl

private theorem isHonestUncorruptedPeer_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (ikB : SignalPqxdh.Bytes) :
    SignalPqxdh.isHonestUncorruptedPeer P (liftKst st).principals ikB =
      SignalPqxdh.isHonestUncorruptedPeer P st.principals ikB := by
  unfold SignalPqxdh.isHonestUncorruptedPeer
  rw [findHonestPrincipal_liftKst]
  cases SignalPqxdh.findHonestPrincipal P st.principals ikB <;> rfl

private theorem koskSenderOk_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (ikAPk : SignalPqxdh.Bytes) :
    SignalPqxdh.koskSenderOk P (liftKst st).principals (liftKst st).advKeys ikAPk =
      SignalPqxdh.koskSenderOk P st.principals st.advKeys ikAPk := by
  unfold SignalPqxdh.koskSenderOk SignalPqxdh.isGameIdKey
  rw [findHonestPrincipal_liftKst]
  cases SignalPqxdh.findHonestPrincipal P st.principals ikAPk <;> rfl

private theorem koskBundleOk_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (bnd : SignalPqxdh.PreKeyBundleInput) :
    SignalPqxdh.koskBundleOk P (liftKst st).principals (liftKst st).spkBundles
        (liftKst st).opkEntries (liftKst st).advKeys (shiftBundleUp bnd) =
      SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bnd := by
  have hId : SignalPqxdh.isGameIdKey P (liftKst st).principals bnd.ikB =
      SignalPqxdh.isGameIdKey P st.principals bnd.ikB := by
    unfold SignalPqxdh.isGameIdKey
    rw [findHonestPrincipal_liftKst]
    cases SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB <;> rfl
  have hSpk : SignalPqxdh.isGameSpk P (liftKst st).spkBundles bnd.spkB =
      SignalPqxdh.isGameSpk P st.spkBundles bnd.spkB := by
    unfold SignalPqxdh.isGameSpk liftKst
    simp only [List.any_map]
    congr 1
  have hOpk : ∀ pk, SignalPqxdh.isGameOpk P (liftKst st).opkEntries pk =
      SignalPqxdh.isGameOpk P st.opkEntries pk := fun pk => by
    unfold SignalPqxdh.isGameOpk liftKst
    simp only [List.any_map]
    congr 1
  unfold SignalPqxdh.koskBundleOk shiftBundleUp
  dsimp only
  rw [hId, hSpk]
  cases bnd.opkB? with
  | none => rfl
  | some _ =>
    simp only [Option.map_some, hOpk]
    rfl

private theorem checkBundleProvenance_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (bnd : SignalPqxdh.PreKeyBundleInput) :
    SignalPqxdh.checkBundleProvenance P (liftKst st).principals (liftKst st).spkBundles
        (liftKst st).opkEntries (shiftBundleUp bnd) =
      SignalPqxdh.checkBundleProvenance P st.principals st.spkBundles st.opkEntries bnd := by
  unfold SignalPqxdh.checkBundleProvenance shiftBundleUp
  dsimp only
  rw [findHonestPrincipal_liftKst]
  cases SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB with
  | none => rfl
  | some p =>
      dsimp only [Option.map_some, liftKst]
      simp only [List.any_map]
      cases bnd.opkB? <;> rfl

private theorem keyIndPartnerRandKey?_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) (s : SignalPqxdh.KeyIndInitiatorEntry S) :
    SignalPqxdh.keyIndPartnerRandKey? P (liftKst st).respSessions (liftInitEntry s) =
      SignalPqxdh.keyIndPartnerRandKey? P st.respSessions s := by
  unfold SignalPqxdh.keyIndPartnerRandKey? liftKst
  dsimp only
  rw [list_find?_map_pred liftRespEntry _ (SignalPqxdh.keyIndPartner P s) (fun _ => rfl)]
  cases st.respSessions.find? (SignalPqxdh.keyIndPartner P s) <;> rfl

private theorem checkAndMarkKyberBaseKeySeen_liftKst
    (l : List (Nat × SignalPqxdh.KeyId × SignalPqxdh.KeyId × SignalPqxdh.Bytes))
    (k : Nat) (pqId sId : SignalPqxdh.KeyId) (ek : SignalPqxdh.Bytes) :
    SignalPqxdh.checkAndMarkKyberBaseKeySeen
        (l.map fun (k', p', s', e') => (k', p' + 1, s' + 1, e')) k (pqId + 1) (sId + 1) ek =
      let res := SignalPqxdh.checkAndMarkKyberBaseKeySeen l k pqId sId ek
      (res.1, res.2.map fun (k', p', s', e') => (k', p' + 1, s' + 1, e')) := by
  have hmem : ((l.map fun (k', p', s', e') => (k', p' + 1, s' + 1, e')).contains
      (k, pqId + 1, sId + 1, ek)) = l.contains (k, pqId, sId, ek) := by
    induction l with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨k', p', s', e'⟩
        simp only [List.map_cons, List.contains_cons]
        have heq : ((k, pqId + 1, sId + 1, ek) == (k', p' + 1, s' + 1, e')) =
            ((k, pqId, sId, ek) == (k', p', s', e')) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, hp, hs, rfl⟩
            have hp' := congrArg (· - 1) hp
            rw [u32_add_sub_one_a3, u32_add_sub_one_a3] at hp'
            have hs' := congrArg (· - 1) hs
            rw [u32_add_sub_one_a3, u32_add_sub_one_a3] at hs'
            exact ⟨rfl, hp', hs', rfl⟩
          · rintro ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩
        rw [heq, ih]
  unfold SignalPqxdh.checkAndMarkKyberBaseKeySeen
  dsimp only
  rw [hmem]
  cases l.contains (k, pqId, sId, ek) <;> rfl

private theorem isKeyIndSessionTestable_liftKst {S : Setup} (st : SignalPqxdh.KeyIndState S)
    (sid : SignalPqxdh.SessionId S) :
    SignalPqxdh.isKeyIndSessionTestable (liftKst st) sid =
      SignalPqxdh.isKeyIndSessionTestable st sid := by
  unfold SignalPqxdh.isKeyIndSessionTestable
  rw [show (liftKst st).sessions.find? (fun e => e.sid == sid) =
        (st.sessions.find? (fun e => e.sid == sid)).map liftInitEntry from
        list_find?_map_pred _ _ _ (fun _ => rfl) _,
      show (liftKst st).respSessions.find? (fun e => e.sid == sid) =
        (st.respSessions.find? (fun e => e.sid == sid)).map liftRespEntry from
        list_find?_map_pred _ _ _ (fun _ => rfl) _]
  cases st.sessions.find? (fun e => e.sid == sid) with
  | some _ => rfl | none => cases st.respSessions.find? (fun e => e.sid == sid) <;> rfl

private theorem allTestedSessionsFresh_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) :
    allTestedSessionsFresh P (liftKst st) = allTestedSessionsFresh P st := by
  have hSpkRev : ∀ pk, SignalPqxdh.isSpkRevealed P (liftKst st).spkBundles pk =
      SignalPqxdh.isSpkRevealed P st.spkBundles pk := fun pk => by
    unfold SignalPqxdh.isSpkRevealed liftKst
    simp only [List.any_map]
    congr 1
  have hClause : ∀ s : SignalPqxdh.KeyIndInitiatorEntry S,
      SignalPqxdh.keyIndInitCorruptionClause P true (liftKst st).principals
        (liftKst st).spkBundles (liftInitEntry s) =
      SignalPqxdh.keyIndInitCorruptionClause P true st.principals st.spkBundles s := fun s => by
    unfold SignalPqxdh.keyIndInitCorruptionClause liftInitEntry
    dsimp only
    rw [isHonestUncorruptedPeer_liftKst, hSpkRev]
  have hInit : ∀ s : SignalPqxdh.KeyIndInitiatorEntry S,
      SignalPqxdh.isKeyIndInitStillFresh P true (liftKst st).principals
        (liftKst st).spkBundles (liftKst st).respSessions (liftInitEntry s) =
      SignalPqxdh.isKeyIndInitStillFresh P true st.principals st.spkBundles st.respSessions s := fun s => by
    unfold SignalPqxdh.isKeyIndInitStillFresh
    rw [hClause]
    dsimp only [liftKst, liftInitEntry]
    simp only [List.all_map]
    congr 1
  have hResp : ∀ r : SignalPqxdh.KeyIndRespEntry S,
      SignalPqxdh.isKeyIndRespStillFresh P true (liftKst st).principals
        (liftKst st).spkBundles (liftKst st).sessions (liftRespEntry r) =
      SignalPqxdh.isKeyIndRespStillFresh P true st.principals st.spkBundles st.sessions r := fun r => by
    unfold SignalPqxdh.isKeyIndRespStillFresh
    have hany : ((liftKst st).sessions.any fun s => SignalPqxdh.keyIndPartner P s (liftRespEntry r)) =
        st.sessions.any fun s => SignalPqxdh.keyIndPartner P s r := by
      unfold liftKst
      dsimp only
      rw [List.any_map]
      rfl
    have hall : ((liftKst st).sessions.all fun s =>
          !(SignalPqxdh.keyIndPartner P s (liftRespEntry r)) ||
          (!s.revealed && SignalPqxdh.keyIndInitCorruptionClause P true
            (liftKst st).principals (liftKst st).spkBundles s)) =
        st.sessions.all fun s => !(SignalPqxdh.keyIndPartner P s r) ||
          (!s.revealed && SignalPqxdh.keyIndInitCorruptionClause P true st.principals st.spkBundles s) := by
      conv_lhs => simp only [liftKst, List.all_map]
      congr 1
      funext s
      simp only [Function.comp_apply]
      have hc := hClause s
      dsimp only [liftKst] at hc
      rw [hc]
      rfl
    rw [hany, hall, isHonestUncorruptedPeer_liftKst, hSpkRev]
    rfl
  unfold allTestedSessionsFresh
  have h1 : (liftKst st).sessions.all (fun s => !s.tested || SignalPqxdh.isKeyIndInitStillFresh P true
      (liftKst st).principals (liftKst st).spkBundles (liftKst st).respSessions s) =
      st.sessions.all (fun s => !s.tested || SignalPqxdh.isKeyIndInitStillFresh P true
      st.principals st.spkBundles st.respSessions s) := by
    conv_lhs => unfold liftKst; dsimp only; rw [List.all_map]
    congr 1
    funext s
    simp only [Function.comp_apply]
    have hi := hInit s
    dsimp only [liftKst] at hi
    rw [hi]
    rfl
  have h2 : (liftKst st).respSessions.all (fun r => !r.tested || SignalPqxdh.isKeyIndRespStillFresh P true
      (liftKst st).principals (liftKst st).spkBundles (liftKst st).sessions r) =
      st.respSessions.all (fun r => !r.tested || SignalPqxdh.isKeyIndRespStillFresh P true
      st.principals st.spkBundles st.sessions r) := by
    conv_lhs => unfold liftKst; dsimp only; rw [List.all_map]
    congr 1
    funext r
    simp only [Function.comp_apply]
    have hr := hResp r
    dsimp only [liftKst] at hr
    rw [hr]
    rfl
  rw [h1, h2]

private theorem model_acceptKeys_clamp_shift_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (inp : SignalPqxdh.AcceptKeysInput) :
    SignalPqxdh.Model.acceptKeys P_a3
      { inp with
        ikBSk := clampScalar25519_32 inp.ikBSk
        spkBSk := clampScalar25519_32 inp.spkBSk
        opkBSk? := inp.opkBSk?.map clampScalar25519_32
        hdr := shiftHdrUp inp.hdr } =
      SignalPqxdh.Model.acceptKeys P_a3 inp := by
  unfold SignalPqxdh.Model.acceptKeys
  dsimp only [shiftHdrUp]
  rw [modelPrimsWithKeygen_x25519_clamp32_a3 hP, modelPrimsWithKeygen_x25519_clamp32_a3 hP,
    modelPrimsWithKeygen_x25519_clamp32_a3 hP]
  cases inp.hdr.opkId? <;> cases inp.opkBSk? <;>
    (simp only [Option.map_none, Option.map_some, modelPrimsWithKeygen_x25519_clamp32_a3 hP]; rfl)

private theorem recordKeyIndResp_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (r : SignalPqxdh.KeyIndRespEntry S) (kst : SignalPqxdh.KeyIndState S) :
    (SignalPqxdh.recordKeyIndResp S P (liftRespEntry r)).run (liftKst kst) =
      (fun (u, st') => (u, liftKst st')) <$> (SignalPqxdh.recordKeyIndResp S P r).run kst := by
  unfold SignalPqxdh.recordKeyIndResp
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [show (liftKst kst).sessions.find? (fun s => SignalPqxdh.keyIndPartner P s (liftRespEntry r)) =
    (kst.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r)).map liftInitEntry from
    list_find?_map_pred _ _ _ (fun _ => rfl) _]
  cases kst.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r) with
  | some _ => rfl
  | none =>
    simp only [Option.map_none, map_eq_bind_pure_comp]
    congr 1

private theorem list_map_lift_upd {α : Type} (lift : α → α) (p : α → Bool) (upd : α → α)
    (hp : ∀ x, p (lift x) = p x) (hc : ∀ x, lift (upd x) = upd (lift x)) (l : List α) :
    (l.map lift).map (fun x => if p x then upd x else x) =
      (l.map (fun x => if p x then upd x else x)).map lift := by
  rw [List.map_map, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, hp]
  split_ifs <;> [exact (hc x).symm; rfl]

private theorem pqxdhKeyIndImpl_testSession_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (kst : SignalPqxdh.KeyIndState S) :
    (SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run (liftKst kst) =
      (fun (r, st') => (r, liftKst st')) <$>
        (SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run kst := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, isKeyIndSessionTestable_liftKst]
  by_cases ht : (!SignalPqxdh.isKeyIndSessionTestable kst sid) = true
  · simp [ht, StateT.run_pure]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte,
      show (liftKst kst).sessions.find? (fun e => e.sid == sid) =
        (kst.sessions.find? (fun e => e.sid == sid)).map liftInitEntry from
        list_find?_map_pred _ _ _ (fun _ => rfl) _,
      show (liftKst kst).respSessions.find? (fun e => e.sid == sid) =
        (kst.respSessions.find? (fun e => e.sid == sid)).map liftRespEntry from
        list_find?_map_pred _ _ _ (fun _ => rfl) _]
    cases kst.sessions.find? (fun e => e.sid == sid) with
    | some _ =>
        simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
        congr 1
        apply Prod.ext
        · rfl
        unfold liftKst
        dsimp only
        congr 1
        exact list_map_lift_upd liftInitEntry (·.sid == sid) (fun s => { s with tested := true })
          (fun _ => rfl) (fun _ => rfl) _
    | none =>
        simp only [Option.map_none]
        cases kst.respSessions.find? (fun e => e.sid == sid) with
        | none => simp [StateT.run_pure]
        | some _ =>
            simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
            congr 1
            apply Prod.ext
            · rfl
            unfold liftKst
            dsimp only
            congr 1
            exact list_map_lift_upd liftRespEntry (·.sid == sid) (fun s => { s with tested := true })
              (fun _ => rfl) (fun _ => rfl) _

private theorem pqxdhKeyIndImpl_revealSpkSk_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (kst : SignalPqxdh.KeyIndState S) :
    (SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u j)).run (liftKst kst) =
      (fun (r, st') => (translateKeyIndRUp r, liftKst st')) <$>
        (SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u j)).run kst := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [show (liftKst kst).spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) =
    (kst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val))).map fun (idx, e) => (idx, liftSpkEntry e) from
    list_find?_map_pred _ _ _ (fun _ => rfl) _]
  cases kst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
  | none => simp [StateT.run_pure, translateKeyIndRUp]
  | some _ =>
      simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
      congr 1
      apply Prod.ext
      · rfl
      unfold liftKst
      dsimp only
      congr 1
      exact list_map_lift_upd (fun x : (Nat × Nat) × SignalPqxdh.SpkBundleEntry => (x.1, liftSpkEntry x.2))
        (fun x => x.1 == (u.val, j.val))
        (fun x => (x.1, { x.2 with revealed := true })) (fun _ => rfl) (fun _ => rfl) _

private theorem pqxdhKeyIndImpl_corruptIK_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (u : Fin S.N_id) (kst : SignalPqxdh.KeyIndState S) :
    (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)).run (liftKst kst) =
      (fun (r, st') => (translateKeyIndRUp r, liftKst st')) <$>
        (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)).run kst := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [show (liftKst kst).principals.find? (fun (idx, _) => idx == u.val) =
    (kst.principals.find? (fun (idx, _) => idx == u.val)).map fun (idx, e) => (idx, liftPrinEntry e) from
    list_find?_map_pred _ _ _ (fun _ => rfl) _]
  cases kst.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [StateT.run_pure, translateKeyIndRUp]
  | some _ =>
      simp only [Option.map_some, liftPrinEntry, StateT.run_bind, StateT.run_set, StateT.run_pure,
        pure_bind, map_pure, translateKeyIndRUp]
      congr 1
      apply Prod.ext
      · rfl
      unfold liftKst
      dsimp only
      congr 1
      exact list_map_lift_upd (fun x : Nat × SignalPqxdh.PrincipalEntry => (x.1, liftPrinEntry x.2))
        (fun x => x.1 == u.val)
        (fun x => (x.1, { x.2 with corrupted := true })) (fun _ => rfl) (fun _ => rfl) _

private theorem pqxdhKeyIndImpl_revealSessionKey_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (kst : SignalPqxdh.KeyIndState S) :
    (SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSessionKey sid)).run (liftKst kst) =
      (fun (r, st') => (translateKeyIndRUp r, liftKst st')) <$>
        (SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSessionKey sid)).run kst := by
  unfold SignalPqxdh.pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind,
    show (liftKst kst).sessions.find? (fun e => e.sid == sid) =
      (kst.sessions.find? (fun e => e.sid == sid)).map liftInitEntry from
      list_find?_map_pred _ _ _ (fun _ => rfl) _,
    show (liftKst kst).respSessions.find? (fun e => e.sid == sid) =
      (kst.respSessions.find? (fun e => e.sid == sid)).map liftRespEntry from
      list_find?_map_pred _ _ _ (fun _ => rfl) _]
  cases kst.sessions.find? (fun e => e.sid == sid) with
  | some e =>
      simp only [Option.map_some, liftInitEntry]
      split_ifs
      · simp [StateT.run_pure, translateKeyIndRUp]
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, translateKeyIndRUp]
        congr 1
        apply Prod.ext
        · rfl
        unfold liftKst
        dsimp only
        congr 1
        exact list_map_lift_upd liftInitEntry (·.sid == sid) (fun s => { s with revealed := true })
          (fun _ => rfl) (fun _ => rfl) _
  | none =>
      simp only [Option.map_none]
      cases kst.respSessions.find? (fun e => e.sid == sid) with
      | none => simp [StateT.run_pure, translateKeyIndRUp]
      | some r =>
          simp only [Option.map_some, liftRespEntry]
          split_ifs
          · simp [StateT.run_pure, translateKeyIndRUp]
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, translateKeyIndRUp]
            congr 1
            apply Prod.ext
            · rfl
            unfold liftKst
            dsimp only
            congr 1
            exact list_map_lift_upd liftRespEntry (·.sid == sid) (fun s => { s with revealed := true })
              (fun _ => rfl) (fun _ => rfl) _

private theorem pqxdhKeyIndImpl_registerKey_liftKst {S : Setup} (P : SignalPqxdh.Primitives)
    (sk : SignalPqxdh.Bytes) (kst : SignalPqxdh.KeyIndState S) :
    (SignalPqxdh.pqxdhKeyIndImpl false S P (.registerKey sk)).run (liftKst kst) =
      (fun (r, st') => (translateKeyIndRUp r, liftKst st')) <$>
        (SignalPqxdh.pqxdhKeyIndImpl false S P (.registerKey sk)).run kst := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [show (liftKst kst).advKeys = kst.advKeys from rfl]
  cases SignalPqxdh.registerAdvKey P kst.advKeys sk with
  | none => simp [StateT.run_pure, translateKeyIndRUp]
  | some _ =>
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, translateKeyIndRUp]
    rfl

/-! ### 4.3 Session, directory, and per-party scheme bridges (`initiateState`, `send`, `recv`) -/

private theorem encodeVarintAux_len_le_a3 : ∀ (k : ℕ) (v : BitVec 64),
    (CryptoVerification.LibsignalProtoCodec.encodeVarintAux k v).length ≤ k
  | 0, _ => by simp [CryptoVerification.LibsignalProtoCodec.encodeVarintAux]
  | k + 1, v => by
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarintAux
      split_ifs
      · simp
      · simp only [List.length_cons]
        exact Nat.add_le_add_right (encodeVarintAux_len_le_a3 k _) 1

private theorem encodeBytes3_len_le_a3 (tag : ℕ) (v : List (BitVec 8)) :
    (encodeProto3BytesField tag v).length ≤ 20 + v.length := by
  unfold encodeProto3BytesField
  split_ifs
  · simp
  unfold encodeBytesField
  have h1 : (encodeKey tag WireType.lengthDelimited).length ≤ 10 := encodeVarintAux_len_le_a3 10 _
  have h2 : (encodeVarint (BitVec.ofNat 64 v.length)).length ≤ 10 := encodeVarintAux_len_le_a3 10 _
  simp only [List.length_append]
  omega

private theorem encodeUint32_3_len_le_a3 (tag : ℕ) (v : BitVec 32) :
    (encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold encodeProto3Uint32Field
  split_ifs
  · simp
  unfold encodeUint32Field
  have h1 : (encodeKey tag WireType.varint).length ≤ 10 := encodeVarintAux_len_le_a3 10 _
  have h2 : (encodeVarint (v.zeroExtend 64)).length ≤ 10 := encodeVarintAux_len_le_a3 10 _
  simp only [List.length_append]
  omega

private theorem addrFile_len_le_a3 (W : PEParams) (P : Party) :
    (textBytes (partyAddress P).text).length ≤ fileCapBytes := by
  have hwf := pqKeygenModel_inSpecDomain (W := W) realXeddsaSignVec (P := P) (n := 0) (by omega)
    (List.Vector.replicate (keygenTapeLen 0) 0#8)
  exact (hwf.2.1 (addressFile, textBytes (partyAddress P).text) (by simp [encodeDir, pqKeygenModel])).2
    fun i h => by
      have := congrArg Arm64.normalizePath h
      simp [norm_addressFile, norm_baseKeysFile] at this

private theorem idPair_len_le_a3 (W : PEParams) (priv : List.Vector (BitVec 8) 32) :
    (IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C priv).publicKey.bytes, priv.toList⟩).length ≤
      fileCapBytes := by
  dsimp only [IdentityKeyPairStructure.encode]
  simp only [List.length_append]
  have := encodeBytes3_len_le_a3 1 (djbKey (keyPairOf W.C priv).publicKey.bytes)
  have := encodeBytes3_len_le_a3 2 priv.toList
  have : (djbKey (keyPairOf W.C priv).publicKey.bytes).length = 33 := by simp [djbKey]
  have : priv.toList.length = 32 := priv.2
  unfold fileCapBytes
  omega

private theorem wfPq_cliPqDirB0_a3 {S : Setup} {l : Nat} (W : PEParams)
    (bi : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    PqxdhPartyInSpecDomain W (CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept bi sigs) := by
  refine ⟨fun _ _ h => by simp [CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept] at h,
    fun f hf => ?_, by simp [CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept],
    by unfold CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept; dsimp only; cases bi.keysB.opk <;> simp,
    by simp [CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept],
    by simp [CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept]⟩
  suffices h : f.2.length ≤ fileCapBytes by exact ⟨by unfold fileCapBytes at h; omega, fun _ => h⟩
  unfold CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept encodeDir at hf
  simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hf
  rcases hf with ((((rfl | rfl | rfl) | rfl) | ⟨⟨i, k⟩, hm, rfl⟩) | ⟨⟨i, ok⟩, hm, rfl⟩) | hf_lr
  · exact addrFile_len_le_a3 W .B
  · exact idPair_len_le_a3 W bi.meB.idPriv
  · simp [le32, fileCapBytes]
  · simp [CryptoGames.LibsignalSession.IdentityKey.serialize,
      CryptoGames.LibsignalSession.PublicKey.serialize, fileCapBytes]
  · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
    dsimp only [signedRecordBytes, SignedPreKeyRecordStructure.encode]
    simp only [List.length_append]
    have := encodeUint32_3_len_le_a3 1 bi.keysB.spkId
    have := encodeBytes3_len_le_a3 2 (djbKey (keyPairOf W.C bi.keysB.spkPriv).publicKey.bytes)
    have := encodeBytes3_len_le_a3 3 bi.keysB.spkPriv.toList
    have := encodeBytes3_len_le_a3 4 sigs.1.toList
    have : (encodeProto3Fixed64Field 5 0#64).length = 0 := rfl
    have : (djbKey (keyPairOf W.C bi.keysB.spkPriv).publicKey.bytes).length = 33 := by simp [djbKey]
    have : bi.keysB.spkPriv.toList.length = 32 := bi.keysB.spkPriv.2
    have : sigs.1.toList.length = 64 := sigs.1.2
    unfold fileCapBytes
    omega
  · rcases h_opk : bi.keysB.opk with _ | ⟨oid, osk⟩ <;> rw [h_opk] at hm
    · simp at hm
    · rcases Prod.mk.inj (List.mem_singleton.mp hm) with ⟨rfl, rfl⟩
      dsimp only [oneTimeRecordBytes, PreKeyRecordStructure.encode]
      simp only [List.length_append]
      have := encodeUint32_3_len_le_a3 1 i
      have := encodeBytes3_len_le_a3 2 (djbKey (keyPairOf W.C osk).publicKey.bytes)
      have := encodeBytes3_len_le_a3 3 osk.toList
      have : (djbKey (keyPairOf W.C osk).publicKey.bytes).length = 33 := by simp [djbKey]
      have : osk.toList.length = 32 := osk.2
      unfold fileCapBytes
      omega
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf_lr
    rcases hf_lr with rfl | rfl
    · dsimp only [kyberRecordBytes, SignedPreKeyRecordStructure.encode]
      simp only [List.length_append]
      have := encodeUint32_3_len_le_a3 1 bi.keysB.kpkId
      have := encodeBytes3_len_le_a3 2 (kyberKey bi.keysB.kpkPub)
      have := encodeBytes3_len_le_a3 3 (0x08#8 :: bi.keysB.kpkSec.toList)
      have := encodeBytes3_len_le_a3 4 sigs.2.toList
      have : (encodeProto3Fixed64Field 5 0#64).length = 0 := rfl
      have : (kyberKey bi.keysB.kpkPub).length = 1569 := by simp [kyberKey]
      have : (0x08#8 :: bi.keysB.kpkSec.toList).length = 3169 := by simp
      have : sigs.2.toList.length = 64 := sigs.2.2
      unfold fileCapBytes
      omega
    · simp [baseKeysBytes, fileCapBytes]

private theorem wfPq_cliPqDirA_a3 (W : PEParams) (meA : CryptoVerification.E2E.LocalIdentity)
    (idB : SignalPqxdh.Bytes) :
    PqxdhPartyInSpecDomain W
      { party := .A, me := meA, peerId := some (CryptoVerification.E2E.bhIdKeyOf idB),
        session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } := by
  refine ⟨fun _ _ h => by simp at h, fun f hf => ?_, by simp, by simp, by simp, by simp⟩
  suffices h : f.2.length ≤ fileCapBytes by exact ⟨by unfold fileCapBytes at h; omega, fun _ => h⟩
  unfold encodeDir at hf
  simp only [List.map_nil, List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl) | rfl
  · exact addrFile_len_le_a3 W .A
  · exact idPair_len_le_a3 W meA.idPriv
  · simp [le32, fileCapBytes]
  · simp [CryptoGames.LibsignalSession.IdentityKey.serialize,
      CryptoGames.LibsignalSession.PublicKey.serialize, fileCapBytes]

private theorem cliPqDirB1_props_a3 {S : Setup} {l : Nat} (bi : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    let d1 := CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi sigs
    d1.party = .B ∧ d1.me = bi.meB ∧
    d1.peerId = some (CryptoVerification.E2E.bhIdKeyOf bi.hdr.ikAPk) ∧
    d1.session = none ∧ CryptoVerification.SignalSession.lastResortUses d1 ≤ 1 := by
  dsimp only
  set m0 := bhExpectedPreKeyMsg bi.meA.regId bi.hdr []
  set d0 := CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept bi sigs
  have hrm : ∀ st : PqParty, (CryptoVerification.SignalSession.removeOpk st m0).party = st.party ∧
      (CryptoVerification.SignalSession.removeOpk st m0).me = st.me ∧
      (CryptoVerification.SignalSession.removeOpk st m0).peerId = st.peerId ∧
      (CryptoVerification.SignalSession.removeOpk st m0).session = st.session ∧
      CryptoVerification.SignalSession.lastResortUses (CryptoVerification.SignalSession.removeOpk st m0) =
        CryptoVerification.SignalSession.lastResortUses st := fun st => by
    unfold CryptoVerification.SignalSession.removeOpk
    cases m0.opkId <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hp, hme, hpeer, hsess, hlr⟩ := hrm ((CryptoVerification.SignalSession.markKyberUsed d0 m0).getD d0)
  have hd0 : ((CryptoVerification.SignalSession.markKyberUsed d0 m0).getD d0).party = .B ∧
      ((CryptoVerification.SignalSession.markKyberUsed d0 m0).getD d0).me = bi.meB ∧
      ((CryptoVerification.SignalSession.markKyberUsed d0 m0).getD d0).peerId =
        some (CryptoVerification.E2E.bhIdKeyOf bi.hdr.ikAPk) ∧
      ((CryptoVerification.SignalSession.markKyberUsed d0 m0).getD d0).session = none ∧
      CryptoVerification.SignalSession.lastResortUses
        ((CryptoVerification.SignalSession.markKyberUsed d0 m0).getD d0) ≤ 1 := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    rw [show List.lookup m0.kpkId d0.kyberOneTime =
      none by simp [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept]]
    by_cases hk : (m0.kpkId == bi.keysB.kpkId) = true
    · have hk_eq := beq_iff_eq.mp hk
      rw [show List.lookup m0.kpkId d0.kyberLastResort =
        some ({ pub := bi.keysB.kpkPub, sec := bi.keysB.kpkSec, sig := sigs.2, timestamp := 0#64 }, []) by
        simp [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept, List.lookup, hk]]
      exact ⟨rfl, rfl, rfl, rfl, by
        simp [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept, hk_eq,
          CryptoVerification.SignalSession.lastResortUses, fileCapBytes]⟩
    · have hkf := Bool.eq_false_iff.mpr hk
      rw [show List.lookup m0.kpkId d0.kyberLastResort = none by
        simp [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept, List.lookup, hkf]]
      exact ⟨rfl, rfl, rfl, rfl, by
        simp [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept,
          CryptoVerification.SignalSession.lastResortUses]⟩
  exact ⟨hp.trans hd0.1, hme.trans hd0.2.1, hpeer.trans hd0.2.2.1, hsess.trans hd0.2.2.2.1, hlr ▸ hd0.2.2.2.2⟩

private theorem encStateUnderExtras_len_lt_of_encodeRecord_a3 (x : RecordExtras) (g : GhostState Bytes)
    (h : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31) :
    (CryptoVerification.E2E.encStateUnderExtras x g.session).length < 2 ^ 64 := by
  unfold encodeRecordUnderExtras CryptoVerification.E2E.msgField CryptoVerification.E2E.lenField at h
  simp only [List.length_append] at h
  omega

private theorem versionByte_ne_wirePrekey_a3 (v : BitVec 8) :
    CryptoGames.LibsignalSession.versionByte v ≠ CryptoVerification.E2E.wirePrekey := by
  revert v
  decide

private theorem mut_exec_bind_a3 {σ α β : Type} (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  cases h : m s with | mk r s' =>
    cases r <;> (simp [CryptoGames.LibsignalSession.Mut.exec, h, bind, ExceptT.bind,
      ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]; try rfl)

private theorem mut_exec_pure_a3 {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (pure a : CryptoGames.LibsignalSession.Mut σ α) s = (.ok a, s) := rfl
private theorem mut_exec_throw_a3 {σ α : Type} (e : CryptoGames.LibsignalSession.SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (throw e : CryptoGames.LibsignalSession.Mut σ α) s = (.error e, s) := rfl
private theorem mut_exec_get_a3 {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (get : CryptoGames.LibsignalSession.Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_set_a3 {σ : Type} (s' s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (set s' : CryptoGames.LibsignalSession.Mut σ Unit) s = (.ok (), s') := rfl
private theorem mut_exec_modify_a3 {σ : Type} (f : σ → σ) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (modify f : CryptoGames.LibsignalSession.Mut σ Unit) s = (.ok (), f s) := rfl
private theorem mut_exec_modifyGet_a3 {σ α : Type} (f : σ → α × σ) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (modifyGet f : CryptoGames.LibsignalSession.Mut σ α) s =
      (.ok (f s).1, (f s).2) := rfl
private theorem mut_exec_liftE_a3 {σ α : Type}
    (r : Except CryptoGames.LibsignalSession.SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.liftE r : CryptoGames.LibsignalSession.Mut σ α) s = (r, s) := by
  cases r <;> rfl

private theorem messageEncrypt_ok_props_a3 (W : PEParams) (addrs : Option Bytes) (m r : Bytes)
    (s s' : CryptoGames.LibsignalSession.SessionState Bytes) (msg : SignalMessage)
    (h : CryptoGames.LibsignalSession.SessionState.messageEncrypt W.C protoSignalCodec
        (CryptoVerification.E2E.pqxdhSpqrSession W) addrs m r s = (.ok msg, s')) :
    s'.sessionVersion = s.sessionVersion ∧ s'.localIdentity = s.localIdentity ∧
    s'.remoteIdentity = s.remoteIdentity ∧ s'.pendingPreKey = s.pendingPreKey ∧
    msg.serialized ≠ [] ∧ msg.serialized.head? ≠ some CryptoVerification.E2E.wirePrekey := by
  unfold CryptoGames.LibsignalSession.SessionState.messageEncrypt at h
  cases hfrom : CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState s with
  | mk res1 taken =>
      rw [hfrom] at h
      cases res1 with
      | error _ => simp at h
      | ok otr =>
          dsimp only at h
          have htaken : taken.sessionVersion = s.sessionVersion ∧ taken.localIdentity = s.localIdentity ∧
              taken.remoteIdentity = s.remoteIdentity ∧ taken.pendingPreKey = s.pendingPreKey := by
            unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState
              CryptoGames.LibsignalSession.SessionState.takePqRatchetState at hfrom
            cases hs : s.senderChain with
            | none => simp [mut_exec_bind_a3, mut_exec_get_a3, hs, mut_exec_throw_a3] at hfrom
            | some sc =>
                simp only [mut_exec_bind_a3, mut_exec_get_a3, hs, mut_exec_modifyGet_a3] at hfrom
                split at hfrom
                · simp [mut_exec_throw_a3] at hfrom
                · cases hr : s.remoteIdentity with
                  | none => simp [hr, mut_exec_throw_a3] at hfrom
                  | some _ =>
                      simp only [hr, mut_exec_pure_a3, Prod.mk.injEq, Except.ok.injEq] at hfrom
                      rcases hfrom with ⟨_, rfl⟩
                      exact ⟨rfl, rfl, rfl, rfl⟩
          cases henc : CryptoGames.LibsignalSession.Mut.exec
              (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt W.C protoSignalCodec
                (CryptoVerification.E2E.pqxdhSpqrSession W) m (s.encryptAddresses addrs) r) otr with
          | mk res2 otr' =>
              rw [henc] at h
              cases res2 with
              | error _ => simp at h
              | ok msg' =>
                  simp only [Prod.mk.injEq, Except.ok.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hser : ∃ v rest, msg'.serialized = CryptoGames.LibsignalSession.versionByte v :: rest := by
                    unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt at henc
                    simp only [mut_exec_bind_a3, mut_exec_get_a3] at henc
                    cases hpan : (CryptoVerification.E2E.pqxdhSpqrSession W).sendPanics otr.pqrState r
                    · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
                      cases hsp : (CryptoVerification.E2E.pqxdhSpqrSession W).send otr.pqrState r with
                      | none => simp [hsp, mut_exec_throw_a3] at henc
                      | some sp =>
                          simp only [hsp, mut_exec_bind_a3] at henc
                          cases hck : otr.senderChainKey.nextChainKey W.C.F with
                          | error _ => simp [hck, mut_exec_liftE_a3] at henc
                          | ok nk =>
                              simp only [hck, mut_exec_liftE_a3, mut_exec_set_a3,
                                mut_exec_pure_a3, Prod.mk.injEq, Except.ok.injEq] at henc
                              rcases henc with ⟨rfl, _⟩
                              exact ⟨otr.sessionVersion, _, rfl⟩
                    · simp [hpan, mut_exec_throw_a3] at henc
                  rcases hser with ⟨v, rest, hser⟩
                  refine ⟨htaken.1, htaken.2.1, htaken.2.2.1, htaken.2.2.2, by rw [hser]; simp, ?_⟩
                  rw [hser]
                  simp only [List.head?_cons]
                  exact fun heq => versionByte_ne_wirePrekey_a3 v (Option.some.inj heq)

private theorem tryDecryptFromRecord_ok_props_a3 (W : PEParams) (exp : Option Bytes)
    (msg : SignalMessage) (ty : CryptoGames.LibsignalSession.MessageType) (rc : BitVec 256)
    (s s' : CryptoGames.LibsignalSession.SessionState Bytes) (pt : Bytes)
    (h : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C
        (CryptoVerification.E2E.pqxdhSpqrSession W) exp msg ty rc s = (.ok pt, s')) :
    s'.sessionVersion = s.sessionVersion ∧ s'.localIdentity = s.localIdentity ∧
    s'.remoteIdentity = s.remoteIdentity ∧ s'.pendingPreKey = false := by
  unfold CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord at h
  split_ifs at h
  · simp at h
  cases hdec : CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.SessionState.tryDecryptWithState W.C
        (CryptoVerification.E2E.pqxdhSpqrSession W) exp msg ty rc) s with
  | mk res upd =>
      rw [hdec] at h
      cases res with
      | error _ => simp at h
      | ok pt' =>
          simp only [Prod.mk.injEq, Except.ok.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          unfold CryptoGames.LibsignalSession.SessionState.tryDecryptWithState
            CryptoGames.LibsignalSession.TripleRatchet.fromSessionState
            CryptoGames.LibsignalSession.SessionState.takeRatchetState
            CryptoGames.LibsignalSession.SessionState.takePqRatchetState at hdec
          simp only [mut_exec_bind_a3, mut_exec_get_a3, mut_exec_modifyGet_a3] at hdec
          cases hrem : s.remoteIdentity with
          | none => simp [hrem, mut_exec_throw_a3] at hdec
          | some rem =>
              simp only [hrem, mut_exec_pure_a3] at hdec
              cases htr : CryptoGames.LibsignalSession.Mut.exec
                  (CryptoGames.LibsignalSession.TripleRatchet.decrypt W.C
                    (CryptoVerification.E2E.pqxdhSpqrSession W) exp msg ty rc) _ with
              | mk res2 tr' =>
                  rw [htr] at hdec
                  cases res2 with
                  | error _ => simp [mut_exec_liftE_a3] at hdec
                  | ok _ =>
                      simp only [mut_exec_liftE_a3, mut_exec_modify_a3, Prod.mk.injEq, Except.ok.injEq] at hdec
                      rcases hdec with ⟨_, rfl⟩
                      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem firstMessageBody_eq_bhExpectedPreKeyMsg_a3 (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (x : RecordExtras)
    (st : CryptoGames.LibsignalSession.SessionState Bytes) (msg : SignalMessage)
    (hver : st.sessionVersion = 4) (hlid : st.localIdentity = CryptoVerification.E2E.bhIdKeyOf hdr.ikAPk)
    (hreg : x.localRegistrationId = regIdA)
    (hopk : x.pending.preKeyId = hdr.opkId?.map fun id => BitVec.ofNat 32 id.toNat)
    (hspk : x.pending.signedPreKeyId = BitVec.ofNat 32 hdr.spkId.toNat)
    (hbk : x.pending.baseKey = ⟨u8Vec 32 hdr.ekAPk⟩)
    (hkyb : x.kyber = some { preKeyId := BitVec.ofNat 32 hdr.pqspkId.toNat
                             ciphertext := kyberKey (u8Vec SignalPqxdh.kyberCtLen hdr.kemCt) }) :
    CryptoVerification.E2E.firstMessageBody x st msg =
      (bhExpectedPreKeyMsg regIdA hdr msg.serialized).bytes := by
  unfold CryptoVerification.E2E.firstMessageBody CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
    bhExpectedPreKeyMsg CryptoVerification.E2E.PreKeyMessageFields.bytes
    CryptoGames.LibsignalSession.SessionState.version
  rw [hver, hlid, hreg, hopk, hspk, hbk, hkyb]
  rfl

private theorem vecU8_initiateKemCoins_append_a3 (t_init : List.Vector (BitVec 8) 160)
    (t_dr : List.Vector (BitVec 8) 32) :
    CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.initiateKemCoins (appendInitiateTape t_init t_dr)) =
      CryptoVerification.E2E.tapeKemCoins t_init := by
  unfold CryptoVerification.E2E.vecU8 CryptoVerification.E2E.initiateKemCoins
    CryptoVerification.E2E.tapeKemCoins appendInitiateTape
  congr 1
  apply congrArg List.Vector.toList
  apply List.Vector.ext
  intro i
  rw [List.Vector.get_ofFn, List.Vector.get_ofFn]
  simp only [List.Vector.get, List.get_eq_getElem, Fin.val_cast]
  exact List.getElem_append_left (by have : t_init.toList.length = 160 := t_init.2; have := i.isLt; omega)

private theorem toU8_take32_append_a3 (t_init : List.Vector (BitVec 8) 160)
    (t_dr : List.Vector (BitVec 8) 32) :
    toU8 ((appendInitiateTape t_init t_dr).toList.take 32) = CryptoVerification.E2E.tapeEkASk t_init := by
  unfold appendInitiateTape CryptoVerification.E2E.tapeEkASk
  simp only [List.Vector.toList_mk]
  rw [List.take_append_of_le_length (by simp)]

private theorem initiateState_keygen_equiv_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (secIKA0 : SignalPqxdh.Bytes) (hsec_len : secIKA0.length = 32)
    (regIdA₁ regIdA₀ regIdB₁ regIdB₀ : BitVec 32) (idB spkB pqspkB : SignalPqxdh.Bytes)
    (hidB_len : idB.length = 32) (hspkB_len : spkB.length = 32) (hpq_len : pqspkB.length = 1568)
    (spkSig₁ kpkSig₁ spkSig₀ kpkSig₀ : List.Vector (BitVec 8) 64)
    (hsig₁_spk : P_a3.sigVerify idB (SignalPqxdh.encodeEC spkB) (CryptoVerification.E2E.vecU8 spkSig₁) = true)
    (hsig₁_kpk : P_a3.sigVerify idB (SignalPqxdh.encodeKEM pqspkB) (CryptoVerification.E2E.vecU8 kpkSig₁) = true)
    (hsig₀_spk : P_a3.sigVerify idB (SignalPqxdh.encodeEC spkB) (CryptoVerification.E2E.vecU8 spkSig₀) = true)
    (hsig₀_kpk : P_a3.sigVerify idB (SignalPqxdh.encodeKEM pqspkB) (CryptoVerification.E2E.vecU8 kpkSig₀) = true)
    (opk₀ : Option (UInt32 × SignalPqxdh.Bytes))
    (hopk_len : ∀ id pk, opk₀ = some (id, pk) → pk.length = 32)
    (t_init : List.Vector (BitVec 8) 160) (t_dr : List.Vector (BitVec 8) 32)
    (hdr₀ : SignalPqxdh.HandshakeHdr)
    (hhdr_ik : hdr₀.ikAPk = P_a3.x25519Base secIKA0)
    (hhdr_ek : hdr₀.ekAPk = P_a3.x25519Base (CryptoVerification.E2E.tapeEkASk t_init))
    (hhdr_spk : hdr₀.spkId = 0) (hhdr_pq : hdr₀.pqspkId = 0) (hhdr_opk : hdr₀.opkId? = opk₀.map Prod.fst)
    (hhdr_ct : ∃ ss, P_a3.kemEncaps pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) = some (ss, hdr₀.kemCt)) :
    let meA₁ : CryptoVerification.E2E.LocalIdentity := ⟨u8Vec 32 (clampScalar25519_32 secIKA0), regIdA₁⟩
    let meA₀ : CryptoVerification.E2E.LocalIdentity := ⟨u8Vec 32 secIKA0, regIdA₀⟩
    let b₁ : PreKeyBundleFields :=
      { idPub := u8Vec 32 idB, regId := regIdB₁, spkId := 1#32, spkPub := u8Vec 32 spkB,
        spkSig := spkSig₁, kpkId := 1#32, kpkPub := u8Vec 1568 pqspkB, kpkSig := kpkSig₁,
        opk := opk₀.map fun (id, pk) => ((id + 1).toBitVec, u8Vec 32 pk) }
    let b₀ : PreKeyBundleFields :=
      { idPub := u8Vec 32 idB, regId := regIdB₀, spkId := 0#32, spkPub := u8Vec 32 spkB,
        spkSig := spkSig₀, kpkId := 0#32, kpkPub := u8Vec 1568 pqspkB, kpkSig := kpkSig₀,
        opk := opk₀.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk) }
    let t := appendInitiateTape t_init t_dr
    (CryptoVerification.E2E.initiateState X_a3 realPEParams .A meA₁ b₁ t = none ∧
     CryptoVerification.E2E.initiateState X_a3 realPEParams .A meA₀ b₀ t = none) ∨
    (∃ xA₀ gA,
      CryptoVerification.E2E.initiateState X_a3 realPEParams .A meA₁ b₁ t =
        some (keygenExtrasA regIdA₁ regIdB₁ (shiftHdrUp hdr₀), gA) ∧
      CryptoVerification.E2E.initiateState X_a3 realPEParams .A meA₀ b₀ t = some (xA₀, gA) ∧
      gA.party = .A ∧ gA.session.pendingPreKey = true ∧ gA.session.sessionVersion = 4 ∧
      gA.session.localIdentity = CryptoVerification.E2E.bhIdKeyOf hdr₀.ikAPk ∧
      gA.session.remoteIdentity = some (CryptoVerification.E2E.bhIdKeyOf idB) ∧
      xA₀.localRegistrationId = regIdA₀ ∧
      xA₀.pending.preKeyId = hdr₀.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) ∧
      xA₀.pending.signedPreKeyId = BitVec.ofNat 32 hdr₀.spkId.toNat ∧
      xA₀.pending.baseKey = ⟨u8Vec 32 hdr₀.ekAPk⟩ ∧
      xA₀.kyber = some { preKeyId := BitVec.ofNat 32 hdr₀.pqspkId.toNat
                         ciphertext := kyberKey (u8Vec SignalPqxdh.kyberCtLen hdr₀.kemCt) }) := by
  intro meA₁ meA₀ b₁ b₀ t
  have hP_eq : CryptoVerification.E2E.modelPrims X_a3 realPEParams = P_a3 := rfl
  have hkp : keyPairOf realPEParams.C meA₁.idPriv = keyPairOf realPEParams.C meA₀.idPriv := by
    simp only [meA₁, meA₀, u8Vec_clampScalar25519_32_a3 secIKA0 hsec_len]
    exact keyPairOf_clampScalar_a3 realPEParams.C (u8Vec 32 secIKA0)
  have h_idA_pk : (keyPairOf realPEParams.C meA₀.idPriv).publicKey = ⟨u8Vec 32 hdr₀.ikAPk⟩ := by
    rw [hhdr_ik]
    unfold keyPairOf
    dsimp only [meA₀]
    congr 1
  rcases hhdr_ct with ⟨ss₀, hkem₀⟩
  have hinitKeys :
      (SignalPqxdh.Model.initiateKeys P_a3 (CryptoVerification.E2E.initiateInput realPEParams meA₁ b₁ t) = none ∧
       SignalPqxdh.Model.initiateKeys P_a3 (CryptoVerification.E2E.initiateInput realPEParams meA₀ b₀ t) = none) ∨
      (∃ dk,
        SignalPqxdh.Model.initiateKeys P_a3 (CryptoVerification.E2E.initiateInput realPEParams meA₁ b₁ t) =
          some (dk, shiftHdrUp hdr₀) ∧
        SignalPqxdh.Model.initiateKeys P_a3 (CryptoVerification.E2E.initiateInput realPEParams meA₀ b₀ t) =
          some (dk, hdr₀)) := by
    unfold SignalPqxdh.Model.initiateKeys CryptoVerification.E2E.initiateInput
    rw [hkp]
    dsimp only [b₁, b₀]
    rw [CryptoVerification.E2E.vecU8_u8Vec_of_len hidB_len, CryptoVerification.E2E.vecU8_u8Vec_of_len hspkB_len,
      CryptoVerification.E2E.vecU8_u8Vec_of_len hpq_len, hsig₁_spk, hsig₁_kpk, hsig₀_spk, hsig₀_kpk,
      vecU8_initiateKemCoins_append_a3, toU8_take32_append_a3, hkem₀]
    simp only [guard, Option.pure_def, Bind.bind, Option.bind_some]
    have hopk_dh :
        ((opk₀.map fun (id, pk) => ((id + 1).toBitVec, u8Vec 32 pk)).map
          (fun (i, k) => (CryptoVerification.E2E.u32 i, CryptoVerification.E2E.vecU8 k))).map
            (fun (_, opkPk) => P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) opkPk) =
        ((opk₀.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk)).map
          (fun (i, k) => (CryptoVerification.E2E.u32 i, CryptoVerification.E2E.vecU8 k))).map
            (fun (_, opkPk) => P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) opkPk) := by
      cases opk₀ <;> rfl
    rw [hopk_dh]
    simp only [↓reduceIte, Option.bind_some]
    repeat (first | exact Or.inl ⟨rfl, rfl⟩ | (split <;> [skip; exact Or.inl ⟨rfl, rfl⟩]))
    simp only [Option.bind_some]
    refine Or.inr ⟨_, congrArg some (Prod.ext rfl ?_), congrArg some (Prod.ext rfl ?_)⟩
    · cases hdr₀ with | mk ik ek spk opk pq ct =>
        dsimp only [shiftHdrUp] at hhdr_ik hhdr_ek hhdr_spk hhdr_pq hhdr_opk ⊢
        subst hhdr_spk hhdr_pq hhdr_opk
        rw [h_idA_pk, CryptoVerification.E2E.vecU8_u8Vec_of_len (by rw [hhdr_ik]; exact hP.x25519Base_len _), ← hhdr_ek]
        congr 1
        cases opk₀ <;> rfl
    · cases hdr₀ with | mk ik ek spk opk pq ct =>
        dsimp only at hhdr_ik hhdr_ek hhdr_spk hhdr_pq hhdr_opk ⊢
        subst hhdr_spk hhdr_pq hhdr_opk
        rw [h_idA_pk, CryptoVerification.E2E.vecU8_u8Vec_of_len (by rw [hhdr_ik]; exact hP.x25519Base_len _), ← hhdr_ek]
        congr 1
        cases opk₀ with | none => rfl | some p =>
          simp only [Option.map_some]
          apply congrArg some
          apply UInt32.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          unfold CryptoVerification.E2E.u32
          dsimp only
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt32.toNat_lt p.1)]
          rfl
  unfold CryptoVerification.E2E.initiateState
  rw [hP_eq]
  rcases hinitKeys with ⟨hn1, hn0⟩ | ⟨dk, hs1, hs0⟩
  · rw [hn1, hn0]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [hs1, hs0]
    dsimp only
    rw [hkp]
    cases hsess : CryptoGames.LibsignalSession.initializeInitiatorSession realPEParams.C
        (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C meA₀.idPriv).publicKey⟩ ⟨⟨b₀.idPub⟩⟩ ⟨b₀.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
    | error _ => exact Or.inl ⟨rfl, rfl⟩
    | ok st =>
        have hst_props : st.sessionVersion = 4 ∧
            st.localIdentity = ⟨(keyPairOf realPEParams.C meA₀.idPriv).publicKey⟩ ∧
            st.remoteIdentity = some ⟨⟨b₀.idPub⟩⟩ := by
          unfold CryptoGames.LibsignalSession.initializeInitiatorSession at hsess
          dsimp only at hsess
          cases hrc : CryptoGames.LibsignalSession.rootCreateChain realPEParams.C
              (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
              ⟨b₀.spkPub⟩ (CryptoGames.LibsignalSession.KeyPair.generate realPEParams.C
                (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
          | error _ =>
            rw [hrc] at hsess
            cases hsess
          | ok _ =>
              rw [hrc] at hsess
              simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hsess
              subst hsess
              exact ⟨rfl, rfl, rfl⟩
        have hx1 : CryptoVerification.E2E.initiatorRecordExtras meA₁ b₁
            ⟨u8Vec 32 (shiftHdrUp hdr₀).ekAPk⟩ (u8Vec 1568 (shiftHdrUp hdr₀).kemCt) =
            keygenExtrasA regIdA₁ regIdB₁ (shiftHdrUp hdr₀) := by
          unfold CryptoVerification.E2E.initiatorRecordExtras keygenExtrasA
          dsimp only [meA₁, b₁, shiftHdrUp]
          have hpre : (opk₀.map fun (id, pk) => ((id + 1).toBitVec, u8Vec 32 pk)).map Prod.fst =
              (hdr₀.opkId?.map (· + 1)).map fun id => BitVec.ofNat 32 id.toNat := by
            rw [hhdr_opk]
            cases opk₀ with | none => rfl | some p =>
              simp only [Option.map_some]
              apply congrArg some
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat]
              exact (Nat.mod_eq_of_lt (p.1 + 1).toBitVec.isLt).symm
          rw [hpre, hhdr_spk, hhdr_pq]
          rfl
        refine Or.inr ⟨_, ⟨.A, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩, by rw [hx1], rfl, rfl, rfl,
          hst_props.1, by change st.localIdentity = ⟨⟨u8Vec 32 hdr₀.ikAPk⟩⟩; rw [hst_props.2.1, h_idA_pk],
          hst_props.2.2, rfl, by dsimp only [CryptoVerification.E2E.initiatorRecordExtras, b₀]; rw [hhdr_opk]; cases opk₀ <;> rfl,
          by dsimp only [CryptoVerification.E2E.initiatorRecordExtras, b₀]; rw [hhdr_spk]; rfl, rfl,
          by dsimp only [CryptoVerification.E2E.initiatorRecordExtras, b₀]; rw [hhdr_pq]; rfl⟩

private theorem recvPrekeyState_keygen_equiv_a3 {S : Setup} {l : Nat}
    (bi₂ : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (randRegIdA randRegIdB : BitVec 32)
    (hspk0 : bi₂.hdr.spkId = 0) (hpq0 : bi₂.hdr.pqspkId = 0)
    (hkeysSpk0 : bi₂.keysB.spkId = 0#32) (hkeysKpk0 : bi₂.keysB.kpkId = 0#32)
    (hopkMatch : bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = bi₂.keysB.opk.map Prod.fst)
    (hopkLt : ∀ i sk, bi₂.keysB.opk = some (i, sk) → i.toNat < 100)
    (stB₁ : PqParty) (hp₁ : stB₁.party = .B)
    (hme₁ : stB₁.me = ⟨CryptoGames.Ratchet.clampScalar bi₂.meB.idPriv, randRegIdB⟩)
    (hpeer₁ : stB₁.peerId = some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk))
    (hsess₁ : stB₁.session = none)
    (hsigned₁ : stB₁.signed = [(1#32, ⟨CryptoGames.Ratchet.clampScalar bi₂.keysB.spkPriv, sigs.1, 0#64⟩)])
    (honeTime₁ : stB₁.oneTime = match bi₂.keysB.opk with
      | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (CryptoGames.Ratchet.clampScalar sk))]
      | none => [])
    (hkot₁ : stB₁.kyberOneTime = [])
    (hklr₁ : stB₁.kyberLastResort = [(1#32, ⟨bi₂.keysB.kpkPub, bi₂.keysB.kpkSec, sigs.2, 0#64⟩, [])])
    (inner : Bytes) (rc : BitVec 256) :
    let d0 := CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept bi₂ sigs
    let hdr₁ := shiftHdrUp bi₂.hdr
    let m₁ := bhExpectedPreKeyMsg randRegIdA hdr₁ inner
    let m₀ := bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr inner
    (pqRecvPrekeyModel X_a3 realPEParams stB₁ m₁ rc = none ∧
     pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc = none) ∨
    (pqRecvPrekeyModel X_a3 realPEParams stB₁ m₁ rc = some none ∧
     pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc = some none) ∨
    (∃ stB₁' stB₀' xB₀ gB pt,
      pqRecvPrekeyModel X_a3 realPEParams stB₁ m₁ rc = some (some (stB₁', pt)) ∧
      pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc = some (some (stB₀', pt)) ∧
      stB₁'.party = .B ∧ stB₁'.peerId = some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) ∧
      stB₁'.session = some (keygenExtrasB randRegIdB m₁.regId hdr₁, gB) ∧
      stB₀' = { CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs with session := some (xB₀, gB) } ∧
      gB.party = .B ∧ gB.session.pendingPreKey = false ∧ gB.session.sessionVersion = 4 ∧
      gB.session.remoteIdentity = some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) ∧
      xB₀.aliceBaseKey = djbKey (u8Vec 32 bi₂.hdr.ekAPk)) := by
  intro d0 hdr₁ m₁ m₀
  have hm₁_spk : m₁.spkId = 1#32 := by simp [m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, hspk0]
  have hm₁_kpk : m₁.kpkId = 1#32 := by simp [m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, hpq0]
  have hm₀_spk : m₀.spkId = 0#32 := by simp [m₀, bhExpectedPreKeyMsg, hspk0]
  have hm₀_kpk : m₀.kpkId = 0#32 := by simp [m₀, bhExpectedPreKeyMsg, hpq0]
  have hopk_ids : (bi₂.keysB.opk = none → m₁.opkId = none ∧ m₀.opkId = none) ∧
      ∀ i sk, bi₂.keysB.opk = some (i, sk) →
        m₁.opkId = some (BitVec.ofNat 32 (i.toNat + 1)) ∧ m₀.opkId = some i := by
    refine ⟨fun hnone => ?_, fun i sk hsome => ?_⟩
    · rw [hnone] at hopkMatch
      cases h : bi₂.hdr.opkId? with
      | some _ => simp [h] at hopkMatch
      | none => exact ⟨by simp only [m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, h, Option.map_none],
          by simp only [m₀, bhExpectedPreKeyMsg, h, Option.map_none]⟩
    · have hilt := hopkLt i sk hsome
      rw [hsome] at hopkMatch
      cases h : bi₂.hdr.opkId? with
      | none => simp [h] at hopkMatch
      | some id0 =>
          simp only [h, Option.map_some, Option.some.injEq] at hopkMatch
          have hid0_nat : id0.toNat = i.toNat := by
            have := congrArg BitVec.toNat hopkMatch
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt32.toNat_lt id0)] at this
            exact this
          refine ⟨?_, by simpa [m₀, bhExpectedPreKeyMsg, h] using hopkMatch⟩
          simp only [m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, h, Option.map_some]
          apply congrArg some
          apply BitVec.eq_of_toNat_eq
          have h1 : (id0 + 1).toNat = id0.toNat + 1 := by
            change (id0.toBitVec + 1#32).toNat = id0.toBitVec.toNat + 1
            rw [BitVec.toNat_add]
            simp only [BitVec.toNat_ofNat]
            change (id0.toNat + 1) % 2 ^ 32 = id0.toNat + 1
            omega
          rw [h1, hid0_nat]
  have htr₁ : stB₁.trusts ⟨⟨m₁.idPub⟩⟩ = true := by
    unfold PqParty.trusts
    rw [hpeer₁]
    simp [CryptoVerification.E2E.bhIdKeyOf, m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp]
  have htr₀ : d0.trusts ⟨⟨m₀.idPub⟩⟩ = true := by
    unfold PqParty.trusts d0 CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept
    simp [CryptoVerification.E2E.bhIdKeyOf, m₀, bhExpectedPreKeyMsg]
  have hpk₁ : CryptoVerification.SignalSession.preKeysNamedBy stB₁ m₁ =
      some { spkId := 1#32, spkPriv := CryptoGames.Ratchet.clampScalar bi₂.keysB.spkPriv,
             kpkId := 1#32, kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec,
             opk := bi₂.keysB.opk.map fun (i, sk) =>
               (BitVec.ofNat 32 (i.toNat + 1), CryptoGames.Ratchet.clampScalar sk) } := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    rw [hsigned₁, hkot₁, hklr₁, honeTime₁, hm₁_spk, hm₁_kpk]
    simp only [List.lookup, beq_self_eq_true, Option.map_some]
    cases hopkB : bi₂.keysB.opk with
    | none =>
      rw [(hopk_ids.1 hopkB).1]
      rfl
    | some p =>
      rw [(hopk_ids.2 p.1 p.2 hopkB).1]
      simp only [List.lookup, beq_self_eq_true, Option.map_some]
  have hpk₀ : CryptoVerification.SignalSession.preKeysNamedBy d0 m₀ =
      some { spkId := 0#32, spkPriv := bi₂.keysB.spkPriv, kpkId := 0#32,
             kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec, opk := bi₂.keysB.opk } := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    dsimp only [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept]
    rw [hkeysSpk0, hkeysKpk0, hm₀_spk, hm₀_kpk]
    simp only [List.lookup, beq_self_eq_true, Option.map_some]
    cases hopkB : bi₂.keysB.opk with
    | none =>
      rw [(hopk_ids.1 hopkB).2]
      rfl
    | some p =>
      rw [(hopk_ids.2 p.1 p.2 hopkB).2]
      simp only [List.lookup, beq_self_eq_true, Option.map_some]
  have hacc : SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X_a3 realPEParams)
        (CryptoVerification.E2E.acceptInput realPEParams stB₁.me
          { spkId := 1#32, spkPriv := CryptoGames.Ratchet.clampScalar bi₂.keysB.spkPriv,
            kpkId := 1#32, kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec,
            opk := bi₂.keysB.opk.map fun (i, sk) =>
              (BitVec.ofNat 32 (i.toNat + 1), CryptoGames.Ratchet.clampScalar sk) } m₁) =
      SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X_a3 realPEParams)
        (CryptoVerification.E2E.acceptInput realPEParams d0.me
          { spkId := 0#32, spkPriv := bi₂.keysB.spkPriv, kpkId := 0#32,
            kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec, opk := bi₂.keysB.opk } m₀) := by
    unfold SignalPqxdh.Model.acceptKeys CryptoVerification.E2E.acceptInput
    rw [hme₁]
    dsimp only [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept]
    rw [keyPairOf_clampScalar_a3, keyPairOf_clampScalar_a3]
    cases hopkB : bi₂.keysB.opk with
    | none =>
        rw [(hopk_ids.1 hopkB).1, (hopk_ids.1 hopkB).2]
        rfl
    | some p =>
        rw [(hopk_ids.2 p.1 p.2 hopkB).1, (hopk_ids.2 p.1 p.2 hopkB).2]
        simp only [Option.map_some, ↓reduceIte, keyPairOf_clampScalar_a3]
        rfl
  have hmk₁ : ∃ st1, CryptoVerification.SignalSession.markKyberUsed stB₁ m₁ = some st1 ∧ st1.party = .B := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    rw [hkot₁, hklr₁, hm₁_kpk]
    simp only [List.lookup, beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero,
      fileCapBytes, Nat.not_lt_zero, List.not_mem_nil, or_self]; exact ⟨_, rfl, hp₁⟩
  have hmk₀ : ∃ st0, CryptoVerification.SignalSession.markKyberUsed d0 m₀ = some st0 ∧
      CryptoVerification.SignalSession.removeOpk st0 m₀ =
        CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    dsimp only [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept]
    rw [hkeysKpk0, hm₀_kpk]
    simp only [List.lookup, beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero,
      fileCapBytes, Nat.not_lt_zero, List.not_mem_nil, or_self]
    refine ⟨_, rfl, ?_⟩
    unfold CryptoVerification.E2E.cliPqxdhDirBobAfterAccept CryptoVerification.SignalSession.markKyberUsed
    dsimp only [CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept]
    rw [hkeysKpk0, show (bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr []).kpkId = 0#32 by simp [bhExpectedPreKeyMsg, hpq0]]
    simp only [List.lookup, beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero,
      fileCapBytes, Nat.not_lt_zero, List.not_mem_nil, or_self, Option.getD_some]; rfl
  unfold pqRecvPrekeyModel
  have htr₁' : stB₁.trusts { publicKey := { bytes := u8Vec 32 hdr₁.ikAPk } } = true := htr₁
  have htr₀' : d0.trusts { publicKey := { bytes := u8Vec 32 bi₂.hdr.ikAPk } } = true := htr₀
  rw [show m₁.inner = inner from rfl, show m₀.inner = inner from rfl]
  cases htry : SignalMessage.tryFrom protoSignalCodec inner with
  | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ok msg =>
      dsimp only; rw [show m₁.idPub = u8Vec 32 hdr₁.ikAPk from rfl, show m₀.idPub = u8Vec 32 bi₂.hdr.ikAPk from rfl,
        htr₁', htr₀', hsess₁, show d0.session = none from rfl]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hpk₁, hpk₀]
      dsimp only
      unfold CryptoVerification.E2E.recvPrekeyState
      rw [show m₁.inner = inner from rfl, show m₀.inner = inner from rfl, htry]
      dsimp only
      rw [hm₁_spk, hm₁_kpk, hm₀_spk, hm₀_kpk]
      simp only [ne_eq, not_true_eq_false, or_self, ↓reduceIte]
      rw [hacc]
      cases hak : SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X_a3 realPEParams) _ with
      | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | some dk =>
          dsimp only; rw [hp₁, hme₁, keyPairOf_clampScalar_a3, keyPairOf_clampScalar_a3,
            show d0.party = .B from rfl, show d0.me = bi₂.meB from rfl, show m₁.idPub = m₀.idPub from rfl]
          cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord realPEParams.C
              (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
              ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs .B) msg .preKey rc _ with
          | mk res st =>
              cases res with
              | error e => cases e with | panic => exact Or.inl ⟨rfl, rfl⟩ | _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | ok pt =>
                  obtain ⟨hver, _, hrem, hpend⟩ := tryDecryptFromRecord_ok_props_a3 realPEParams _ _ _ _ _ _ _ hdec
                  rcases hmk₁ with ⟨st1, hmk1_eq, hst1_p⟩
                  rcases hmk₀ with ⟨st0, hmk0_eq, hst0_rm⟩
                  have hrm1_p : (CryptoVerification.SignalSession.removeOpk st1 m₁).party = .B := by
                    unfold CryptoVerification.SignalSession.removeOpk
                    cases m₁.opkId <;> exact hst1_p
                  have hst0_eq : ({ CryptoVerification.SignalSession.removeOpk st0 m₀ with
                      peerId := some ⟨⟨m₀.idPub⟩⟩,
                      session := some (CryptoVerification.E2E.responderRecordExtras bi₂.meB m₀, ⟨.B, st, 1, [1]⟩) } : PqParty) =
                    { CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs with
                      session := some (CryptoVerification.E2E.responderRecordExtras bi₂.meB m₀, ⟨.B, st, 1,
                        [1]⟩) } := by
                    rw [hst0_rm]
                    dsimp only [m₀, bhExpectedPreKeyMsg]
                    congr 1
                    exact (cliPqDirB1_props_a3 bi₂ sigs).2.2.1.symm
                  simp only [hmk1_eq, hmk0_eq]
                  exact Or.inr (Or.inr ⟨_, _, _, ⟨.B, st, 1, [1]⟩, pt, rfl, rfl, hrm1_p, rfl, rfl,
                    hst0_eq, rfl, hpend, hver, hrem, rfl⟩)

private theorem mut_exec_onRatchet_a3 {PQ α : Type}
    (m : CryptoGames.LibsignalSession.Mut CryptoGames.LibsignalSession.RatchetState α)
    (t : CryptoGames.LibsignalSession.TripleRatchet PQ) :
    CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.TripleRatchet.onRatchet m) t =
      let (r, r') := CryptoGames.LibsignalSession.Mut.exec m t.ratchet
      (r, { t with ratchet := r' }) := by
  unfold CryptoGames.LibsignalSession.TripleRatchet.onRatchet CryptoGames.LibsignalSession.zoom
  simp only [mut_exec_bind_a3, mut_exec_get_a3, mut_exec_set_a3, mut_exec_liftE_a3]

private theorem consumeMessageKey_msgType_equiv_a3 (F : CryptoGames.LibsignalSession.ShaCompress)
    (their : PublicKey) (ck : CryptoGames.LibsignalSession.ChainKey) (counter : BitVec 32)
    (ty₁ ty₂ : CryptoGames.LibsignalSession.MessageType) (rs : CryptoGames.LibsignalSession.RatchetState) :
    match CryptoGames.LibsignalSession.Mut.exec
            (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey F their ck counter ty₁) rs,
          CryptoGames.LibsignalSession.Mut.exec
            (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey F their ck counter ty₂) rs with
    | (.ok a₁, s₁), (.ok a₂, s₂) => a₁ = a₂ ∧ s₁ = s₂
    | (.error e₁, _), (.error e₂, _) => (e₁ = .panic ↔ e₂ = .panic)
    | _, _ => False := by
  unfold CryptoGames.LibsignalSession.RatchetState.consumeMessageKey
  dsimp only
  split_ifs
  · simp only [mut_exec_bind_a3]
    cases CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.RatchetState.takeSkippedKey their counter) rs with
    | mk res _ => cases res with | error _ => simp | ok opt => cases opt <;> simp [mut_exec_throw_a3, mut_exec_pure_a3]
  · simp only [mut_exec_bind_a3, mut_exec_get_a3]
    split_ifs
    · simp [mut_exec_throw_a3]
    · set body : CryptoGames.LibsignalSession.Mut CryptoGames.LibsignalSession.RatchetState
          CryptoGames.LibsignalSession.MessageKeyGenerator := do
        let chainKey ← CryptoGames.LibsignalSession.RatchetState.advanceChain F their counter
          (counter - ck.index).toNat ck
        let ck' ← CryptoGames.LibsignalSession.liftE (chainKey.nextChainKey F)
        CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey their ck'
        pure (chainKey.messageKeys F)
      cases CryptoGames.LibsignalSession.Mut.exec body rs with | mk res _ => cases res <;> simp

private theorem tripleRatchet_decrypt_msgType_equiv_a3 {PQ PQC : Type} (C : Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC) (exp : Option Bytes) (msg : SignalMessage)
    (ty₁ ty₂ : CryptoGames.LibsignalSession.MessageType) (rc : BitVec 256)
    (tr : CryptoGames.LibsignalSession.TripleRatchet PQ) :
    match CryptoGames.LibsignalSession.Mut.exec
            (CryptoGames.LibsignalSession.TripleRatchet.decrypt C spqr exp msg ty₁ rc) tr,
          CryptoGames.LibsignalSession.Mut.exec
            (CryptoGames.LibsignalSession.TripleRatchet.decrypt C spqr exp msg ty₂ rc) tr with
    | (.ok a₁, s₁), (.ok a₂, s₂) => a₁ = a₂ ∧ s₁ = s₂
    | (.error e₁, _), (.error e₂, _) => (e₁ = .panic ↔ e₂ = .panic)
    | _, _ => False := by
  unfold CryptoGames.LibsignalSession.TripleRatchet.decrypt
  simp only [mut_exec_bind_a3, mut_exec_onRatchet_a3]
  cases CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.RatchetState.ensureReceiverChain C msg.senderRatchetKey rc) tr.ratchet with
  | mk res0 r0 => cases res0 with
    | error _ => simp
    | ok ck =>
        dsimp only
        have hcmk := consumeMessageKey_msgType_equiv_a3 C.F msg.senderRatchetKey ck msg.counter ty₁ ty₂ r0
        cases h1 : CryptoGames.LibsignalSession.Mut.exec
            (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter
              ty₁) r0 with
        | mk res1 r1 =>
            cases h2 : CryptoGames.LibsignalSession.Mut.exec
                (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck
                  msg.counter ty₂) r0 with
            | mk res2 r2 =>
                rw [h1, h2] at hcmk
                cases res1 <;> cases res2
                · exact hcmk
                · exact False.elim hcmk
                · exact False.elim hcmk
                · rcases hcmk with ⟨rfl, rfl⟩
                  simp only [mut_exec_get_a3]
                  split_ifs
                  · simp [mut_exec_throw_a3]
                  cases spqr.recv tr.pqrState msg.pqRatchet with
                  | error b => cases b <;> simp [mut_exec_throw_a3]
                  | ok pair =>
                      simp only [mut_exec_bind_a3, mut_exec_pure_a3]
                      cases msg.verifyMacWithAddresses C.F exp tr.remoteIdentityKey tr.localIdentityKey
                          (CryptoGames.LibsignalSession.MessageKeyGenerator.generateKeys C.F _ pair.2).macKey
                      · simp [mut_exec_throw_a3]
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases CryptoGames.LibsignalSession.aesCbcDecrypt C.D _ _ msg.ciphertext with
                        | none => simp [mut_exec_throw_a3]
                        | some _ => simp [map_eq_bind_pure_comp, mut_exec_bind_a3, mut_exec_modify_a3, mut_exec_pure_a3]

private theorem tryDecryptFromRecord_msgType_equiv_a3 {PQ PQC : Type} [Inhabited PQ] (C : Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC) (exp : Option Bytes) (msg : SignalMessage)
    (ty₁ ty₂ : CryptoGames.LibsignalSession.MessageType) (rc : BitVec 256)
    (rec : CryptoGames.LibsignalSession.SessionState PQ) :
    match CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord C spqr exp msg ty₁ rc rec,
          CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord C spqr exp msg ty₂ rc rec with
    | (.ok a₁, s₁), (.ok a₂, s₂) => a₁ = a₂ ∧ s₁ = s₂
    | (.error e₁, _), (.error e₂, _) => (e₁ = .panic ↔ e₂ = .panic)
    | _, _ => False := by
  have hre : ∀ ty (e : CryptoGames.LibsignalSession.SignalProtocolError),
      CryptoGames.LibsignalSession.SessionState.recordError ty e = .panic ↔ e = .panic := fun _ e => by
    cases e <;> (unfold CryptoGames.LibsignalSession.SessionState.recordError; simp)
  unfold CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
  split_ifs
  · simp
  unfold CryptoGames.LibsignalSession.SessionState.tryDecryptWithState
    CryptoGames.LibsignalSession.TripleRatchet.fromSessionState
    CryptoGames.LibsignalSession.SessionState.takeRatchetState
    CryptoGames.LibsignalSession.SessionState.takePqRatchetState
  simp only [mut_exec_bind_a3, mut_exec_modifyGet_a3, mut_exec_get_a3]
  cases rec.remoteIdentity with
  | none => simp [mut_exec_throw_a3, hre]
  | some rem =>
      simp only [mut_exec_pure_a3]
      set tr0 : CryptoGames.LibsignalSession.TripleRatchet PQ :=
        ⟨⟨rec.rootKey, rec.senderChain, rec.receiverChains, rec.previousCounter,
          CryptoGames.LibsignalSession.maxForwardJumps⟩, rec.pqRatchetState, rec.localIdentity, rem⟩
      have htr := tripleRatchet_decrypt_msgType_equiv_a3 C spqr exp msg ty₁ ty₂ rc tr0
      cases h1 : CryptoGames.LibsignalSession.Mut.exec
          (CryptoGames.LibsignalSession.TripleRatchet.decrypt C spqr exp msg ty₁ rc) tr0 with
      | mk res1 _ =>
          cases h2 : CryptoGames.LibsignalSession.Mut.exec
              (CryptoGames.LibsignalSession.TripleRatchet.decrypt C spqr exp msg ty₂ rc) tr0 with
        | mk res2 _ =>
            rw [h1, h2] at htr
            cases res1 <;> cases res2
            · simp only [mut_exec_liftE_a3, hre]
              exact htr
            · exact False.elim htr
            · exact False.elim htr
            · rcases htr with ⟨rfl, rfl⟩
              simp [mut_exec_liftE_a3, mut_exec_modify_a3]

/-! ### 4.3b Per-party `send`, `receive`, and `corrupt` bridges (`PartyInvA`, `PartyInvB`) -/

private theorem epochGhost_send_pos_a3 (P : Party) (e : CryptoVerification.E2E.EpochGhost)
    (h : 0 < e.epoch) : 0 < (e.send P).epoch := by
  unfold CryptoVerification.E2E.EpochGhost.send
  dsimp only
  split_ifs <;> omega

private theorem epochGhost_recv_pos_a3 (e : CryptoVerification.E2E.EpochGhost) (rk : PublicKey)
    (h : 0 < e.epoch) : 0 < (e.recv rk).2.epoch := by
  unfold CryptoVerification.E2E.EpochGhost.recv
  cases e.chains.find? (·.1 == rk) with
  | some _ => exact h
  | none =>
    dsimp only
    omega

private structure PartyInvA {S : Setup} {l : Nat} (bi₂ : ModelDriverInstance S l) (wm : WkgInstMeta)
    (s₁ : KgModPartyState) (s₂ : BinState) : Prop where
  hp₁ : s₁.bin.party = .A
  hp₂ : s₂.party = .A
  hep : s₁.bin.epochs = s₂.epochs
  hbody : ∃ xA₀ gA,
    s₁.pq.party = .A ∧ s₁.pq.peerId = some (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes) ∧
    s₁.pq.session = some (keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1, gA) ∧
    s₁.bin.bytes = encodeRecordUnderExtras (fun _ => keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1) gA ∧
    s₂.bytes = encodeRecordUnderExtras (fun _ => xA₀) gA ∧
    PqxdhPartyInSpecDomain realPEParams { CryptoVerification.E2E.cliPqDirA bi₂ with session := some (xA₀, gA) } ∧
    gA.party = .A ∧ gA.session.pendingPreKey = !wm.aliceAcked ∧ gA.session.sessionVersion = 4 ∧
    gA.session.localIdentity = CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk ∧
    gA.session.remoteIdentity = some (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes) ∧
    xA₀.localRegistrationId = bi₂.meA.regId ∧
    xA₀.pending.preKeyId = bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) ∧
    xA₀.pending.signedPreKeyId = BitVec.ofNat 32 bi₂.hdr.spkId.toNat ∧
    xA₀.pending.baseKey = ⟨u8Vec 32 bi₂.hdr.ekAPk⟩ ∧
    xA₀.kyber = some { preKeyId := BitVec.ofNat 32 bi₂.hdr.pqspkId.toNat
                       ciphertext := kyberKey (u8Vec SignalPqxdh.kyberCtLen bi₂.hdr.kemCt) }

private structure PartyInvB {S : Setup} {l : Nat} (bi₂ : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (wm : WkgInstMeta) (bobAcc : Bool) (s₁ : KgModPartyState) (s₂ : BinState) : Prop where
  hp₁ : s₁.bin.party = .B
  hp₂ : s₂.party = .B
  hep : s₁.bin.epochs = s₂.epochs
  hbody :
    (bobAcc = false ∧ s₁.bin.bytes = [] ∧ s₂.bytes = [] ∧ s₂.epochs = { epoch := 0, chains := [] } ∧
      s₁.pq.party = .B ∧ s₁.pq.me = ⟨CryptoGames.Ratchet.clampScalar bi₂.meB.idPriv, wm.randRegIdB⟩ ∧
      s₁.pq.peerId = some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) ∧ s₁.pq.session = none ∧
      s₁.pq.signed = [(1#32, ⟨CryptoGames.Ratchet.clampScalar bi₂.keysB.spkPriv, sigs.1, 0#64⟩)] ∧
      s₁.pq.oneTime = (match bi₂.keysB.opk with
        | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (CryptoGames.Ratchet.clampScalar sk))]
        | none => []) ∧
      s₁.pq.kyberOneTime = [] ∧
      s₁.pq.kyberLastResort = [(1#32, ⟨bi₂.keysB.kpkPub, bi₂.keysB.kpkSec, sigs.2, 0#64⟩, [])]) ∨
    (bobAcc = true ∧ 0 < s₂.epochs.epoch ∧ ∃ xB₀ gB,
      s₁.pq.party = .B ∧ s₁.pq.peerId = some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) ∧
      s₁.pq.session = some (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1, gB) ∧
      s₁.bin.bytes = encodeRecordUnderExtras (fun _ => keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) gB ∧
      s₂.bytes = encodeRecordUnderExtras (fun _ => xB₀) gB ∧
      PqxdhPartyInSpecDomain realPEParams
        { CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs with session := some (xB₀, gB) } ∧
      gB.party = .B ∧ gB.session.pendingPreKey = false ∧ gB.session.sessionVersion = 4 ∧
      gB.session.remoteIdentity = some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) ∧
      xB₀.aliceBaseKey = djbKey (u8Vec 32 bi₂.hdr.ekAPk))

private theorem rewrap_partyInvA_a3 {S : Setup} {l : Nat} {bi₂ : ModelDriverInstance S l}
    {wm : WkgInstMeta} {s₁ : KgModPartyState} {s₂ : BinState} (hA : PartyInvA bi₂ wm s₁ s₂) :
    rewrapSessionRecord (keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1) s₂.bytes = s₁.bin.bytes := by
  rcases hA.hbody with ⟨xA₀, gA, _, _, _, hbytes₁, hbytes₂, hwf, _⟩
  rw [hbytes₁, hbytes₂]
  exact rewrapSessionRecord_encodeRecordUnderExtras xA₀ _ gA
    (encStateUnderExtras_len_lt_of_encodeRecord_a3 xA₀ gA (hwf.1 xA₀ gA rfl).2.2)

private theorem rewrap_partyInvB_a3 {S : Setup} {l : Nat} {bi₂ : ModelDriverInstance S l}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {wm : WkgInstMeta}
    {s₁ : KgModPartyState} {s₂ : BinState} (hB : PartyInvB bi₂ sigs wm true s₁ s₂) :
    rewrapSessionRecord (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) s₂.bytes = s₁.bin.bytes := by
  rcases hB.hbody with ⟨hfalse, _⟩ | ⟨_, _, xB₀, gB, _, _, _, hbytes₁, hbytes₂, hwf, _⟩
  · cases hfalse
  · rw [hbytes₁, hbytes₂]
    exact rewrapSessionRecord_encodeRecordUnderExtras xB₀ _ gB
      (encStateUnderExtras_len_lt_of_encodeRecord_a3 xB₀ gB (hwf.1 xB₀ gB rfl).2.2)

private theorem cliPqSend_inputs_eq_a3 (W : PEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (x : RecordExtras) (g : GhostState Bytes) (m : Bytes) (rs : BitVec 512) :
    CryptoVerification.E2E.cliPqInputs W d (encodeRecordUnderExtras (fun _ => x) g)
        (.send (partyAddress P.other)) [] (coinBytes rs) m =
      CryptoVerification.SignalSession.pqSendInputs W { d with session := some (x, g) }
        m (CryptoVerification.SignalSession.coinBytesVec64 rs) := by
  unfold CryptoVerification.E2E.cliPqInputs CryptoVerification.SignalSession.pqSendInputs
    CryptoVerification.SignalSession.pqInputs
  have hraw : CryptoVerification.E2E.cliPqDirRaw W d (encodeRecordUnderExtras (fun _ => x) g) =
      encodeDir W { d with session := some (x, g) } :=
    CryptoVerification.SignalSession.cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d x g
  rw [hraw, hp, CryptoVerification.SignalSession.coinBytesVec64_toList]

private theorem cliPqRecv_inputs_eq_a3 (W : PEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (x : RecordExtras) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) :
    CryptoVerification.E2E.cliPqInputs W d (encodeRecordUnderExtras (fun _ => x) g)
        (.recv (partyAddress P.other)) [] (keyToBytes32 rc) c =
      CryptoVerification.SignalSession.pqRecvInputs W { d with session := some (x, g) } c rc := by
  unfold CryptoVerification.E2E.cliPqInputs CryptoVerification.SignalSession.pqRecvInputs
    CryptoVerification.SignalSession.pqInputs
  have hraw : CryptoVerification.E2E.cliPqDirRaw W d (encodeRecordUnderExtras (fun _ => x) g) =
      encodeDir W { d with session := some (x, g) } :=
    CryptoVerification.SignalSession.cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d x g
  rw [hraw, hp]

private theorem cliPqRecv_inputs_nil_eq_a3 (W : PEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (hsess : d.session = none) (c : Bytes) (rc : BitVec 256) :
    CryptoVerification.E2E.cliPqInputs W d [] (.recv (partyAddress P.other)) [] (keyToBytes32 rc) c =
      CryptoVerification.SignalSession.pqRecvInputs W d c rc := by
  unfold CryptoVerification.E2E.cliPqInputs CryptoVerification.SignalSession.pqRecvInputs
    CryptoVerification.SignalSession.pqInputs
  have hraw : CryptoVerification.E2E.cliPqDirRaw W d [] = encodeDir W { d with session := none } :=
    CryptoVerification.SignalSession.cliPqDirRawSpec_nil_eq_encodeDir W d
  rw [hraw, show ({ d with session := none } : PqParty) = d by cases d; simp_all, hp]

private theorem cliPqSend_inputs_nil_eq_a3 (W : PEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (hsess : d.session = none) (m : Bytes) (rs : BitVec 512) :
    CryptoVerification.E2E.cliPqInputs W d [] (.send (partyAddress P.other)) [] (coinBytes rs) m =
      CryptoVerification.SignalSession.pqSendInputs W d m (CryptoVerification.SignalSession.coinBytesVec64 rs) := by
  unfold CryptoVerification.E2E.cliPqInputs CryptoVerification.SignalSession.pqSendInputs
    CryptoVerification.SignalSession.pqInputs
  have hraw : CryptoVerification.E2E.cliPqDirRaw W d [] = encodeDir W { d with session := none } :=
    CryptoVerification.SignalSession.cliPqDirRawSpec_nil_eq_encodeDir W d
  rw [hraw, show ({ d with session := none } : PqParty) = d by cases d; simp_all, hp,
    CryptoVerification.SignalSession.coinBytesVec64_toList]

private theorem cliPqAfter_send_eq_a3 {run₀ : CliRun} {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (x : RecordExtras) (g : GhostState Bytes) (idPeer : IdentityKey)
    (hwf : PqxdhPartyInSpecDomain realPEParams { d with session := some (x, g) })
    (hg_rem : g.session.remoteIdentity = some idPeer)
    (htr : ({ d with session := some (x, g) } : PqParty).trusts idPeer = true)
    (m : Bytes) (hm : m.length ≤ CryptoVerification.SignalSession.maxPlaintextBytes) (rs : BitVec 512) :
    CryptoVerification.E2E.cliPqAfter P (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d
        (encodeRecordUnderExtras (fun _ => x) g) (.send (partyAddress P.other)) [] (coinBytes rs) m)) =
      ((pqSendModel realPEParams { d with session := some (x, g) } m (coinBytes rs)).join).map fun (st', out) =>
        (match st'.session with | some (x', g') => encodeRecordUnderExtras (fun _ => x') g' | none => [], out) := by
  have hcap : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
  have hm_cap : ¬(m.length > CryptoVerification.SignalSession.stdinCapBytes) := by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes at hm
    omega
  have hm_max : ¬(m.length > CryptoVerification.SignalSession.maxPlaintextBytes) := by omega
  have hm32 : m.length < 2 ^ 32 := by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes at hm
    omega
  rw [cliPqSend_inputs_eq_a3 realPEParams d P hp x g m rs, CryptoVerification.E2E.cliPqAfter_eq_spec,
    (hSpec _ hwf).2.1 m (CryptoVerification.SignalSession.coinBytesVec64 rs) hm32]
  simp only [hm_cap, hm_max, ↓reduceIte, CryptoVerification.SignalSession.coinBytesVec64_toList]
  exact CryptoVerification.SignalSession.cliPqAfterSpec_pqObserve_eq realPEParams P _ _ fun st' out hmod => by
    unfold pqSendModel at hmod
    dsimp only at hmod
    cases henc : CryptoGames.LibsignalSession.SessionState.messageEncrypt realPEParams.C protoSignalCodec
        (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs g.party) m (coinBytes rs) g.session with
    | mk res s' =>
        rw [henc] at hmod
        cases res with
        | error e => cases e <;> simp at hmod
        | ok _ =>
            dsimp only at hmod
            rw [hg_rem] at hmod
            simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmod
            rcases hmod with ⟨rfl, rfl⟩
            exact ⟨hp, x, { g with session := s' }, rfl⟩

private theorem cliPqAfter_recvWhisper_eq_a3 {run₀ : CliRun} {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (x : RecordExtras) (g : GhostState Bytes) (idPeer : IdentityKey)
    (hwf : PqxdhPartyInSpecDomain realPEParams { d with session := some (x, g) })
    (hg_rem : g.session.remoteIdentity = some idPeer)
    (htr : ({ d with session := some (x, g) } : PqParty).trusts idPeer = true)
    (body : Bytes) (hblen : body.length < 2 ^ 32)
    (hcap : ¬((CryptoVerification.E2E.wireWhisper :: body).length > CryptoVerification.SignalSession.stdinCapBytes))
    (rc : BitVec 256) :
    CryptoVerification.E2E.cliPqAfter P (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d
        (encodeRecordUnderExtras (fun _ => x) g) (.recv (partyAddress P.other)) [] (keyToBytes32 rc)
        (CryptoVerification.E2E.wireWhisper :: body))) =
      ((pqRecvWhisperModel realPEParams { d with session := some (x, g) } body rc).join).map fun (st', out) =>
        (match st'.session with | some (x', g') => encodeRecordUnderExtras (fun _ => x') g' | none => [], out) := by
  rw [cliPqRecv_inputs_eq_a3 realPEParams d P hp x g _ rc, CryptoVerification.E2E.cliPqAfter_eq_spec,
    (hSpec _ hwf).2.2.1 body rc hblen]
  simp only [hcap, ↓reduceIte]
  exact CryptoVerification.SignalSession.cliPqAfterSpec_pqObserve_eq realPEParams P _ _ fun st' out hmod => by
    unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel at hmod
    dsimp only at hmod
    cases htry : SignalMessage.tryFrom protoSignalCodec body with
    | error _ =>
      rw [htry] at hmod
      simp at hmod
    | ok msg =>
        rw [htry] at hmod
        dsimp only at hmod
        cases hd : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord realPEParams.C
            (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
            ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs g.party)
            msg .whisper rc g.session with
        | mk res s' =>
            rw [hd] at hmod
            cases res with
            | error e => cases e <;> simp at hmod
            | ok pt =>
                obtain ⟨_, _, hrem',
                  _⟩ := tryDecryptFromRecord_ok_props_a3 realPEParams _ msg .whisper rc g.session s' pt hd
                dsimp only at hmod
                rw [hrem', hg_rem] at hmod
                simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmod
                rcases hmod with ⟨rfl, rfl⟩
                exact ⟨hp, x, { g with session := s' }, rfl⟩

private theorem kgModSend_a3_A {S : Setup} {l : Nat} {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bi₂ : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} (horig : wm.origRegIdA = bi₂.meA.regId)
    (hhdr0 : wm.hdr0 = bi₂.hdr) (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr)
    {s₁ : KgModPartyState} {s₂ : BinState} (hInv : PartyInvA bi₂ wm s₁ s₂)
    (m : Bytes) (hm : m.length ≤ CryptoVerification.SignalSession.maxPlaintextBytes) (rs : BitVec 512) :
    let r₁ := kgModSend realPEParams s₁ m rs
    let r₂ := CryptoVerification.E2E.cliPqSend run₀ realPEParams (CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂) s₂ m rs
    PartyInvA bi₂ wm r₁.1 r₂.1 ∧
    ((r₁.2 = [] ∧ r₂.2 = []) ∨
     (wm.aliceAcked = false ∧ ∃ inner,
       r₁.2 = CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes ∧
       r₂.2 = CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes ∧
       inner ≠ [] ∧ inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030) ∨
     (wm.aliceAcked = true ∧ ∃ inner, r₁.2 = CryptoVerification.E2E.wireWhisper :: inner ∧
       r₂.2 = CryptoVerification.E2E.wireWhisper :: inner ∧
       inner ≠ [] ∧ inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030)) := by
  dsimp only
  have hm_cap : ¬(m.length > CryptoVerification.SignalSession.stdinCapBytes) := by
    have : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
    unfold CryptoVerification.SignalSession.maxPlaintextBytes at hm
    omega
  have hm_max : ¬(m.length > CryptoVerification.SignalSession.maxPlaintextBytes) := by omega
  have hm32 : m.length < 2 ^ 32 := by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes at hm
    omega
  rcases hInv.hbody with ⟨xA₀, gA, hpq_p, hpq_peer, hpq_sess, hbytes₁, hbytes₂, hwf,
    hg_p, hg_pend, hg_ver, hg_lid, hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩
  set dA := CryptoVerification.E2E.cliPqDirA bi₂
  set stA₂ : PqParty := { dA with session := some (xA₀, gA) }
  set xA₁ := keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1
  have htr₁ : s₁.pq.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes) = true := by
    unfold PqParty.trusts
    rw [hpq_peer]
    simp
  have htr₂ : stA₂.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes) = true := by
    simp [stA₂, dA, CryptoVerification.E2E.cliPqDirA, PqParty.trusts]
  have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = dA := by
    unfold CryptoVerification.E2E.cliPqDirOf
    rw [hInv.hp₂]
  have hrun₂ := hbytes₂ ▸ cliPqAfter_send_eq_a3 hSpec dA .A rfl xA₀ gA _ hwf hg_rem htr₂ m hm rs
  unfold kgModSend CryptoVerification.E2E.cliPqSend
  rw [hdirOf, hInv.hp₂, hrun₂]
  simp only [hm_cap, hm_max, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  unfold pqSendModel
  rw [hpq_sess]
  dsimp only [stA₂]
  cases henc : CryptoGames.LibsignalSession.SessionState.messageEncrypt realPEParams.C protoSignalCodec
      (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs gA.party) m (coinBytes rs) gA.session with
  | mk res s' =>
      cases res with
      | error e => cases e <;> exact ⟨hInv, Or.inl ⟨rfl, rfl⟩⟩
      | ok msg =>
          obtain ⟨hver', hlid', hrem', hpend', hser_ne, hser_hd⟩ :=
            messageEncrypt_ok_props_a3 realPEParams _ m (coinBytes rs) gA.session s' msg henc
          dsimp only [stA₂] at htr₂
          dsimp only
          rw [hg_rem]
          simp only [htr₁, htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.join_some, Option.map_some]
          set gA' : GhostState Bytes := { gA with session := s' }
          set stA₂' : PqParty := { stA₂ with peerId := some (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes),
                                             session := some (xA₀, gA') }
          have hsend₂ : pqSendModel realPEParams stA₂ m (coinBytes rs) = some (some (stA₂',
              if gA.session.pendingPreKey then
                CryptoVerification.E2E.wirePrekey :: CryptoVerification.E2E.firstMessageBody xA₀ gA.session msg
              else CryptoVerification.E2E.wireWhisper :: msg.serialized)) := by
            unfold pqSendModel
            dsimp only [stA₂]
            rw [henc]
            dsimp only
            rw [hg_rem]
            simp only [htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          have hwf' : PqxdhPartyInSpecDomain realPEParams { dA with session := some (xA₀, gA') } :=
            (wfPq_step_r3 (X := X) hwf (PqStep.send m (CryptoVerification.SignalSession.coinBytesVec64 rs) stA₂' _ hm32
              (by simpa [CryptoVerification.SignalSession.coinBytesVec64_toList] using hsend₂))
              (by simp [stA₂', stA₂, dA, CryptoVerification.E2E.cliPqDirA,
                CryptoVerification.SignalSession.lastResortUses])).1
          have hlen_cap := honest_send_ciphertext_le_stdinCap (fun x g hs => by
            rcases (hwf.1 x g hs).1 with ⟨g₀, hR, _, hgs⟩; exact ⟨g₀, hR, hgs⟩) hm hsend₂
          refine ⟨⟨hInv.hp₁, rfl, by rw [hInv.hp₁, hInv.hep],
            ⟨xA₀, gA', hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p, by rw [hpend', hg_pend],
             by rw [hver', hg_ver], by rw [hlid', hg_lid], by rw [hrem', hg_rem],
             hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩⟩, ?_⟩
          cases hack : wm.aliceAcked
          · right
            left
            have hp_true : gA.session.pendingPreKey = true := by
              rw [hg_pend, hack]
              rfl
            simp only [hp_true, ↓reduceIte]
            have hfb₁ := firstMessageBody_eq_bhExpectedPreKeyMsg_a3 wm.randRegIdA wm.hdr1 xA₁ gA.session msg
              hg_ver (by rw [hg_lid, hhdr1]; rfl) rfl rfl rfl rfl rfl
            have hfb₀ := firstMessageBody_eq_bhExpectedPreKeyMsg_a3 wm.origRegIdA wm.hdr0 xA₀ gA.session msg
              hg_ver (by rw [hg_lid, hhdr0]) (by rw [hx_reg, horig]) (by rw [hx_opk, hhdr0])
              (by rw [hx_spk, hhdr0]) (by rw [hx_bk, hhdr0]) (by rw [hx_kyb, hhdr0])
            have hlen_in : msg.serialized.length ≤ 1_002_030 := by
              have h1 := hlen_cap.1
              simp only [hp_true, ↓reduceIte, hfb₀, List.length_cons] at h1
              have h2 := whisper_inner_len_le_preKey_wire_a3 (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 msg.serialized)
              simp only [List.length_cons] at h2
              change msg.serialized.length + 1 ≤ _ at h2
              omega
            exact ⟨trivial, msg.serialized, by rw [hfb₁], by rw [hfb₀], hser_ne, hser_hd, hlen_in⟩
          · right
            right
            have hp_false : gA.session.pendingPreKey = false := by
              rw [hg_pend, hack]
              rfl
            simp only [hp_false, Bool.false_eq_true, ↓reduceIte]
            have h1 := hlen_cap.1
            simp only [hp_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h1
            exact ⟨trivial, msg.serialized, rfl, rfl, hser_ne, hser_hd, by omega⟩

private theorem kgModSend_a3_B {S : Setup} {l : Nat} {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bi₂ : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} {bobAcc : Bool} {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvB bi₂ sigs wm bobAcc s₁ s₂)
    (m : Bytes) (hm : m.length ≤ CryptoVerification.SignalSession.maxPlaintextBytes) (rs : BitVec 512) :
    let r₁ := kgModSend realPEParams s₁ m rs
    let r₂ := CryptoVerification.E2E.cliPqSend run₀ realPEParams (CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂) s₂ m rs
    PartyInvB bi₂ sigs wm bobAcc r₁.1 r₂.1 ∧ r₁.2 = r₂.2 := by
  dsimp only
  have hm_cap : ¬(m.length > CryptoVerification.SignalSession.stdinCapBytes) := by
    have : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
    unfold CryptoVerification.SignalSession.maxPlaintextBytes at hm
    omega
  have hm_max : ¬(m.length > CryptoVerification.SignalSession.maxPlaintextBytes) := by omega
  have hm32 : m.length < 2 ^ 32 := by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes at hm
    omega
  rcases hInv.hbody with
    ⟨hb_f, hb₁, hb₂, hep0, hpq_p, hpq_me, hpq_peer, hpq_sess, hsigned, hot, hkot, hklr⟩ |
    ⟨hb_t, hep_pos, xB₀, gB, hpq_p, hpq_peer, hpq_sess, hbytes₁, hbytes₂, hwf, hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩
  · set d0 := CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept bi₂ sigs
    have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = d0 := by
      unfold CryptoVerification.E2E.cliPqDirOf
      rw [hInv.hp₂, hb₂]
      rfl
    have hrun₂ : CryptoVerification.E2E.cliPqAfter .B (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d0 []
        (.send (partyAddress Party.B.other)) [] (coinBytes rs) m)) = none := by
      rw [cliPqSend_inputs_nil_eq_a3 realPEParams d0 .B rfl rfl m rs, CryptoVerification.E2E.cliPqAfter_eq_spec,
        (hSpec d0 (wfPq_cliPqDirB0_a3 realPEParams bi₂ sigs)).2.1 m
          (CryptoVerification.SignalSession.coinBytesVec64 rs) hm32]
      simp only [hm_cap, hm_max, ↓reduceIte]
      rfl
    unfold kgModSend CryptoVerification.E2E.cliPqSend
    rw [hdirOf, hInv.hp₂, hb₂, hrun₂]
    simp only [hm_cap, hm_max, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pqSendModel, hpq_sess]
    exact ⟨hInv, trivial⟩
  · set d1 := CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs
    set stB₂ : PqParty := { d1 with session := some (xB₀, gB) }
    obtain ⟨hd1_p, _, hd1_peer, _, hd1_lr⟩ := cliPqDirB1_props_a3 bi₂ sigs
    have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = d1 := by
      unfold CryptoVerification.E2E.cliPqDirOf
      rw [hInv.hp₂, hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
      rfl
    have htr₁ : s₁.pq.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) = true := by
      unfold PqParty.trusts
      rw [hpq_peer]
      simp
    have htr₂ : stB₂.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) = true := by
      unfold PqParty.trusts
      dsimp only [stB₂]
      rw [hd1_peer]
      simp
    have hrun₂ := hbytes₂ ▸ cliPqAfter_send_eq_a3 hSpec d1 .B hd1_p xB₀ gB _ hwf hg_rem htr₂ m hm rs
    unfold kgModSend CryptoVerification.E2E.cliPqSend
    rw [hdirOf, hInv.hp₂, hrun₂]
    simp only [hm_cap, hm_max, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold pqSendModel
    rw [hpq_sess]
    dsimp only [stB₂]
    cases henc : CryptoGames.LibsignalSession.SessionState.messageEncrypt realPEParams.C protoSignalCodec
        (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs gB.party) m (coinBytes rs) gB.session with
    | mk res s' =>
        cases res with
        | error e => cases e <;> exact ⟨hInv, rfl⟩
        | ok msg =>
            obtain ⟨hver', _, hrem', hpend', _, _⟩ :=
              messageEncrypt_ok_props_a3 realPEParams _ m (coinBytes rs) gB.session s' msg henc
            dsimp only [stB₂] at htr₂
            dsimp only
            rw [hg_rem]
            simp only [htr₁, htr₂, hg_pend, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.join_some,
              Option.map_some]
            set gB' : GhostState Bytes := { gB with session := s' }
            set stB₂' : PqParty := { stB₂ with peerId := some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk),
                                               session := some (xB₀, gB') }
            have hstB₂'_eq : stB₂' = { d1 with session := some (xB₀, gB') } := by
              dsimp only [stB₂', stB₂]
              rw [← hd1_peer]
            have hsend₂ : pqSendModel realPEParams stB₂ m (coinBytes rs) =
                some (some (stB₂', CryptoVerification.E2E.wireWhisper :: msg.serialized)) := by
              unfold pqSendModel
              dsimp only [stB₂]
              rw [henc]
              dsimp only
              rw [hg_rem]
              simp only [htr₂, hg_pend, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rfl
            have hwf' : PqxdhPartyInSpecDomain realPEParams { d1 with session := some (xB₀, gB') } :=
              hstB₂'_eq ▸ (wfPq_step_r3 (X :=
                X) hwf (PqStep.send m (CryptoVerification.SignalSession.coinBytesVec64 rs) stB₂' _ hm32
                (by simpa [CryptoVerification.SignalSession.coinBytesVec64_toList] using hsend₂))
                (by rw [hstB₂'_eq]; exact Nat.lt_of_le_of_lt hd1_lr (by decide))).1
            exact ⟨⟨hInv.hp₁, rfl, by rw [hInv.hp₁, hInv.hep], Or.inr ⟨hb_t,
              epochGhost_send_pos_a3 .B s₂.epochs hep_pos,
              ⟨xB₀, gB', hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p, by rw [hpend', hg_pend],
               by rw [hver', hg_ver], by rw [hrem', hg_rem], hx_abk⟩⟩⟩, trivial⟩

private theorem kgModReceive_a3_A {S : Setup} {l : Nat} {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bi₂ : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvA bi₂ wm s₁ s₂) (c : Bytes) (hdec : bhDecodePreKeyMsgE c = none) (rc : BitVec 256) :
    (kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = none ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c rc = none) ∨
    (∃ s₁' s₂' t idx pt,
      kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = some (s₁', t, idx, pt) ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c rc = some (s₂', t, idx, pt) ∧
      PartyInvA bi₂ { wm with aliceAcked := true } s₁' s₂') := by
  unfold kgModReceive CryptoVerification.E2E.cliPqReceive
  change _ = _ ∧ _ = _ ∨ _
  rw [show cliKeygenLenOk c = CryptoVerification.E2E.cliPqLenOk c from rfl, hInv.hp₁, hInv.hp₂]
  by_cases hlen : CryptoVerification.E2E.cliPqLenOk c = false
  · simp [hlen]
  simp only [Bool.not_eq_false] at hlen
  simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hclen : c.length < 2 ^ 32 := by
    unfold CryptoVerification.E2E.cliPqLenOk CryptoVerification.E2E.shortCiphertext at hlen
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
  by_cases hpk : (c.head? == some CryptoVerification.E2E.wirePrekey) = true
  · exact Or.inl ⟨by simp [show (c.head? == some msgTypePreKey) = true from hpk], by simp [hpk]⟩
  have hpk_ne : c.head? ≠ some CryptoVerification.E2E.wirePrekey := fun heq => hpk (by simp [heq])
  have hpk_f : (c.head? == some msgTypePreKey) = false := Bool.eq_false_iff.mpr hpk
  simp only [hpk_f, show (c.head? == some CryptoVerification.E2E.wirePrekey) = false from hpk_f,
    Bool.false_eq_true, ↓reduceIte]
  rcases hInv.hbody with ⟨xA₀, gA, hpq_p, hpq_peer, hpq_sess, hbytes₁, hbytes₂, hwf,
    hg_p, hg_pend, hg_ver, hg_lid, hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩
  set dA := CryptoVerification.E2E.cliPqDirA bi₂; set stA₂ : PqParty := { dA with session := some (xA₀, gA) }
  rw [show CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = dA by unfold CryptoVerification.E2E.cliPqDirOf; rw [hInv.hp₂]]
  cases hc : c with
  | nil =>
      have hrun₂ : CryptoVerification.E2E.cliPqAfter .A
        (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams dA s₂.bytes
          (.recv (partyAddress Party.A.other)) [] (keyToBytes32 rc) [])) = none := by
        rw [hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams dA .A rfl xA₀ gA [] rc,
          (hSpec stA₂ hwf).2.2.2.2.1 [] rc (by decide) (by decide) (by decide)]; split_ifs <;> rfl
      unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
      rw [hc] at hdec
      rw [hInv.hp₂, hrun₂, hdec]
      simp [CryptoVerification.SignalSession.stdinCapBytes]
  | cons tByte body =>
      by_cases htw : tByte = CryptoVerification.E2E.wireWhisper
      · subst htw
        have hblen : body.length < 2 ^ 32 := by rw [hc] at hclen; simp at hclen; omega
        have htr₁ : s₁.pq.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes) = true := by
          unfold PqParty.trusts
          rw [hpq_peer]
          simp
        have htr₂ : stA₂.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes) = true := by
          simp [stA₂, dA, CryptoVerification.E2E.cliPqDirA, PqParty.trusts]
        by_cases hcap :
          (CryptoVerification.E2E.wireWhisper :: body).length > CryptoVerification.SignalSession.stdinCapBytes
        · have hrun₂ : CryptoVerification.E2E.cliPqAfter .A
            (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams dA s₂.bytes
              (.recv (partyAddress Party.A.other)) [] (keyToBytes32 rc) (CryptoVerification.E2E.wireWhisper :: body))) =
                none := by
            rw [hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams dA .A rfl xA₀ gA _ rc,
              (hSpec stA₂ hwf).2.2.1 body rc hblen]
            simp only [hcap, ↓reduceIte]
            rfl
          unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
          rw [hInv.hp₂, hrun₂]
          simp only [hcap, ↓reduceIte]
          exact Or.inl ⟨rfl, rfl⟩
        · have hrun₂ :=
            hbytes₂ ▸ cliPqAfter_recvWhisper_eq_a3 hSpec dA .A rfl xA₀ gA _ hwf hg_rem htr₂ body hblen hcap rc
          unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
          rw [hc] at hdec
          rw [hInv.hp₂, hrun₂, hdec]
          simp only [hcap, ↓reduceIte, beq_self_eq_true]
          unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
          rw [hpq_sess]
          dsimp only [stA₂]
          cases htry : SignalMessage.tryFrom protoSignalCodec body with
          | error _ => exact Or.inl ⟨rfl, rfl⟩
          | ok msg =>
              dsimp only
              cases hd : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord realPEParams.C
                  (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
                  ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gA.party)
                  msg .whisper rc gA.session with
              | mk res s' => cases res with
                | error e => cases e <;> exact Or.inl ⟨rfl, rfl⟩
                | ok pt =>
                    obtain ⟨hver', hlid', hrem',
                      hpend'⟩ := tryDecryptFromRecord_ok_props_a3 realPEParams _ msg .whisper rc gA.session s' pt hd
                    dsimp only [stA₂] at htr₂
                    dsimp only
                    rw [hrem', hg_rem]
                    simp only [htr₁, htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.join_some,
                      Option.map_some]
                    set gA' : GhostState Bytes := { gA with session := s' }
                    set stA₂' : PqParty := { stA₂ with peerId := some (CryptoVerification.E2E.bhIdKeyOf bi₂.idBBytes),
                                                       session := some (xA₀, gA') }
                    have hmod₂ : pqRecvWhisperModel realPEParams stA₂ body rc = some (some (stA₂', pt)) := by
                      unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
                      dsimp only [stA₂]
                      rw [htry]
                      dsimp only
                      rw [hd]
                      dsimp only
                      rw [hrem', hg_rem]
                      simp only [htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rfl
                    have hwf' : PqxdhPartyInSpecDomain realPEParams { dA with session := some (xA₀, gA') } :=
                      (wfPq_step_r3 (X := X) hwf (PqStep.recvWhisper body rc stA₂' pt hblen hmod₂)
                        (by simp [stA₂', stA₂, dA, CryptoVerification.E2E.cliPqDirA,
                          CryptoVerification.SignalSession.lastResortUses])).1
                    rw [show CryptoVerification.E2E.bhWireInnerBytes (CryptoVerification.E2E.wireWhisper :: body) =
                      some body by
                      unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec]; simp, Option.map_some, htry, hInv.hep]
                    exact Or.inr ⟨_, _, _, msg.counter.toNat + 1, padOrTruncatePlain l pt, rfl, rfl,
                      ⟨hInv.hp₁, rfl, rfl, ⟨xA₀, gA', hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p,
                        by simp [gA', hpend'], by rw [hver', hg_ver], by rw [hlid', hg_lid],
                        by rw [hrem', hg_rem], hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩⟩⟩
      · have hrun₂ : CryptoVerification.E2E.cliPqAfter .A
          (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams dA s₂.bytes
            (.recv (partyAddress Party.A.other)) [] (keyToBytes32 rc) (tByte :: body))) = none := by
          rw [hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams dA .A rfl xA₀ gA _ rc,
            (hSpec stA₂ hwf).2.2.2.2.1 (tByte :: body) rc (hc ▸ hclen) (by simp [htw]) (by rw [← hc]; exact hpk_ne)]
          split_ifs <;> rfl
        unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
        rw [hc] at hdec
        rw [hInv.hp₂, hrun₂, hdec]
        simp [beq_eq_false_iff_ne.mpr htw]

private theorem kgModReceive_a3_B_preAccept {S : Setup} {l : Nat} {run₀ : CliRun}
    (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    {bi₂ : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} (horig : wm.origRegIdA = bi₂.meA.regId)
    (hhdr0 : wm.hdr0 = bi₂.hdr) (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr)
    (hspk0 : bi₂.hdr.spkId = 0) (hpq0 : bi₂.hdr.pqspkId = 0)
    (hkeysSpk0 : bi₂.keysB.spkId = 0#32) (hkeysKpk0 : bi₂.keysB.kpkId = 0#32)
    (hopkMatch : bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = bi₂.keysB.opk.map Prod.fst)
    (hopkLt : ∀ i sk, bi₂.keysB.opk = some (i, sk) → i.toNat < 100)
    {s₁ : KgModPartyState} {s₂ : BinState} (hInv : PartyInvB bi₂ sigs wm false s₁ s₂)
    (inner : Bytes) (hinner_len : inner.length ≤ 1_002_030) (rc : BitVec 256) :
    let c₁ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes
    let c₀ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes
    (kgModReceive X_a3 realPEParams l wm.randRegIdA wm.hdr1 s₁ c₁ rc = none ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c₀ rc = none) ∨
    (∃ s₁' s₂' t idx pt,
      kgModReceive X_a3 realPEParams l wm.randRegIdA wm.hdr1 s₁ c₁ rc = some (s₁', t, idx, pt) ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c₀ rc = some (s₂', t, idx, pt) ∧
      PartyInvB bi₂ sigs { wm with bobRemoteRegId := wm.randRegIdA, bobAcc := true } true s₁' s₂') := by
  intro c₁ c₀
  rcases hInv.hbody with
    ⟨_, hb₁, hb₂, hep0, hpq_p, hpq_me, hpq_peer, hpq_sess, hsigned, hot, hkot, hklr⟩ | ⟨hfalse, _⟩
  · set m₁ := bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner
    set m₀ := bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner
    have hdec₁ : bhDecodePreKeyMsgE c₁ = some m₁ := bhDecodePreKeyMsgE_wirePrekey_kg m₁
    have hdec₀ : bhDecodePreKeyMsgE c₀ = some m₀ := bhDecodePreKeyMsgE_wirePrekey_kg m₀
    have hcap_val : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
    have hm₁_in : m₁.inner.length = inner.length := rfl
    have hm₀_in : m₀.inner.length = inner.length := rfl
    have hc₁_le : c₁.length ≤ CryptoVerification.SignalSession.stdinCapBytes :=
      (preKeyMsgFields_wire_len_le_a3 m₁ (by omega)).trans (by omega)
    have hc₀_le : c₀.length ≤ CryptoVerification.SignalSession.stdinCapBytes :=
      (preKeyMsgFields_wire_len_le_a3 m₀ (by omega)).trans (by omega)
    have hlen₁ : CryptoVerification.E2E.cliPqLenOk c₁ = true := by
      unfold CryptoVerification.E2E.cliPqLenOk CryptoVerification.E2E.shortCiphertext
      rw [hdec₁]
      have hlt : c₁.length < 2 ^ 32 := by omega
      have hin : m₁.inner.length + 2048 < 2 ^ 32 := by omega
      simp only [hlt, hin, decide_true, Bool.and_self]
    have hlen₀ : CryptoVerification.E2E.cliPqLenOk c₀ = true := by
      unfold CryptoVerification.E2E.cliPqLenOk CryptoVerification.E2E.shortCiphertext
      rw [hdec₀]
      have hlt : c₀.length < 2 ^ 32 := by omega
      have hin : m₀.inner.length + 2048 < 2 ^ 32 := by omega
      simp only [hlt, hin, decide_true, Bool.and_self]
    have hcap₁ : ¬(c₁.length > CryptoVerification.SignalSession.stdinCapBytes) := by omega
    have hcap₀ : ¬(c₀.length > CryptoVerification.SignalSession.stdinCapBytes) := by omega
    set d0 := CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept bi₂ sigs
    set d1 := CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs
    have hwf0 := wfPq_cliPqDirB0_a3 realPEParams bi₂ sigs
    have hrec := recvPrekeyState_keygen_equiv_a3 bi₂ sigs wm.randRegIdA wm.randRegIdB
      hspk0 hpq0 hkeysSpk0 hkeysKpk0 hopkMatch hopkLt s₁.pq hpq_p hpq_me hpq_peer hpq_sess
      hsigned hot hkot hklr inner rc
    have hm₁_eq : m₁ = bhExpectedPreKeyMsg wm.randRegIdA (shiftHdrUp bi₂.hdr) inner := by
      simp [m₁, hhdr1]
    have hm₀_eq : m₀ = bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr inner := by simp [m₀, horig, hhdr0]
    have hrun₂ : CryptoVerification.E2E.cliPqAfter .B (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d0 []
        (.recv (partyAddress Party.B.other)) [] (keyToBytes32 rc) c₀)) =
        ((pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc).join).map fun (st', out) =>
          (match st'.session with | some (x', g') => encodeRecordUnderExtras (fun _ => x') g' | none => [], out) := by
      rw [cliPqRecv_inputs_nil_eq_a3 realPEParams d0 .B rfl rfl c₀ rc, CryptoVerification.E2E.cliPqAfter_eq_spec,
        (hSpec d0 hwf0).2.2.2.1 m₀ rc (by dsimp [m₀, bhExpectedPreKeyMsg]; omega)
          (fun _ _ hs => by simp [d0, CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept] at hs)]
      simp only [show ¬((CryptoVerification.E2E.wirePrekey :: m₀.bytes).length >
        CryptoVerification.SignalSession.stdinCapBytes) from hcap₀, ↓reduceIte]
      exact CryptoVerification.SignalSession.cliPqAfterSpec_pqObserve_eq realPEParams .B _ _ fun st' out hmod => by
        rw [hm₀_eq] at hmod
        rcases hrec with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, xB₀, gB, _, _, h2, _, _, _, hst0_eq, _⟩
        · rw [h2] at hmod
          cases hmod
        · rw [h2] at hmod
          cases hmod
        · rw [h2] at hmod
          simp only [Option.some.injEq, Prod.mk.injEq] at hmod
          rcases hmod with ⟨rfl, rfl⟩
          exact ⟨by rw [hst0_eq]; exact (cliPqDirB1_props_a3 bi₂ sigs).1, xB₀, gB, by rw [hst0_eq]⟩
    unfold kgModReceive CryptoVerification.E2E.cliPqReceive
    rw [show cliKeygenLenOk c₁ = CryptoVerification.E2E.cliPqLenOk c₁ from rfl, hlen₁, hlen₀,
      hInv.hp₁, hInv.hp₂, hdec₁, hdec₀, hb₁, hb₂,
      show CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ =
        d0 by unfold CryptoVerification.E2E.cliPqDirOf; rw [hInv.hp₂, hb₂]; rfl]
    have hbe₁ : (c₁ == msgTypePreKey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m₁.inner).bytes) = true := by
      simp [c₁, m₁, msgTypePreKey, CryptoVerification.E2E.wirePrekey, bhExpectedPreKeyMsg]
    have hbe₀ : (c₀ ==
      CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr m₀.inner).bytes) = true := by
      simp [c₀, m₀, horig, hhdr0, bhExpectedPreKeyMsg]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.true_or, hbe₁, hbe₀]
    unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
    rw [hInv.hp₂, hb₂, hrun₂, hdec₁]
    simp only [hcap₁, ↓reduceIte]
    rw [hm₁_eq, hm₀_eq]
    rcases hrec with ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨stB₁', stB₀', xB₀, gB, pt, h1, h2, hp₁', hpeer₁', hsess₁', hst0_eq, hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩
    · rw [h1, h2]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2]
      dsimp only
      rw [hsess₁', hst0_eq]
      simp only [Option.join_some, Option.map_some]
      have htry_ok : ∃ msg, SignalMessage.tryFrom protoSignalCodec inner = .ok msg := by
        unfold pqRecvPrekeyModel at h2
        dsimp only [bhExpectedPreKeyMsg] at h2
        cases ht : SignalMessage.tryFrom protoSignalCodec inner with
        | error _ =>
          rw [ht] at h2
          simp at h2 | ok msg => exact ⟨msg, rfl⟩
      rcases htry_ok with ⟨msg, htry⟩
      rw [show CryptoVerification.E2E.bhWireInnerBytes c₁ = some inner by unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec₁]; rfl,
        show CryptoVerification.E2E.bhWireInnerBytes c₀ = some inner by unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec₀]; rfl,
        Option.map_some, htry, hInv.hep, hep0]
      have hwf' : PqxdhPartyInSpecDomain realPEParams { d1 with session := some (xB₀, gB) } :=
        hst0_eq ▸ (wfPq_step_r3 hwf0 (PqStep.recvPrekey (bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr inner) rc stB₀' pt
          (by dsimp [bhExpectedPreKeyMsg]; omega)
          (fun _ _ hs => by simp [CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept] at hs) h2)
          (by rw [hst0_eq]; exact Nat.lt_of_le_of_lt (cliPqDirB1_props_a3 bi₂ sigs).2.2.2.2 (by decide))).1
      have hreg_eq : (bhExpectedPreKeyMsg wm.randRegIdA (shiftHdrUp bi₂.hdr) inner).regId = wm.randRegIdA := rfl
      exact Or.inr ⟨_, _, _, msg.counter.toNat + 1, padOrTruncatePlain l pt, rfl, rfl,
        ⟨hInv.hp₁, rfl, rfl, Or.inr ⟨rfl, by simp [CryptoVerification.E2E.EpochGhost.recv],
          ⟨xB₀, gB, hp₁', hpeer₁', by rw [hsess₁', hreg_eq, hhdr1], by rw [hreg_eq, hhdr1], rfl,
           hwf', hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩⟩⟩⟩
  · cases hfalse

private theorem kgModReceive_a3_B_malformed {S : Setup} {l : Nat}
    {run₀ : CliRun} {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bi₂ : ModelDriverInstance S l}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr)
    {bobAcc : Bool} {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvB bi₂ sigs wm bobAcc s₁ s₂)
    (c : Bytes) (hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob bobAcc bi₂.hdr c = true)
    (rc : BitVec 256) :
    kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = none ∧
    CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c rc = none := by
  have hdec := CryptoVerification.E2E.bhMalformedPreKeyForBob_imp_decode_none hmal
  have hmal1 : CryptoVerification.E2E.bhMalformedPreKeyForBob bobAcc wm.hdr1 c = true := by
    rw [hhdr1]; exact hmal
  unfold kgModReceive CryptoVerification.E2E.cliPqReceive
  rw [show cliKeygenLenOk c = CryptoVerification.E2E.cliPqLenOk c from rfl, hInv.hp₁, hInv.hp₂, hdec]
  by_cases hlen : CryptoVerification.E2E.cliPqLenOk c = false
  · simp [hlen]
  · simp only [Bool.not_eq_false] at hlen
    simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hclen : c.length < 2 ^ 32 := by
      unfold CryptoVerification.E2E.cliPqLenOk CryptoVerification.E2E.shortCiphertext at hlen
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
    rcases hInv.hbody with
      ⟨hb_f, hb₁, hb₂, _, _, _, _, _, _, _, _, _⟩ |
      ⟨hb_t, _, xB₀, gB, _, _, _, hbytes₁, hbytes₂, hwf, _, _, hg_ver, _, hx_abk⟩
    · subst hb_f
      set d0 := CryptoVerification.E2E.cliPqxdhDirBobBeforeAccept bi₂ sigs
      have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = d0 := by
        unfold CryptoVerification.E2E.cliPqDirOf; rw [hInv.hp₂, hb₂]; rfl
      have hwf0 := wfPq_cliPqDirB0_a3 realPEParams bi₂ sigs
      obtain ⟨body, hc_eq, hrej⟩ :=
        CryptoVerification.E2E.pksmRejectedAt_of_bhMalformedPreKeyForBob (st := d0) hmal
          (fun _ => rfl) (fun h => by cases h)
      have hblen : body.length < 2 ^ 32 := by rw [hc_eq] at hclen; simp at hclen; omega
      have hrun₂ :
          CryptoVerification.E2E.cliPqAfter .B
              (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d0 []
                (.recv (partyAddress Party.B.other)) [] (keyToBytes32 rc) c)) = none := by
        rw [hc_eq, cliPqRecv_inputs_nil_eq_a3 realPEParams d0 .B rfl rfl _ rc,
          (hSpec d0 hwf0).2.2.2.2.2 body rc hblen hrej]
        split_ifs <;> rfl
      simp only [hb₁, hb₂, List.isEmpty_nil, Bool.not_true, hmal1, hmal, ↓reduceIte, hdirOf]
      constructor
      · unfold kgModRecv kgModRecvModel
        split_ifs
        · rfl
        · rw [hdec, hc_eq]; simp [CryptoVerification.E2E.wirePrekey, CryptoVerification.E2E.wireWhisper]
      · unfold CryptoVerification.E2E.cliPqRecv
        rw [hInv.hp₂, hb₂, hrun₂]; rfl
    · subst hb_t
      set d1 := CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs
      set stB₂ : PqParty := { d1 with session := some (xB₀, gB) }
      obtain ⟨hd1_p, _, _, _, _⟩ := cliPqDirB1_props_a3 bi₂ sigs
      have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = d1 := by
        unfold CryptoVerification.E2E.cliPqDirOf
        rw [hInv.hp₂, hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]; rfl
      have he₁ : s₁.bin.bytes.isEmpty = false := by
        rw [hbytes₁, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
      have he₂ : s₂.bytes.isEmpty = false := by
        rw [hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
      obtain ⟨body, hc_eq, hrej⟩ :=
        CryptoVerification.E2E.pksmRejectedAt_of_bhMalformedPreKeyForBob (st := stB₂) hmal
          (fun h => by cases h) (fun _ x g hs => by
            rcases Option.some.inj hs with ⟨rfl, rfl⟩
            exact ⟨hx_abk, by rw [hg_ver]; rfl⟩)
      have hblen : body.length < 2 ^ 32 := by rw [hc_eq] at hclen; simp at hclen; omega
      have hrun₂ :
          CryptoVerification.E2E.cliPqAfter .B
              (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d1 s₂.bytes
                (.recv (partyAddress Party.B.other)) [] (keyToBytes32 rc) c)) = none := by
        rw [hc_eq, hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams d1 .B hd1_p xB₀ gB _ rc,
          (hSpec stB₂ hwf).2.2.2.2.2 body rc hblen hrej]
        split_ifs <;> rfl
      simp only [he₁, he₂, Bool.not_false, hmal1, hmal, ↓reduceIte, hdirOf]
      constructor
      · unfold kgModRecv kgModRecvModel
        split_ifs
        · rfl
        · rw [hdec, hc_eq]; simp [CryptoVerification.E2E.wirePrekey, CryptoVerification.E2E.wireWhisper]
      · unfold CryptoVerification.E2E.cliPqRecv
        rw [hInv.hp₂, hrun₂]; rfl

private theorem kgModReceive_a3_B_postAccept_whisper {S : Setup} {l : Nat} {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bi₂ : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr) {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvB bi₂ sigs wm true s₁ s₂) (c : Bytes) (hdec : bhDecodePreKeyMsgE c = none) (rc : BitVec 256) :
    (kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = none ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c rc = none) ∨
    (∃ s₁' s₂' t idx pt,
      kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = some (s₁', t, idx, pt) ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c rc = some (s₂', t, idx, pt) ∧
      PartyInvB bi₂ sigs wm true s₁' s₂') := by
  by_cases hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob true bi₂.hdr c = true
  · exact Or.inl (kgModReceive_a3_B_malformed hSpec hhdr1 hInv c hmal rc)
  have hmal_f : CryptoVerification.E2E.bhMalformedPreKeyForBob true bi₂.hdr c = false :=
    Bool.eq_false_iff.mpr hmal
  have hmal1_f : CryptoVerification.E2E.bhMalformedPreKeyForBob true wm.hdr1 c = false := by
    rw [hhdr1]; exact hmal_f
  rcases hInv.hbody with ⟨hfalse, _⟩ |
    ⟨_, hep_pos, xB₀, gB, hpq_p, hpq_peer, hpq_sess, hbytes₁, hbytes₂, hwf, hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩
  · cases hfalse
  · set d1 := CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs
    set stB₂ : PqParty := { d1 with session := some (xB₀, gB) }
    obtain ⟨hd1_p, _, hd1_peer, _, hd1_lr⟩ := cliPqDirB1_props_a3 bi₂ sigs
    have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = d1 := by
      unfold CryptoVerification.E2E.cliPqDirOf
      rw [hInv.hp₂, hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]; rfl
    have he₁ : s₁.bin.bytes.isEmpty = false := by
      rw [hbytes₁, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
    have he₂ : s₂.bytes.isEmpty = false := by
      rw [hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
    have hne₁ : (s₁.bin.bytes.isEmpty || s₁.bin.epochs.epoch == 0) = false := by
      rw [he₁, hInv.hep]
      simp [Nat.ne_of_gt hep_pos]
    have hne₂ : (s₂.bytes.isEmpty || s₂.epochs.epoch == 0) = false := by
      rw [he₂]
      simp [Nat.ne_of_gt hep_pos]
    unfold kgModReceive CryptoVerification.E2E.cliPqReceive
    rw [show cliKeygenLenOk c = CryptoVerification.E2E.cliPqLenOk c from rfl, hInv.hp₁, hInv.hp₂, hdec, hne₁,
      hne₂, hdirOf]
    simp only [he₁, he₂, Bool.not_false, hmal1_f, hmal_f, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : CryptoVerification.E2E.cliPqLenOk c = false
    · simp [hlen]
    simp only [Bool.not_eq_false] at hlen
    simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hclen : c.length < 2 ^ 32 := by
      unfold CryptoVerification.E2E.cliPqLenOk CryptoVerification.E2E.shortCiphertext at hlen
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
    cases hc : c with
    | nil => simp [msgTypeWhisper, CryptoVerification.E2E.wireWhisper]
    | cons tByte body =>
        by_cases htw : tByte = CryptoVerification.E2E.wireWhisper
        · subst htw
          have hblen : body.length < 2 ^ 32 := by rw [hc] at hclen; simp at hclen; omega
          simp only [show ((CryptoVerification.E2E.wireWhisper :: body).head? == some msgTypeWhisper) = true from rfl,
            show ((CryptoVerification.E2E.wireWhisper :: body).head? == some CryptoVerification.E2E.wireWhisper) =
              true from rfl, ↓reduceIte]
          have htr₁ : s₁.pq.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) = true := by
            unfold PqParty.trusts
            rw [hpq_peer]
            simp
          have htr₂ : stB₂.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) = true := by
            unfold PqParty.trusts
            dsimp only [stB₂]
            rw [hd1_peer]
            simp
          by_cases hcap :
            (CryptoVerification.E2E.wireWhisper :: body).length > CryptoVerification.SignalSession.stdinCapBytes
          · have hrun₂ : CryptoVerification.E2E.cliPqAfter .B
              (run₀ (CryptoVerification.E2E.cliPqInputs realPEParams d1 s₂.bytes
                (.recv (partyAddress Party.B.other)) [] (keyToBytes32 rc)
                  (CryptoVerification.E2E.wireWhisper :: body))) = none := by
              rw [hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams d1 .B hd1_p xB₀ gB _ rc,
                (hSpec stB₂ hwf).2.2.1 body rc hblen]
              simp only [hcap, ↓reduceIte]
              rfl
            unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
            rw [hInv.hp₂, hrun₂]
            simp only [hcap, ↓reduceIte]
            exact Or.inl ⟨rfl, rfl⟩
          · have hrun₂ :=
              hbytes₂ ▸ cliPqAfter_recvWhisper_eq_a3 hSpec d1 .B hd1_p xB₀ gB _ hwf hg_rem htr₂ body hblen hcap rc
            unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
            rw [hc] at hdec
            rw [hInv.hp₂, hrun₂, hdec]
            simp only [hcap, ↓reduceIte, beq_self_eq_true]
            unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
            rw [hpq_sess]
            dsimp only [stB₂]
            cases htry : SignalMessage.tryFrom protoSignalCodec body with
            | error _ => exact Or.inl ⟨rfl, rfl⟩
            | ok msg =>
                dsimp only
                cases hd : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord realPEParams.C
                    (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
                    ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gB.party)
                    msg .whisper rc gB.session with
                | mk res s' => cases res with
                  | error e => cases e <;> exact Or.inl ⟨rfl, rfl⟩
                  | ok pt =>
                      obtain ⟨hver', _, hrem',
                        hpend'⟩ := tryDecryptFromRecord_ok_props_a3 realPEParams _ msg .whisper rc gB.session s' pt hd
                      dsimp only [stB₂] at htr₂
                      dsimp only
                      rw [hrem', hg_rem]
                      simp only [htr₁, htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.join_some,
                        Option.map_some]
                      set gB' : GhostState Bytes := { gB with session := s' }
                      set stB₂' : PqParty :=
                        { stB₂ with peerId := some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk),
                                                         session := some (xB₀, gB') }
                      have hstB₂'_eq : stB₂' = { d1 with session := some (xB₀, gB') } := by
                        dsimp only [stB₂', stB₂]
                        rw [← hd1_peer]
                      have hmod₂ : pqRecvWhisperModel realPEParams stB₂ body rc = some (some (stB₂', pt)) := by
                        unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
                        dsimp only [stB₂]
                        rw [htry]
                        dsimp only
                        rw [hd]
                        dsimp only
                        rw [hrem', hg_rem]
                        simp only [htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        rfl
                      have hwf' : PqxdhPartyInSpecDomain realPEParams { d1 with session := some (xB₀, gB') } :=
                        hstB₂'_eq ▸ (wfPq_step_r3 (X := X) hwf (PqStep.recvWhisper body rc stB₂' pt hblen hmod₂)
                          (by rw [hstB₂'_eq]; exact Nat.lt_of_le_of_lt hd1_lr (by decide))).1
                      rw [show CryptoVerification.E2E.bhWireInnerBytes (CryptoVerification.E2E.wireWhisper :: body) =
                        some body by
                        unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec]; simp, Option.map_some, htry, hInv.hep]
                      exact Or.inr ⟨_, _, _, msg.counter.toNat + 1, padOrTruncatePlain l pt, rfl, rfl,
                        ⟨hInv.hp₁, rfl, rfl, Or.inr ⟨rfl, epochGhost_recv_pos_a3 s₂.epochs msg.senderRatchetKey hep_pos,
                          ⟨xB₀, gB', hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p, hpend',
                           by rw [hver', hg_ver], by rw [hrem', hg_rem], hx_abk⟩⟩⟩⟩
        · have htw_f : (tByte == CryptoVerification.E2E.wireWhisper) = false := beq_eq_false_iff_ne.mpr htw
          simp [htw_f, show (tByte == msgTypeWhisper) = false from htw_f]

private theorem kgModReceive_a3_B_postAccept_prekey {S : Setup} {l : Nat} {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bi₂ : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {wm : WkgInstMeta} (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr)
    {s₁ : KgModPartyState} {s₂ : BinState} (hInv : PartyInvB bi₂ sigs wm true s₁ s₂)
    (c : Bytes) (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hdec : bhDecodePreKeyMsgE c = some m) (hhdr_m : bhHdrOfPreKeyMsg m = wm.hdr1)
    (hcap_c : c.length ≤ CryptoVerification.SignalSession.stdinCapBytes)
    (hshort_c : CryptoVerification.E2E.shortCiphertext c = true)
    (hinner_lt : m.inner.length + 2048 < 2 ^ 32) (rc : BitVec 256) :
    let c₂ := CryptoVerification.E2E.wireWhisper :: m.inner
    (kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = none ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c₂ rc = none) ∨
    (∃ s₁' s₂' t idx pt,
      kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = some (s₁', t, idx, pt) ∧
      CryptoVerification.E2E.cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c₂ rc = some (s₂', t, idx, pt) ∧
      PartyInvB bi₂ sigs wm true s₁' s₂') := by
  intro c₂
  rcases hInv.hbody with ⟨hfalse, _⟩ |
    ⟨_, hep_pos, xB₀, gB, hpq_p, hpq_peer, hpq_sess, hbytes₁, hbytes₂, hwf, hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩
  · cases hfalse
  · set d1 := CryptoVerification.E2E.cliPqxdhDirBobAfterAccept bi₂ sigs
    set stB₂ : PqParty := { d1 with session := some (xB₀, gB) }
    obtain ⟨hd1_p, _, hd1_peer, _, hd1_lr⟩ := cliPqDirB1_props_a3 bi₂ sigs
    have hc₂_le : c₂.length ≤ c.length := by
      rw [(bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1]
      exact whisper_inner_len_le_preKey_wire_a3 m
    have hcap_val : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
    have hdec₂ : bhDecodePreKeyMsgE c₂ = none :=
      bhDecodePreKeyMsgE_head_ne_kg
        (by simp [c₂, CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey])
    have hlen₁ : CryptoVerification.E2E.cliPqLenOk c = true := by
      unfold CryptoVerification.E2E.cliPqLenOk
      rw [hshort_c, hdec]
      simp only [hinner_lt, decide_true, Bool.and_self]
    have hlen₂ : CryptoVerification.E2E.cliPqLenOk c₂ = true := by
      unfold CryptoVerification.E2E.cliPqLenOk CryptoVerification.E2E.shortCiphertext
      rw [hdec₂]
      have hlt : c₂.length < 2 ^ 32 := by omega
      simp only [hlt, decide_true, Bool.and_true]
    have hdirOf : CryptoVerification.E2E.cliPqDirOf bi₂ sigs s₂ = d1 := by
      unfold CryptoVerification.E2E.cliPqDirOf
      rw [hInv.hp₂, hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
      rfl
    have hne₁ : (s₁.bin.bytes.isEmpty || s₁.bin.epochs.epoch == 0) = false := by
      rw [hbytes₁, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false, hInv.hep]
      simp [Nat.ne_of_gt hep_pos]
    have hne₂ : (s₂.bytes.isEmpty || s₂.epochs.epoch == 0) = false := by
      rw [hbytes₂, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false]
      simp [Nat.ne_of_gt hep_pos]
    have mid_eq : (⟨⟨m.idPub⟩⟩ : IdentityKey) = CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk := by
      have hik := congrArg SignalPqxdh.HandshakeHdr.ikAPk hhdr_m
      dsimp only [bhHdrOfPreKeyMsg] at hik
      rw [hhdr1] at hik
      dsimp only [shiftHdrUp] at hik
      unfold CryptoVerification.E2E.bhIdKeyOf
      congr 2
      rw [← hik, CryptoVerification.E2E.u8Vec_vecU8_eq]
    have hmatch₁ : CryptoVerification.SignalSession.PqSessionMatches
        (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) gB m := by
      refine ⟨?_, hg_ver⟩
      unfold keygenExtrasB CryptoGames.LibsignalSession.PublicKey.serialize djbKey
      have hek := congrArg SignalPqxdh.HandshakeHdr.ekAPk hhdr_m
      dsimp only [bhHdrOfPreKeyMsg] at hek
      rw [show m.baseKey = u8Vec 32 wm.hdr1.ekAPk by rw [← hek, CryptoVerification.E2E.u8Vec_vecU8_eq]]
      rfl
    have htr₁ : s₁.pq.trusts ⟨⟨m.idPub⟩⟩ = true := by
      unfold PqParty.trusts
      rw [mid_eq, hpq_peer]
      simp
    have htr₂ : stB₂.trusts (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) = true := by
      unfold PqParty.trusts
      dsimp only [stB₂]
      rw [hd1_peer]
      simp
    have hc₂_len : (CryptoVerification.E2E.wireWhisper :: m.inner).length = c₂.length := rfl
    have hrun₂ := hbytes₂ ▸ cliPqAfter_recvWhisper_eq_a3 hSpec d1 .B hd1_p xB₀ gB _ hwf hg_rem htr₂ m.inner
      (by omega) (by rw [hc₂_len]; omega) rc
    unfold kgModReceive CryptoVerification.E2E.cliPqReceive
    rw [show cliKeygenLenOk c = CryptoVerification.E2E.cliPqLenOk c from rfl, hlen₁, hlen₂, hInv.hp₁, hInv.hp₂,
      hdec, hdec₂, hne₁, hne₂, hdirOf]
    have hmal2 : CryptoVerification.E2E.bhMalformedPreKeyForBob (!s₂.bytes.isEmpty) bi₂.hdr c₂ = false := by
      unfold CryptoVerification.E2E.bhMalformedPreKeyForBob
      rw [hdec₂]
      simp [c₂, CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhdr_m, beq_self_eq_true,
      show (c₂.head? == some CryptoVerification.E2E.wireWhisper) = true from rfl, hmal2]
    unfold kgModRecv kgModRecvModel CryptoVerification.E2E.cliPqRecv
    rw [hInv.hp₂, hrun₂, hdec]
    simp only [show ¬(c.length > CryptoVerification.SignalSession.stdinCapBytes) by omega, ↓reduceIte]
    unfold pqRecvPrekeyModel pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
    rw [hpq_sess]
    dsimp only [stB₂]
    have htr₂' : ({ d1 with session := some (xB₀, gB) } : PqParty).trusts
      (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk) = true := htr₂
    cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
    | error _ => exact Or.inl ⟨rfl, rfl⟩
    | ok msg =>
        dsimp only
        simp only [htr₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmatch₁,
          show ¬(gB.session.remoteIdentity ≠ some ⟨⟨m.idPub⟩⟩) by rw [hg_rem, mid_eq]; simp]
        have hmt := tryDecryptFromRecord_msgType_equiv_a3 realPEParams.C
          (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
          ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gB.party)
          msg .preKey .whisper rc gB.session
        cases hd₁ : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord realPEParams.C
            (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
            ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gB.party)
            msg .preKey rc gB.session with
        | mk res₁ s₁' =>
            cases hd₂ : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord realPEParams.C
                (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
                ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gB.party)
                msg .whisper rc gB.session with
            | mk res₂ s₂' =>
              rw [hd₁, hd₂] at hmt
              cases res₁ <;> cases res₂
              · rename_i e₁ e₂
                cases e₁ <;> cases e₂ <;> exact Or.inl ⟨rfl, rfl⟩
              · exact False.elim hmt
              · exact False.elim hmt
              · rename_i pt₁ pt₂
                rcases hmt with ⟨rfl, rfl⟩
                obtain ⟨hver', _, hrem',
                  hpend'⟩ := tryDecryptFromRecord_ok_props_a3 realPEParams _ msg .whisper rc gB.session s₁' pt₁ hd₂
                dsimp only
                rw [hrem', hg_rem]
                simp only [htr₂', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.join_some, Option.map_some]
                set gB' : GhostState Bytes := { gB with session := s₁' }
                set stB₂' : PqParty := { stB₂ with peerId := some (CryptoVerification.E2E.bhIdKeyOf bi₂.hdr.ikAPk),
                                                   session := some (xB₀, gB') }
                have hstB₂'_eq : stB₂' = { d1 with session := some (xB₀, gB') } := by
                  dsimp only [stB₂', stB₂]
                  rw [← hd1_peer]
                have hmod₂ : pqRecvWhisperModel realPEParams stB₂ m.inner rc = some (some (stB₂', pt₁)) := by
                  unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
                  dsimp only [stB₂]
                  rw [htry]
                  dsimp only
                  rw [hd₂]
                  dsimp only
                  rw [hrem', hg_rem]
                  simp only [htr₂', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rfl
                have hwf' : PqxdhPartyInSpecDomain realPEParams { d1 with session := some (xB₀, gB') } :=
                  hstB₂'_eq ▸ (wfPq_step_r3 (X := X) hwf (PqStep.recvWhisper (X :=
                    X) m.inner rc stB₂' pt₁ (by omega) hmod₂)
                    (by rw [hstB₂'_eq]; exact Nat.lt_of_le_of_lt hd1_lr (by decide))).1
                rw [show CryptoVerification.E2E.bhWireInnerBytes c = some m.inner by unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec],
                  show CryptoVerification.E2E.bhWireInnerBytes c₂ = some m.inner by unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec₂]; simp [c₂],
                  Option.map_some, htry, hInv.hep]
                exact Or.inr ⟨_, _, _, msg.counter.toNat + 1, padOrTruncatePlain l pt₁, rfl, rfl,
                  ⟨hInv.hp₁, rfl, rfl, Or.inr ⟨rfl, epochGhost_recv_pos_a3 s₂.epochs msg.senderRatchetKey hep_pos,
                    ⟨xB₀, gB', hpq_p, by rw [mid_eq], rfl, rfl, rfl, hwf', hg_p, hpend',
                     by rw [hver', hg_ver], by rw [hrem', hg_rem], hx_abk⟩⟩⟩⟩

/-! ### 4.4 `GameState` relation (`TransRel`, `InstGsRel`) and local SM oracle bridges -/

private def TransRel {l : Nat} (wm : WkgInstMeta) (r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes) : Prop :=
  r₁.pos = r₂.pos ∧ r₁.msg = r₂.msg ∧
  ((r₁.ct = r₂.ct ∧ (r₁.pos.sender = .A → r₁.ct = [] ∨
      ∃ inner, r₁.ct = CryptoVerification.E2E.wireWhisper :: inner ∧
        inner ≠ [] ∧ inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030)) ∨
   (r₁.pos.sender = .A ∧ ∃ inner,
      r₁.ct = CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes ∧
      r₂.ct = CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes ∧
      inner ≠ [] ∧ inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030))

private theorem transRel_bhWireInnerBytes {l : Nat} {wm : WkgInstMeta}
    {r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes} (h : TransRel wm r₁ r₂) :
    CryptoVerification.E2E.bhWireInnerBytes r₁.ct = CryptoVerification.E2E.bhWireInnerBytes r₂.ct := by
  rcases h.2.2 with ⟨hct, _⟩ | ⟨_, inner, hc₁, hc₂, _⟩
  · rw [hct]
  · unfold CryptoVerification.E2E.bhWireInnerBytes
    rw [hc₁, hc₂, bhDecodePreKeyMsgE_wirePrekey_kg, bhDecodePreKeyMsgE_wirePrekey_kg]
    rfl

private theorem transRel_inner_props {l : Nat} {wm : WkgInstMeta}
    {r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes} (h : TransRel wm r₁ r₂) (hA : r₁.pos.sender = .A)
    {inner : Bytes} (hin : CryptoVerification.E2E.bhWireInnerBytes r₁.ct = some inner) :
    inner ≠ [] ∧ inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030 := by
  rcases h.2.2 with ⟨_, hA_ct⟩ | ⟨_, inner', hc₁, _, hne, hhd, hlen⟩
  · rcases hA_ct hA with hnil | ⟨inner', hw, hne, hhd, hlen⟩
    · rw [hnil] at hin; simp [CryptoVerification.E2E.bhWireInnerBytes, bhDecodePreKeyMsgE,
        CryptoVerification.E2E.bhDecodePreKeyMsgERaw] at hin
    · rw [hw] at hin
      unfold CryptoVerification.E2E.bhWireInnerBytes at hin
      rw [bhDecodePreKeyMsgE_head_ne_kg
        (by simp [CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey])] at hin
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hin
      subst hin
      exact ⟨hne, hhd, hlen⟩
  · rw [hc₁] at hin
    unfold CryptoVerification.E2E.bhWireInnerBytes at hin
    rw [bhDecodePreKeyMsgE_wirePrekey_kg] at hin
    simp only [Option.some.injEq] at hin
    subst hin
    exact ⟨hne, hhd, hlen⟩

private theorem inTransit_A_none_of_malformed_a3 {l : Nat} {wm : WkgInstMeta}
    {t₁ t₂ : List (CryptoGames.SM.Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) t₁ t₂)
    {b : Bool} {hdr : SignalPqxdh.HandshakeHdr} {c : Bytes}
    (hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob b hdr c = true) :
    t₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none ∧
    t₂.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none := by
  have hdec := CryptoVerification.E2E.bhMalformedPreKeyForBob_imp_decode_none hmal
  have hc_pk : ∃ body, c = CryptoVerification.E2E.wirePrekey :: body := by
    unfold CryptoVerification.E2E.bhMalformedPreKeyForBob at hmal
    rw [hdec] at hmal
    rcases c with _ | ⟨t, body⟩
    · cases hmal
    · simp only [Bool.and_eq_true, beq_iff_eq] at hmal
      exact ⟨body, by rw [hmal.1]⟩
  rcases hc_pk with ⟨body, rfl⟩
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hr htail ih =>
      rename_i r₁ r₂ _ _
      have hne : (r₁.pos.sender == .A && decide (r₁.ct = CryptoVerification.E2E.wirePrekey :: body)) = false ∧
          (r₂.pos.sender == .A && decide (r₂.ct = CryptoVerification.E2E.wirePrekey :: body)) = false := by
        cases hs₁ : r₁.pos.sender with
        | B =>
            have hs₂ : r₂.pos.sender = .B := (congrArg CryptoGames.SM.Pos.sender hr.1).symm.trans hs₁
            simp [hs₂]
        | A =>
            have hs₂ : r₂.pos.sender = .A := (congrArg CryptoGames.SM.Pos.sender hr.1).symm.trans hs₁
            rcases hr.2.2 with ⟨hct, hA_ct⟩ | ⟨_, inner, hc₁, hc₂, _⟩
            · rcases hA_ct hs₁ with hnil | ⟨inner, hw, _⟩
              · rw [hnil] at hct
                simp [hs₂, hnil, ← hct]
              · rw [hw] at hct
                have hne_w : CryptoVerification.E2E.wireWhisper :: inner ≠
                    CryptoVerification.E2E.wirePrekey :: body := by
                  intro heq; injection heq with h0; cases h0
                simp [hs₂, hw, ← hct, hne_w]
            · have hne1 : r₁.ct ≠ CryptoVerification.E2E.wirePrekey :: body := by
                intro heq
                rw [hc₁] at heq
                have := congrArg bhDecodePreKeyMsgE heq
                rw [bhDecodePreKeyMsgE_wirePrekey_kg, hdec] at this
                cases this
              have hne2 : r₂.ct ≠ CryptoVerification.E2E.wirePrekey :: body := by
                intro heq
                rw [hc₂] at heq
                have := congrArg bhDecodePreKeyMsgE heq
                rw [bhDecodePreKeyMsgE_wirePrekey_kg, hdec] at this
                cases this
              simp [hs₂, hne1, hne2]
      simp only [List.find?_cons, hne.1, hne.2]
      exact ih

private theorem transRel_preAccept_eq {l : Nat} {wm : WkgInstMeta}
    {r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes} (h : TransRel wm r₁ r₂) (inner : Bytes) :
    let c₁ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes
    let c₀ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes
    (r₁.pos.sender == .A && decide (r₁.ct = c₁)) = (r₂.pos.sender == .A && decide (r₂.ct = c₀)) := by
  intro c₁ c₀
  rw [h.1]
  cases hs : r₂.pos.sender with
  | B => rfl
  | A =>
      simp only [beq_self_eq_true, Bool.true_and]
      have hA : r₁.pos.sender = .A := (congrArg CryptoGames.SM.Pos.sender h.1).trans hs
      rcases h.2.2 with ⟨hct, hA_ct⟩ | ⟨_, inner', hc₁, hc₂, _⟩
      · rcases hA_ct hA with hnil | ⟨inner', hw, _⟩
        · simp [show r₁.ct ≠ c₁ by rw [hnil]; simp [c₁], show r₂.ct ≠ c₀ by rw [← hct, hnil]; simp [c₀]]
        · have hne : ∀ c, c.head? = some CryptoVerification.E2E.wirePrekey →
              CryptoVerification.E2E.wireWhisper :: inner' ≠ c := fun c hc heq => by
            have := congrArg List.head? heq
            rw [hc] at this
            simp [CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey] at this
          simp [show r₁.ct ≠ c₁ by rw [hw]; exact hne c₁ rfl, show r₂.ct ≠ c₀ by rw [← hct, hw]; exact hne c₀ rfl]
      · have hinj : ∀ reg hdr a b, (CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg reg hdr a).bytes =
            CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg reg hdr b).bytes) ↔ a = b := fun reg hdr a b =>
          ⟨fun heq => by
            have h1 := congrArg bhDecodePreKeyMsgE heq
            rw [bhDecodePreKeyMsgE_wirePrekey_kg, bhDecodePreKeyMsgE_wirePrekey_kg] at h1
            exact congrArg CryptoVerification.E2E.PreKeyMessageFields.inner (Option.some.inj h1),
           fun heq => heq ▸ rfl⟩
        dsimp only [c₁, c₀]
        rw [hc₁, hc₂]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, hinj]

private theorem transRel_bob_match {l : Nat} {wm : WkgInstMeta}
    {r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes} (h : TransRel wm r₁ r₂) (c : Bytes) :
    (r₁.pos.sender == .B && decide (r₁.ct = c)) = (r₂.pos.sender == .B && decide (r₂.ct = c)) := by
  rw [h.1]
  cases hs : r₂.pos.sender with
  | A => rfl
  | B => rcases h.2.2 with ⟨hct, _⟩ | ⟨hA, _⟩
         · rw [hct]
         · exact absurd ((congrArg CryptoGames.SM.Pos.sender h.1.symm).trans hA) (by rw [hs]; decide)

private theorem list_forall2_map_pos_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂) :
    ts₁.map (·.pos) = ts₂.map (·.pos) := by
      induction h with | nil => rfl | cons hr _ ih => simp [hr.1, ih]

private theorem list_forall2_filter_pos_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂)
    (p : CryptoGames.SM.Pos → Bool) :
    List.Forall₂ (TransRel wm) (ts₁.filter fun r => p r.pos) (ts₂.filter fun r => p r.pos) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.filter_cons, hr.1]
    split_ifs <;> [exact .cons hr ih; exact ih]

private theorem list_forall2_any_inner_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (inner : Bytes) :
    ts₁.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct == some inner) =
      ts₂.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct == some inner) := by
  induction h with | nil => rfl | cons hr _ ih => simp [hr.1, transRel_bhWireInnerBytes hr, ih]

private theorem list_forall2_find_bob_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (c : Bytes) :
    (ts₁.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = none ∧
     ts₂.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = none) ∨
    (∃ r₁ r₂, ts₁.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = some r₁ ∧
      ts₂.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = some r₂ ∧ r₁.pos = r₂.pos ∧ r₁.msg = r₂.msg) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a₁ a₂ _ _ hr _ ih =>
      simp only [List.find?_cons, transRel_bob_match hr c]
      cases (a₂.pos.sender == Party.B && decide (a₂.ct = c)) <;>
        [exact ih; exact Or.inr ⟨a₁, a₂, rfl, rfl, hr.1, hr.2.1⟩]

private theorem list_forall2_find_preAccept_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (inner : Bytes) :
    let c₁ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes
    let c₀ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes
    (ts₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c₁)) = none ∧
     ts₂.find? (fun r => r.pos.sender == .A && decide (r.ct = c₀)) = none) ∨
    (∃ r₁ r₂, ts₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c₁)) = some r₁ ∧
      ts₂.find? (fun r => r.pos.sender == .A && decide (r.ct = c₀)) = some r₂ ∧
      r₁.pos = r₂.pos ∧ r₁.msg = r₂.msg ∧ inner ≠ [] ∧
      inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030) := by
  intro c₁ c₀
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a₁ a₂ _ _ hr _ ih =>
      have hm : (a₁.pos.sender == Party.A && decide (a₁.ct = c₁)) =
          (a₂.pos.sender == Party.A && decide (a₂.ct = c₀)) := transRel_preAccept_eq hr inner
      simp only [List.find?_cons, hm]
      cases hhit : (a₂.pos.sender == Party.A && decide (a₂.ct = c₀))
      · exact ih
      · have hp := (Bool.and_eq_true _ _).mp (hm.trans hhit)
        have hin : CryptoVerification.E2E.bhWireInnerBytes a₁.ct = some inner := by
          rw [of_decide_eq_true hp.2]
          unfold CryptoVerification.E2E.bhWireInnerBytes
          rw [bhDecodePreKeyMsgE_wirePrekey_kg]
          rfl
        obtain ⟨hne, hhd, hlen⟩ := transRel_inner_props hr (beq_iff_eq.mp hp.1) hin
        exact Or.inr ⟨a₁, a₂, rfl, rfl, hr.1, hr.2.1, hne, hhd, hlen⟩

private theorem find_bhAlignTransList_a3 {l : Nat} (inner c : Bytes)
    (hc_inner : CryptoVerification.E2E.bhWireInnerBytes c = some inner)
    (ts : List (CryptoGames.SM.Record (Plain l) Bytes)) :
    (CryptoVerification.E2E.bhAlignTransList inner c ts).find? (fun r => r.pos.sender == .A && decide (r.ct = c)) =
      (ts.find? (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct == some inner)).map
        (fun r => { r with ct := c }) := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
      unfold CryptoVerification.E2E.bhAlignTransList
      by_cases hmatch : (hd.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes hd.ct == some inner) = true
      · have hA := ((Bool.and_eq_true _ _).mp hmatch).1
        have hB := ((Bool.and_eq_true _ _).mp hmatch).2
        simp [hA, hB]
      · have hmf := Bool.eq_false_iff.mpr hmatch
        have hct_ne : (hd.pos.sender == .A && decide (hd.ct = c)) = false := by
          by_contra hne
          have hp := (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false hne)
          have : (hd.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes hd.ct == some inner) = true := by
            rw [hp.1, of_decide_eq_true hp.2, hc_inner]
            simp
          rw [this] at hmf
          cases hmf
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hct_ne]
        exact ih

private theorem list_forall2_find_aligned_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂)
    (inner c₁ c₂ : Bytes) (hc₁ : CryptoVerification.E2E.bhWireInnerBytes c₁ = some inner)
    (hc₂ : CryptoVerification.E2E.bhWireInnerBytes c₂ = some inner) :
    ((CryptoVerification.E2E.bhAlignTransList inner c₁ ts₁).find? (fun r => r.pos.sender == .A && decide (r.ct =
      c₁)) = none ∧
     (CryptoVerification.E2E.bhAlignTransList inner c₂ ts₂).find? (fun r => r.pos.sender == .A && decide (r.ct = c₂)) =
       none) ∨
    (∃ r₁ r₂, (CryptoVerification.E2E.bhAlignTransList inner c₁ ts₁).find? (fun r => r.pos.sender ==
      .A && decide (r.ct = c₁)) = some r₁ ∧
      (CryptoVerification.E2E.bhAlignTransList inner c₂ ts₂).find? (fun r => r.pos.sender == .A && decide (r.ct = c₂)) =
        some r₂ ∧
      r₁.pos = r₂.pos ∧ r₁.msg = r₂.msg ∧ inner ≠ [] ∧
      inner.head? ≠ some CryptoVerification.E2E.wirePrekey ∧ inner.length ≤ 1_002_030) := by
  rw [find_bhAlignTransList_a3 inner c₁ hc₁ ts₁, find_bhAlignTransList_a3 inner c₂ hc₂ ts₂]
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a₁ a₂ _ _ hr _ ih =>
      simp only [List.find?_cons, hr.1, transRel_bhWireInnerBytes hr]
      cases hhit : (a₂.pos.sender == Party.A && CryptoVerification.E2E.bhWireInnerBytes a₂.ct == some inner)
      · exact ih
      · have hp := (Bool.and_eq_true _ _).mp hhit
        obtain ⟨hne, hhd, hlen⟩ := transRel_inner_props hr
          ((congrArg CryptoGames.SM.Pos.sender hr.1).trans (beq_iff_eq.mp hp.1))
          ((transRel_bhWireInnerBytes hr).trans (beq_iff_eq.mp hp.2))
        exact Or.inr ⟨{ a₁ with ct := c₁ }, { a₂ with ct := c₂ }, rfl, rfl, hr.1, hr.2.1, hne, hhd, hlen⟩

private theorem list_forall2_find_invalid_inner_none_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂)
    (inner c : Bytes) (hc : CryptoVerification.E2E.bhWireInnerBytes c = some inner)
    (hbad : inner = [] ∨ inner.head? = some CryptoVerification.E2E.wirePrekey) :
    ts₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none ∧
    (CryptoVerification.E2E.bhAlignTransList inner c ts₁).find? (fun r => r.pos.sender == .A && decide (r.ct = c)) =
      none := by
  have hall : ∀ r₁ ∈ ts₁, ¬(r₁.pos.sender = .A ∧ CryptoVerification.E2E.bhWireInnerBytes r₁.ct = some inner) := by
    induction h with
    | nil =>
      intro _ hm
      cases hm
    | cons hr _ ih =>
        intro r₁ hm
        rcases List.mem_cons.mp hm with rfl | htl
        · rintro ⟨hA, hin⟩
          obtain ⟨hne, hhd, _⟩ := transRel_inner_props hr hA hin
          rcases hbad with h1 | h2 <;> [exact hne h1; exact hhd h2]
        · exact ih r₁ htl
  have h1 : ts₁.find? (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct == some inner) =
    none :=
    List.find?_eq_none.mpr fun r hr hp => hall r hr ⟨beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).1,
      beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).2⟩
  exact ⟨List.find?_eq_none.mpr fun r hr hp => hall r hr ⟨beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).1,
      by rw [of_decide_eq_true ((Bool.and_eq_true _ _).mp hp).2, hc]⟩,
    by rw [find_bhAlignTransList_a3 inner c hc ts₁, h1]; rfl⟩

private structure InstGsRel {S : Setup} {l : Nat} (bi₂ : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (wm : WkgInstMeta) (bobAcc : Bool)
    (gs₁ : GameState KgModPartyState (Plain l) Bytes) (gs₂ : GameState BinState (Plain l) Bytes) : Prop where
  hepoch : gs₁.epoch = gs₂.epoch
  hidx : gs₁.idx = gs₂.idx
  htL : gs₁.tL = gs₂.tL
  htrans : List.Forall₂ (TransRel wm) gs₁.trans gs₂.trans
  hchall : gs₁.chall = gs₂.chall
  hcomp : gs₁.comp = gs₂.comp
  hmaxAcc : gs₁.maxAcc = gs₂.maxAcc
  hb : gs₁.b = gs₂.b
  hwin : gs₁.win = gs₂.win
  hleaks : gs₁.leaks = gs₂.leaks
  hcorrs : gs₁.corrs = gs₂.corrs
  hA : PartyInvA bi₂ wm (gs₁.st .A) (gs₂.st .A)
  hB : PartyInvB bi₂ sigs wm bobAcc (gs₁.st .B) (gs₂.st .B)
  hepochB0 : bobAcc = false → gs₁.epoch .B = 0

section InstGsRelLemmas
variable {S : Setup} {l : Nat} {bi₂ : ModelDriverInstance S l}
  {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {wm : WkgInstMeta} {bobAcc : Bool}
  {gs₁ : GameState KgModPartyState (Plain l) Bytes} {gs₂ : GameState BinState (Plain l) Bytes}

private theorem instGsRel_sendOK {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (P : Party) :
    (kgModConfigSpkS (Msg := Plain l) decT encT).sendOK gs₁ P =
      (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain l) decT encT).sendOK gs₂ P := by
  unfold kgModConfigSpkS CryptoVerification.E2E.bhConfigSpkS CryptoVerification.E2E.configRefuseEarlyBobCorr
    CryptoGames.Ratchet.LibsignalInst.configR1OnCurve CryptoGames.SM.configR1
    CryptoGames.SM.noBobSendInEpoch0 CryptoVerification.E2E.cliKeygenMapGameState
  simp [h.hepoch]

private theorem instGsRel_corrOK {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (P : Party) :
    (kgModConfigSpkS (Msg := Plain l) decT encT).corrOK gs₁ P =
      (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain l) decT encT).corrOK gs₂ P := by
  unfold kgModConfigSpkS CryptoVerification.E2E.bhConfigSpkS CryptoVerification.E2E.configRefuseEarlyBobCorr
    CryptoGames.Ratchet.LibsignalInst.configR1OnCurve CryptoGames.SM.configR1
    CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 CryptoVerification.E2E.noBobCorrInEpoch0
    CryptoVerification.E2E.noBobCorrWhileAliceBelowEpoch10 CryptoVerification.E2E.cliKeygenMapGameState
  simp [h.hepoch]

private theorem instGsRel_safeCh {Δ : Nat} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (P : Party) :
    gs₁.safeCh Δ P = gs₂.safeCh Δ P := by
      unfold CryptoGames.SM.GameState.safeCh
      rw [h.htL, h.hepoch]

private theorem list_forall2_any_pos_a3 {l : Nat} {wm : WkgInstMeta}
    {ts₁ ts₂ : List (CryptoGames.SM.Record (Plain l) Bytes)} (h : List.Forall₂ (TransRel wm) ts₁ ts₂)
    (p : CryptoGames.SM.Pos → Bool) : ts₁.any (fun r => p r.pos) = ts₂.any (fun r => p r.pos) := by
  induction h with | nil => rfl | cons hr _ ih => simp [hr.1, ih]

private theorem instGsRel_corrAllowed (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (P : Party) :
    gs₁.corrAllowed P = gs₂.corrAllowed P := by
  unfold CryptoGames.SM.GameState.corrAllowed
  rw [h.hchall, h.hcomp]
  exact congrArg (fun x => (!gs₂.chall.any fun pos => pos.sender == P.other) && !x)
    (list_forall2_any_pos_a3 h.htrans fun pos => pos.sender == P.other && !gs₂.comp.contains pos)

private theorem instGsRel_trivial {Δ : Nat} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (pos : CryptoGames.SM.Pos) :
    gs₁.trivial Δ pos = gs₂.trivial Δ pos := by
  unfold CryptoGames.SM.GameState.trivial
  rw [h.hcomp, h.htL, list_forall2_any_pos_a3 h.htrans fun p => p == pos]

private theorem instGsRel_safeInj {Δ : Nat} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) :
    gs₁.safeInj Δ = gs₂.safeInj Δ := by
      unfold CryptoGames.SM.GameState.safeInj
      rw [h.htL, h.hepoch]

private theorem instGsRel_inWindow (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (P : Party) :
    CryptoGames.SM.inWindow gs₁ P = CryptoGames.SM.inWindow gs₂ P := by
      unfold CryptoGames.SM.inWindow
      rw [h.hepoch]

private theorem instGsRel_epMgmt {Δ qep : Nat} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂)
    (P : Party) (bad : Bool) (hB_ok : bobAcc = false → P ≠ .B) :
    (gs₁.epMgmt Δ qep P bad = none ∧ gs₂.epMgmt Δ qep P bad = none) ∨
    (∃ gs₁' gs₂', gs₁.epMgmt Δ qep P bad = some gs₁' ∧ gs₂.epMgmt Δ qep P bad = some gs₂' ∧
      InstGsRel bi₂ sigs wm bobAcc gs₁' gs₂') := by
  unfold CryptoGames.SM.GameState.epMgmt
  rw [h.hepoch, instGsRel_safeCh h P]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨_, _, rfl, rfl,
      { hepoch := by simp [CryptoGames.SM.GameState.leak, h.hepoch], hidx := by simp [CryptoGames.SM.GameState.leak, h.hidx],
        htL := by
          simp [CryptoGames.SM.GameState.leak, h.htL, h.hepoch], htrans := h.htrans, hchall := h.hchall,
        hcomp := h.hcomp, hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := h.hwin,
        hleaks := by simp [CryptoGames.SM.GameState.leak, h.htL, h.hepoch, h.hleaks],
        hcorrs := h.hcorrs, hA := h.hA, hB := h.hB,
        hepochB0 := fun hf => by simp [CryptoGames.SM.GameState.leak, Function.update, (hB_ok hf).symm, h.hepochB0 hf] }⟩
  · exact Or.inr ⟨_, _, rfl, rfl,
      { hepoch := by simp [h.hepoch], hidx := by simp [h.hidx], htL := h.htL, htrans := h.htrans,
        hchall := h.hchall, hcomp := h.hcomp, hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := h.hwin,
        hleaks := h.hleaks, hcorrs := h.hcorrs, hA := h.hA, hB := h.hB,
        hepochB0 := fun hf => by simp [Function.update, (hB_ok hf).symm, h.hepochB0 hf] }⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨gs₁, gs₂, rfl, rfl, h⟩

private theorem instGsRel_afterCorr (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) (P : Party) :
    InstGsRel bi₂ sigs wm bobAcc (gs₁.afterCorr P) (gs₂.afterCorr P) :=
  have hcomp_eq := list_forall2_map_pos_a3 (list_forall2_filter_pos_a3 h.htrans (fun pos => pos.sender == P.other))
  { hepoch := h.hepoch, hidx := h.hidx,
    htL := by simp [CryptoGames.SM.GameState.afterCorr, CryptoGames.SM.GameState.leak, h.htL, h.hepoch],
    htrans := h.htrans, hchall := h.hchall,
    hcomp := by
      simp [CryptoGames.SM.GameState.afterCorr, CryptoGames.SM.GameState.leak, hcomp_eq, h.hcomp],
    hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := h.hwin,
    hleaks := by
      simp [CryptoGames.SM.GameState.afterCorr, CryptoGames.SM.GameState.leak, h.htL, h.hepoch, h.hleaks],
    hcorrs := by simp [CryptoGames.SM.GameState.afterCorr, h.hepoch, h.hcorrs],
    hA := h.hA, hB := h.hB, hepochB0 := h.hepochB0 }

private theorem instGsRel_win (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) :
    InstGsRel bi₂ sigs wm bobAcc { gs₁ with win := true } { gs₂ with win := true } :=
  { hepoch := h.hepoch, hidx := h.hidx, htL := h.htL, htrans := h.htrans, hchall := h.hchall,
    hcomp := h.hcomp, hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := rfl, hleaks := h.hleaks,
    hcorrs := h.hcorrs, hA := h.hA, hB := h.hB, hepochB0 := h.hepochB0 }

private theorem instGsRel_accept_A (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂)
    {s₁' : KgModPartyState} {s₂' : BinState}
    (hsA : PartyInvA bi₂ { wm with aliceAcked := true } s₁' s₂') (pos : CryptoGames.SM.Pos) :
    InstGsRel bi₂ sigs { wm with aliceAcked := true } bobAcc (gs₁.accept .A s₁' pos) (gs₂.accept .A s₂' pos) :=
  { hepoch := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hepoch],
    hidx := h.hidx, htL := h.htL, htrans := list_forall2_filter_pos_a3 h.htrans (fun p => p != pos),
    hchall := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hchall],
    hcomp := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hcomp],
    hmaxAcc := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hmaxAcc],
    hb := h.hb, hwin := h.hwin, hleaks := h.hleaks, hcorrs := h.hcorrs,
    hA := by simpa [CryptoGames.SM.GameState.accept] using hsA,
    hB := by dsimp only [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, Function.update]
             exact ⟨h.hB.hp₁, h.hB.hp₂, h.hB.hep, h.hB.hbody⟩,
    hepochB0 := fun hf => by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hepochB0 hf] }

private theorem instGsRel_accept_B_withTrans {regB : BitVec 32} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂)
    {s₁' : KgModPartyState} {s₂' : BinState}
    (hsB : PartyInvB bi₂ sigs { wm with bobRemoteRegId := regB, bobAcc := true } true s₁' s₂')
    (pos : CryptoGames.SM.Pos) {tr₁ tr₂ : List (CryptoGames.SM.Record (Plain l) Bytes)}
    (htr : List.Forall₂ (TransRel { wm with bobRemoteRegId := regB, bobAcc := true }) tr₁ tr₂) :
    InstGsRel bi₂ sigs { wm with bobRemoteRegId := regB, bobAcc := true } true
      { gs₁.accept .B s₁' pos with trans := tr₁ } { gs₂.accept .B s₂' pos with trans := tr₂ } :=
  { hepoch := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hepoch],
    hidx := h.hidx, htL := h.htL, htrans := htr,
    hchall := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hchall],
    hcomp := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hcomp],
    hmaxAcc := by simp [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, h.hmaxAcc],
    hb := h.hb, hwin := h.hwin, hleaks := h.hleaks, hcorrs := h.hcorrs,
    hA := by dsimp only [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, Function.update]
             exact ⟨h.hA.hp₁, h.hA.hp₂, h.hA.hep, h.hA.hbody⟩,
    hB := by simpa [CryptoGames.SM.GameState.accept] using hsB,
    hepochB0 := fun hf => by cases hf }

private theorem instGsRel_record_A {Δ : Nat} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂)
    {s₁' : KgModPartyState} {s₂' : BinState} (hsA : PartyInvA bi₂ wm s₁' s₂')
    {r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes} (hr : TransRel wm r₁ r₂) (isChall : Bool) :
    InstGsRel bi₂ sigs wm bobAcc (gs₁.record Δ .A s₁' r₁ isChall) (gs₂.record Δ .A s₂' r₂ isChall) :=
  { hepoch := h.hepoch, hidx := by simp [CryptoGames.SM.GameState.record, h.hidx, hr.1],
    htL := h.htL, htrans := List.Forall₂.cons hr h.htrans,
    hchall := by simp [CryptoGames.SM.GameState.record, h.hchall, hr.1],
    hcomp := by simp [CryptoGames.SM.GameState.record, instGsRel_safeCh h .A, h.hcomp, hr.1],
    hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := h.hwin, hleaks := h.hleaks, hcorrs := h.hcorrs,
    hA := by simpa [CryptoGames.SM.GameState.record] using hsA,
    hB := by simpa [CryptoGames.SM.GameState.record, Function.update] using h.hB, hepochB0 := h.hepochB0 }

private theorem instGsRel_record_B {Δ : Nat} (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂)
    {s₁' : KgModPartyState} {s₂' : BinState} (hsB : PartyInvB bi₂ sigs wm bobAcc s₁' s₂')
    {r₁ r₂ : CryptoGames.SM.Record (Plain l) Bytes} (hr : TransRel wm r₁ r₂) (isChall : Bool) :
    InstGsRel bi₂ sigs wm bobAcc (gs₁.record Δ .B s₁' r₁ isChall) (gs₂.record Δ .B s₂' r₂ isChall) :=
  { hepoch := h.hepoch, hidx := by simp [CryptoGames.SM.GameState.record, h.hidx, hr.1],
    htL := h.htL, htrans := List.Forall₂.cons hr h.htrans,
    hchall := by simp [CryptoGames.SM.GameState.record, h.hchall, hr.1],
    hcomp := by simp [CryptoGames.SM.GameState.record, instGsRel_safeCh h .B, h.hcomp, hr.1],
    hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := h.hwin, hleaks := h.hleaks, hcorrs := h.hcorrs,
    hA := by simpa [CryptoGames.SM.GameState.record, Function.update] using h.hA,
    hB := by simpa [CryptoGames.SM.GameState.record] using hsB, hepochB0 := h.hepochB0 }

private theorem instGsRel_with_gs {gs_opt : Option (GameState BinState (Plain l) Bytes)}
    (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) : InstGsRel { bi₂ with gs := gs_opt } sigs wm bobAcc gs₁ gs₂ :=
  { hepoch := h.hepoch, hidx := h.hidx, htL := h.htL, htrans := h.htrans, hchall := h.hchall,
    hcomp := h.hcomp, hmaxAcc := h.hmaxAcc, hb := h.hb, hwin := h.hwin, hleaks := h.hleaks, hcorrs := h.hcorrs,
    hA := ⟨h.hA.hp₁, h.hA.hp₂, h.hA.hep, h.hA.hbody⟩,
    hB := ⟨h.hB.hp₁, h.hB.hp₂, h.hB.hep, h.hB.hbody⟩, hepochB0 := h.hepochB0 }

end InstGsRelLemmas

private theorem bhInjOK_wireWhisper_eq_prekey_a3 {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (c : Bytes) (m : CryptoVerification.E2E.PreKeyMessageFields) (hdec : bhDecodePreKeyMsgE c = some m)
    (hcap : c.length ≤ CryptoVerification.SignalSession.stdinCapBytes)
    (hshort : CryptoVerification.E2E.shortCiphertext c = true) (hinner : m.inner.length + 2048 < 2 ^ 32) :
    CryptoVerification.E2E.bhInjOK decT encT c =
      CryptoVerification.E2E.bhInjOK decT encT (CryptoVerification.E2E.wireWhisper :: m.inner) := by
  have hc₂_cap : (CryptoVerification.E2E.wireWhisper :: m.inner).length ≤
    CryptoVerification.SignalSession.stdinCapBytes :=
    le_trans (by rw [(bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1]; exact whisper_inner_len_le_preKey_wire_a3 m) hcap
  have hcap_val : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
  have hm_lt : m.inner.length < CryptoVerification.SignalSession.stdinCapBytes := by
    simp only [List.length_cons] at hc₂_cap
    omega
  have hc₂_short : CryptoVerification.E2E.shortCiphertext (CryptoVerification.E2E.wireWhisper :: m.inner) = true := by
    unfold CryptoVerification.E2E.shortCiphertext
    simp only [List.length_cons, decide_eq_true_eq]
    omega
  unfold CryptoVerification.E2E.bhInjOK
  rw [hdec, bhDecodePreKeyMsgE_head_ne_kg
    (by simp [CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey]),
    hshort, hc₂_short]
  simp [hcap, show m.inner.length + 2048 < 4294967296 from hinner, hm_lt]

private theorem bhPartneredInnerBytes_wireWhisper_a3 (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (inner : Bytes) :
    bhPartneredInnerBytes true regIdA hdr (CryptoVerification.E2E.wireWhisper :: inner) = some inner := by
  unfold bhPartneredInnerBytes
  rw [bhDecodePreKeyMsgE_head_ne_kg (c := CryptoVerification.E2E.wireWhisper :: inner)
    (by simp [CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey])]
  rfl

private theorem transmitRM_run_a3 {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sch : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : Nat) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (m : Msg) (r : Option (BitVec 512)) :
    ((CryptoVerification.E2E.transmitRM (smSchemeCoinLogged sch) Δ qep cfg (P, m, r)).run gs).run =
      if !(cfg.sendOK gs P) || gs.win then pure ((none, gs), [])
      else (CryptoGames.SM.samIfNec r : ProbComp (BitVec 512 × Bool)) >>= fun (coins, bad) =>
        match gs.epMgmt Δ qep P bad with
        | none => pure ((none, gs), [])
        | some s₁ =>
            let out := sch.send (s₁.st P) m coins
            pure ((some out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false), [coins]) := by
  unfold CryptoVerification.E2E.transmitRM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hok : (!cfg.sendOK gs P) = true
  · simp [hok, StateT.run_pure]
  simp only [hok, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  by_cases hwin : gs.win = true
  · simp [hwin, StateT.run_pure]
  simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, kgWriterT_run_bind,
    kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, List.nil_append]
  congr 1
  funext ⟨coins, bad⟩
  cases gs.epMgmt Δ qep P bad with
  | none => simp [StateT.run_pure]
  | some s₁ =>
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, smSchemeCoinLogged,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, kgWriterT_run_tell_bind,
        kgWriterT_run_pure, List.append_nil]

private theorem challRM_run_a3 {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sch : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : Nat) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (m₀ m₁ : Msg) (r : Option (BitVec 512)) :
    ((CryptoVerification.E2E.challRM (smSchemeCoinLogged sch) Δ qep cfg (P, m₀, m₁, r)).run gs).run =
      if !(cfg.sendOK gs P) || gs.win then pure ((none, gs), [])
      else (CryptoGames.SM.samIfNec r : ProbComp (BitVec 512 × Bool)) >>= fun (coins, bad) =>
        match gs.epMgmt Δ qep P bad with
        | none => pure ((none, gs), [])
        | some s₁ =>
            if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then pure ((none, gs), [])
            else
              let m := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
              let out := sch.send (s₁.st P) m coins
              pure ((some out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true), [coins]) := by
  unfold CryptoVerification.E2E.challRM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hok : (!cfg.sendOK gs P) = true
  · simp [hok, StateT.run_pure]
  simp only [hok, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  by_cases hwin : gs.win = true
  · simp [hwin, StateT.run_pure]
  simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, kgWriterT_run_bind,
    kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, List.nil_append]
  congr 1
  funext ⟨coins, bad⟩
  cases gs.epMgmt Δ qep P bad with
  | none => simp [StateT.run_pure]
  | some s₁ =>
      dsimp only
      by_cases hch : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
      · simp [hch, StateT.run_pure]
      · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
          StateT.run_pure, smSchemeCoinLogged, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply, kgWriterT_run_tell_bind, kgWriterT_run_pure, List.append_nil]

private theorem deliverRM_run_a3 {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (cfg : ConfigR St Msg C)
    (hmust : ∀ s P r, cfg.must s P r = false) (gs : GameState St Msg C) (P : Party) (c : C) :
    ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged sch) cfg (P, c)).run gs).run =
      if gs.win then pure ((none, gs), [])
      else match gs.inTransit P.other c with
        | none => pure ((none, gs), [])
        | some r => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
            match sch.receive (gs.st P) c rc with
            | none => pure ((some .rejected, gs), [])
            | some (st', t', i', m') =>
                pure ((some (.accepted t' i' (if gs.chall.contains r.pos then none else some m')),
                  gs.accept P st' r.pos), []) := by
  unfold CryptoVerification.E2E.deliverRM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hwin : gs.win = true
  · simp [hwin, StateT.run_pure]
  simp only [hwin, Bool.false_eq_true, ↓reduceIte]
  cases gs.inTransit P.other c with
  | none => simp [StateT.run_pure]
  | some _ =>
      simp only [hmust, Bool.and_false, StateT.run_bind, StateT.run_lift, kgWriterT_run_bind,
        kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, List.nil_append]
      congr 1
      funext rc
      rw [show ((smSchemeCoinLogged sch).receive (gs.st P) c rc).run = pure (sch.receive (gs.st P) c rc,
        []) from kgWriterT_run_pure _]
      simp only [pure_bind, List.nil_append]
      cases sch.receive (gs.st P) c rc with | none => simp [StateT.run_pure] | some _ => simp [StateT.run_set]

private theorem injectRM_run_a3 {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (Δ qep : Nat) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (c : C) :
    ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged sch) Δ qep cfg (P, c)).run gs).run =
      if gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c) then pure ((none, gs), [])
      else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        match sch.receive (gs.st P) c rc with
        | none => pure ((some .rejected, gs), [])
        | some (st', t', i', m') =>
            if qep + 1 < t' then pure ((some .rejected, gs), [])
            else if gs.trivial Δ ⟨P.other, t', i'⟩ then
              pure ((some (.accepted t' i' (some m')), gs.accept P st' ⟨P.other, t', i'⟩), [])
            else if cfg.base.injectFull t' then pure ((some .rejected, { gs with win := true }), [])
            else pure ((some .rejected, gs), []) := by
  unfold CryptoVerification.E2E.injectRM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hskip : (gs.win || (gs.inTransit P.other c).isSome || !gs.safeInj Δ || !cfg.injOK c) = true
  · simp [hskip, StateT.run_pure]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, kgWriterT_run_bind,
      kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, List.nil_append]
    congr 1
    funext rc
    rw [show ((smSchemeCoinLogged sch).receive (gs.st P) c rc).run = pure (sch.receive (gs.st P) c rc,
      []) from kgWriterT_run_pure _]
    simp only [pure_bind, List.nil_append]
    cases sch.receive (gs.st P) c rc with
    | none => simp [StateT.run_pure] | some _ => dsimp only; split_ifs <;> simp [StateT.run_set, StateT.run_pure]

private theorem corrRM_run_a3 {St St' Msg C : Type} (proj : St' → St) (cfg : ConfigR St' Msg C)
    (gs : GameState St' Msg C) (P : Party) :
    ((liftStateT (n := CoinLogM) (Option.map proj <$> CryptoGames.SM.corrR cfg P)).run gs).run =
      if gs.win || !(gs.corrAllowed P) || (cfg.r1 && CryptoGames.SM.inWindow gs P) || !(cfg.corrOK gs P) then
        pure ((none, gs), [])
      else pure ((some (proj (gs.st P)), gs.afterCorr P), []) := by
  unfold liftStateT
  change (liftM ((Option.map proj <$> CryptoGames.SM.corrR cfg P).run gs) : CoinLogM _).run = _
  rw [kgWriterT_run_liftM]
  unfold CryptoGames.SM.corrR
  simp only [StateT.run_map, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp [StateT.run_pure, StateT.run_set]

private theorem corrRM_id_run_a3 {St Msg C : Type} (cfg : ConfigR St Msg C) (gs : GameState St Msg C) (P : Party) :
    ((liftStateT (n := CoinLogM) (CryptoGames.SM.corrR cfg P)).run gs).run =
      if gs.win || !(gs.corrAllowed P) || (cfg.r1 && CryptoGames.SM.inWindow gs P) || !(cfg.corrOK gs P) then
        pure ((none, gs), [])
      else pure ((some (gs.st P), gs.afterCorr P), []) := by
  simpa using corrRM_run_a3 id cfg gs P

private theorem inTransit_A_none_of_not_any_inner_a3 {St Msg : Type} (gs : GameState St Msg Bytes)
    (c inner : Bytes) (hc : CryptoVerification.E2E.bhWireInnerBytes c = some inner)
    (hnot : gs.trans.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct ==
      some inner) = false) :
    gs.inTransit .A c = none := by
  unfold CryptoGames.SM.GameState.inTransit
  refine List.find?_eq_none.mpr fun r hr hpred => ?_
  have hp := (Bool.and_eq_true _ _).mp hpred
  have hany : gs.trans.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct == some inner) =
    true :=
    List.any_eq_true.mpr ⟨r, hr, by rw [hp.1, of_decide_eq_true hp.2, hc]; simp⟩
  rw [hany] at hnot
  cases hnot

private theorem sendOK_bob_ne_of_epochB0_a3 {l : Nat} {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (gs : GameState BinState (Plain l) Bytes) (P : Party)
    (hok : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain l) decT encT).sendOK gs P = true)
    (hep0 : gs.epoch .B = 0) : P ≠ .B := by
  rintro rfl
  unfold CryptoVerification.E2E.bhConfigSpkS CryptoVerification.E2E.configRefuseEarlyBobCorr
    CryptoGames.Ratchet.LibsignalInst.configR1OnCurve CryptoGames.SM.configR1 CryptoGames.SM.noBobSendInEpoch0 at hok
  simp [hep0] at hok

private theorem corrOK_bob_epoch_ne0_a3 {l : Nat} {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (gs : GameState BinState (Plain l) Bytes)
    (hok : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain l) decT encT).corrOK gs .B = true) :
    gs.epoch .B ≠ 0 := by
  unfold CryptoVerification.E2E.bhConfigSpkS CryptoVerification.E2E.configRefuseEarlyBobCorr
    CryptoVerification.E2E.noBobCorrInEpoch0 at hok
  simp only [Bool.and_eq_true] at hok
  simpa using hok.1.2

private theorem bhWireInnerBytes_of_partnered_a3 (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c inner : Bytes)
    (hp : bhPartneredInnerBytes bobAcc regIdA hdr c = some inner) :
    CryptoVerification.E2E.bhWireInnerBytes c = some inner := by
  unfold bhPartneredInnerBytes at hp
  unfold CryptoVerification.E2E.bhWireInnerBytes
  cases hdec : bhDecodePreKeyMsgE c with
  | some m =>
      rw [hdec] at hp
      cases bobAcc <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      · split_ifs at hp
        simp [Option.some.inj hp]
      · split_ifs at hp
        simp [Option.some.inj hp]
  | none =>
    rw [hdec] at hp
    cases bobAcc <;> [simp at hp; exact hp]

private theorem bhAlignTransForBob_props_a3 {St Msg : Type} (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) (gs : GameState St Msg Bytes) :
    (bhAlignTransForBob bobAcc regIdA hdr c gs).win = gs.win ∧
    (∀ p, (bhAlignTransForBob bobAcc regIdA hdr c gs).st p = gs.st p) ∧
    (bhAlignTransForBob bobAcc regIdA hdr c gs).chall = gs.chall ∧
    { bhAlignTransForBob bobAcc regIdA hdr c gs with trans := gs.trans } = gs ∧
    (∀ (p : Party) (s' : St) (pos : CryptoGames.SM.Pos) (t : List (CryptoGames.SM.Record Msg Bytes)),
      { (bhAlignTransForBob bobAcc regIdA hdr c gs).accept p s' pos with trans := t } =
      { gs.accept p s' pos with trans := t }) := by
  unfold bhAlignTransForBob
  cases bobAcc
  · exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases bhPartneredInnerBytes true regIdA hdr c <;> exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩


/-! ### 4.5 Coupling relations (`InstRel`, `KeyIndDataInv`, `HopA3Rel`), fused RHS, and SM step -/

private structure InstRel {S : Setup} {l : Nat} (kst₂ : SignalPqxdh.KeyIndState S)
    (bi₁ : KgModInst S l) (im₁ : ModelDriverInstanceMeta S)
    (bi₂ : ModelDriverInstance S l) (im₂ : ModelDriverInstanceMeta S) (wm : WkgInstMeta) : Prop where
  hsid : bi₁.sid = bi₂.sid
  hhdr : bi₁.hdr = shiftHdrUp bi₂.hdr
  hidB : bi₁.idBBytes = bi₂.idBBytes
  hrespSlot : bi₁.respSlot = bi₂.respSlot
  hregA : bi₁.regIdA = wm.randRegIdA
  hregB : bi₁.regIdB = wm.randRegIdB
  horigRegA : wm.origRegIdA = bi₂.meA.regId
  hhdr0 : wm.hdr0 = bi₂.hdr
  hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr
  hrespPrin : im₁.respPrin = im₂.respPrin
  hrespSpkIdx : im₁.respSpkIdx = im₂.respSpkIdx
  hbobAcc_im : im₁.bobAccepted = im₂.bobAccepted
  hikACorr : im₁.ikACorrAtAccept = im₂.ikACorrAtAccept
  hopkId_im : im₁.instOpkId? = im₂.instOpkId?.map (· + 1)
  hopkId_lt : ∀ id, im₂.instOpkId? = some id → id.toNat < 100
  hspk0 : bi₂.hdr.spkId = 0
  hpq0 : bi₂.hdr.pqspkId = 0
  hkeysSpk0 : bi₂.keysB.spkId = 0#32
  hkeysKpk0 : bi₂.keysB.kpkId = 0#32
  hopkMatch : bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = bi₂.keysB.opk.map Prod.fst
  hopkLt : ∀ i sk, bi₂.keysB.opk = some (i, sk) → i.toNat < 100
  hrespSpkSome : (kst₂.spkBundles.find? (fun (idx, _) =>
    idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))).isSome = true
  hgs : ∃ gs₁ gs₂, bi₁.gs = some gs₁ ∧ bi₂.gs = some gs₂ ∧ gs₁.b = gs₂.b ∧ gs₁.win = gs₂.win ∧
    (im₂.ikACorrAtAccept = false → wm.bobAcc = im₂.bobAccepted ∧
      InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted gs₁ gs₂)

private structure KeyIndDataInv (S : Setup) (l : Nat)
    (ds₂ : ModelDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop where
  hprin_wf : ∀ p ∈ kst₂.principals, p.2.secIKA0.length = 32 ∧
    p.2.ikAPk = P_a3.x25519Base p.2.secIKA0 ∧ p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk
  hprins_any : ∀ u : Fin S.N_id,
    ds₂.prins.any (fun (u', _) => u' == u) = kst₂.principals.any (fun (idx, _) => idx == u.val)
  hprins_nodup : (ds₂.prins.map Prod.fst).Nodup
  hprins_mem : ∀ u pk, (u, pk) ∈ ds₂.prins →
    ∃ e, kst₂.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) ∧ e.ikAPk = pk
  hspk_wf : ∀ b ∈ kst₂.spkBundles, b.2.spkSk.length = 32 ∧ b.2.spkPk = P_a3.x25519Base b.2.spkSk ∧
    b.2.pqspkPk.length = 1568 ∧ b.2.pqspkSk.length = 3168 ∧ b.2.spkSig.length = 64 ∧ b.2.pqspkSig.length = 64 ∧
    ∃ pe, kst₂.principals.find? (fun (idx, _) => idx == b.1.1) = some (b.1.1, pe) ∧
      P_a3.sigVerify pe.ikAPk (SignalPqxdh.encodeEC b.2.spkPk) b.2.spkSig = true ∧
      P_a3.sigVerify pe.ikAPk (SignalPqxdh.encodeKEM b.2.pqspkPk) b.2.pqspkSig = true
  hbundles_mem : ∀ u j spkB pqspkB, ((u, j), (spkB, pqspkB)) ∈ ds₂.bundles →
    ∃ e, kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) =
      some ((u.val, j.val), e) ∧ e.spkPk = spkB ∧ e.pqspkPk = pqspkB
  hopk_wf : ∀ o ∈ kst₂.opkEntries, o.2.opkSk.length = 32 ∧ o.2.opkPk = P_a3.x25519Base o.2.opkSk
  hopks_mem : ∀ u j o pk, ((u, j, o), pk) ∈ ds₂.opks →
    ∃ e, kst₂.opkEntries.find? (fun (idx, _) => idx == (u.val, j.val, o.val)) =
      some ((u.val, j.val, o.val), e) ∧ e.opkPk = pk
  htapes_sess : ∀ x ∈ ds₂.initTapes, kst₂.sessions.any (fun e => e.sid == x.1) = true
  hsends_wf : ∀ x ∈ ds₂.sends, ∃ u_init t_init,
    ds₂.initTapes.find? (fun (s, _, _, _) => s == x.1) = some (x.1, u_init, x.2.1, t_init) ∧
    CryptoVerification.E2E.bhDrvSessionInitPrin? x.1 = some u_init ∧
    (∃ pe, kst₂.principals.find? (fun (idx, _) => idx == u_init.val) = some (u_init.val, pe) ∧
      x.2.2.ikAPk = pe.ikAPk) ∧
    x.2.2.ekAPk = P_a3.x25519Base (CryptoVerification.E2E.tapeEkASk t_init) ∧
    x.2.2.spkId = x.2.1.spkId ∧ x.2.2.pqspkId = x.2.1.pqspkId ∧
    x.2.2.opkId? = x.2.1.opkB?.map Prod.fst ∧
    (∃ ss, P_a3.kemEncaps x.2.1.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) = some (ss, x.2.2.kemCt)) ∧
    P_a3.sigVerify x.2.1.ikB (SignalPqxdh.encodeEC x.2.1.spkB) x.2.1.spkSig = true ∧
    P_a3.sigVerify x.2.1.ikB (SignalPqxdh.encodeKEM x.2.1.pqspkB) x.2.1.pqspkSig = true

private structure HopA3Rel (S : Setup) (l qStart qRem : Nat)
    (ds₁ : KgModDriverState S l) (kst₁ : SignalPqxdh.KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop where
  hkst : kst₁ = liftKst kst₂
  hprins : ds₁.prins = ds₂.prins
  hprins_σ : σ.prins.map (fun (u, pk, _) => (u, pk)) = ds₂.prins
  hregIds : ds₁.prinRegIds = σ.prins.map (fun (u, _, r) => (u, r))
  hbundles : ds₁.bundles = ds₂.bundles
  hbundles_σ : σ.bundles = ds₂.bundles
  hopks : ds₁.opks = ds₂.opks
  hopks_σ : σ.opks = ds₂.opks
  hsends : ds₁.sends = ds₂.sends.map (fun (s, b, h) => (s, shiftBundleUp b, shiftHdrUp h))
  hsends_σ : σ.sends = ds₂.sends
  hinitTapes : ds₁.initTapes = ds₂.initTapes.map (fun (s, u, b, t) => (s, u, shiftBundleUp b, t))
  hcorrPrins : ds₁.corrPrins = ds₂.corrPrins
  hrevSpks : ds₁.revealedSpks = ds₂.revealedSpks
  hconsumedOpks : ds₁.consumedOpks = ds₂.consumedOpks
  hinsts_len : ds₁.insts.length = ds₂.bhInsts.length
  hmeta1_len : ds₁.instMeta.length = ds₂.bhInsts.length
  hmeta2_len : ds₂.instMeta.length = ds₂.bhInsts.length
  hqStart_le : ds₂.bhInsts.length + qRem ≤ qStart
  hσ_none : ∀ j, ds₂.bhInsts.length ≤ j → σ.insts j = none
  hinstRel : ∀ (j : Nat) (hj : j < ds₂.bhInsts.length), ∃ wm, σ.insts j = some wm ∧
    InstRel kst₂ (ds₁.insts[j]'(by omega)) (ds₁.instMeta[j]'(by omega))
      (ds₂.bhInsts[j]'hj) (ds₂.instMeta[j]'(by omega)) wm
  hdata : KeyIndDataInv S l ds₂ kst₂

private noncomputable def rhsFusedImpl (S : Setup) (ℓ qStart : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool) :
    QueryImpl (CliSpec S ℓ) (StateT (WkgState S ×
      ModelDriverState S ℓ) (StateT (SignalPqxdh.KeyIndState S) CoinLogM)) :=
  fun q ⟨σ, ds₂⟩ kst₂ =>
    (fun x => ((x.1.1.1, (x.1.1.2, x.1.2)), x.2)) <$>
      (((simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
        ((wkgHandle S ℓ qStart q).run σ)).run ds₂).run kst₂)

private theorem rhs_sim_pure_a3 {S : Setup} {ℓ : ℕ} {α : Type}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (a : α) (ds : ModelDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    (((simulateQ impl (pure a)).run ds).run kst).run = pure (((a, ds), kst), []) := by
  simp [simulateQ_pure, StateT.run_pure]

private theorem rhs_sim_bind_a3 {S : Setup} {ℓ : ℕ} {α β : Type}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (m : OracleComp (CliSpec S ℓ) α) (k : α → OracleComp (CliSpec S ℓ) β)
    (ds : ModelDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    (((simulateQ impl (m >>= k)).run ds).run kst).run =
      ((((simulateQ impl m).run ds).run kst).run >>= fun (((a, ds'), kst'), w₁) =>
        (((simulateQ impl (k a)).run ds').run kst').run >>= fun (res, w₂) => pure (res, w₁ ++ w₂)) := by
  simp only [simulateQ_bind, StateT.run_bind, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def]

private theorem rhs_sim_query_a3 {S : Setup} {ℓ : ℕ}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ)) (q : (CliSpec S ℓ).Domain)
    (ds : ModelDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    (((simulateQ impl (query (spec := CliSpec S ℓ) q)).run ds).run kst).run = (((impl q).run ds).run kst).run := by
  simp [simulateQ_query]

private theorem rhs_sim_wkgLiftUnif_a3 {S : Setup} {ℓ : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (c : ProbComp α) (ds : ModelDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    (((simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
      (wkgLiftUnif (S := S) (ℓ := ℓ) c)).run ds).run kst).run = (c >>= fun a => pure (((a, ds), kst), [])) := by
  unfold wkgLiftUnif
  induction c using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind n cont ih =>
      rw [simulateQ_query_bind, rhs_sim_bind_a3]
      simp only [OracleQuery.input_query, OracleQuery.cont_query]
      set impl := cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
      have hq : (((simulateQ impl (query (spec := CliSpec S ℓ) (.inl (.inl (.inl n))))).run ds).run kst).run =
          ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u => pure (((u, ds), kst), [])) := by
        rw [rhs_sim_query_a3]
        change (((StateT.lift (StateT.lift (liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) :
          CoinLogM (Fin (n + 1)))) : BHDrvMCoinLogged S ℓ (Fin (n + 1))).run ds).run kst).run = _
        simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, kgWriterT_run_bind,
          kgWriterT_run_liftM, kgWriterT_run_pure, map_eq_bind_pure_comp, Function.comp_def,
          bind_assoc, pure_bind, List.nil_append]
      change ((((simulateQ impl (query (spec := CliSpec S ℓ) (.inl (.inl (.inl n))))).run ds).run kst).run >>= _) = _
      rw [hq]
      simp only [bind_assoc, pure_bind, List.nil_append]
      congr 1
      funext u
      simp only [id_eq]
      rw [ih u]
      simp

private theorem rhsFusedImpl_run_a3 {S : Setup} {ℓ qStart : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool) (q : (CliSpec S ℓ).Domain)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S) :
    (((rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b q).run (σ, ds₂)).run kst₂).run =
      (((simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
        ((wkgHandle S ℓ qStart q).run σ)).run ds₂).run kst₂).run >>=
          fun ((((r, σ'), ds₂'), kst₂'), w) => pure (((r, (σ', ds₂')), kst₂'), w) := by
  unfold rhsFusedImpl
  dsimp only [StateT.run]
  rw [map_eq_bind_pure_comp, kgWriterT_run_bind]
  simp only [Function.comp_def, kgWriterT_run_pure, map_pure, List.append_nil]

private theorem instRel_with_gs_same {S : Setup} {l : Nat} {kst₂ : SignalPqxdh.KeyIndState S}
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm)
    {gs₁' : GameState KgModPartyState (Plain l) Bytes} {gs₂' : GameState BinState (Plain l) Bytes}
    (hGs' : InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted gs₁' gs₂')
    (hwm_acc : wm.bobAcc = im₂.bobAccepted) :
    InstRel kst₂ { bi₁ with gs := some gs₁' } im₁ { bi₂ with gs := some gs₂' } im₂ wm :=
  { hI with hgs := ⟨gs₁', gs₂', rfl, rfl, hGs'.hb, hGs'.hwin, fun _ => ⟨hwm_acc, instGsRel_with_gs hGs'⟩⟩ }

private theorem instRel_with_gs_aliceAcked {S : Setup} {l : Nat} {kst₂ : SignalPqxdh.KeyIndState S}
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm)
    {gs₁' : GameState KgModPartyState (Plain l) Bytes} {gs₂' : GameState BinState (Plain l) Bytes}
    (hGs' : InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
      { wm with aliceAcked := true } im₂.bobAccepted gs₁' gs₂')
    (hwm_acc : wm.bobAcc = im₂.bobAccepted) :
    InstRel kst₂ { bi₁ with gs := some gs₁' } im₁ { bi₂ with gs := some gs₂' } im₂ { wm with aliceAcked := true } :=
  { hI with hgs := ⟨gs₁', gs₂', rfl, rfl, hGs'.hb, hGs'.hwin, fun _ => ⟨hwm_acc, instGsRel_with_gs hGs'⟩⟩ }

private theorem instRel_with_gs_bobAccept {S : Setup} {l : Nat} {kst₂ : SignalPqxdh.KeyIndState S}
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm)
    {gs₁' : GameState KgModPartyState (Plain l) Bytes} {gs₂' : GameState BinState (Plain l) Bytes} {regB : BitVec 32}
    (hGs' : InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
      { wm with bobRemoteRegId := regB, bobAcc := true } true gs₁' gs₂') :
    InstRel kst₂ { bi₁ with gs := some gs₁' } { im₁ with bobAccepted := true, ikACorrAtAccept := false }
      { bi₂ with gs := some gs₂' } { im₂ with bobAccepted := true, ikACorrAtAccept := false }
      { wm with bobRemoteRegId := regB, bobAcc := true } :=
  { hI with
    hbobAcc_im := rfl
    hikACorr := rfl
    hgs := ⟨gs₁', gs₂', rfl, rfl, hGs'.hb, hGs'.hwin, fun _ => ⟨rfl, instGsRel_with_gs hGs'⟩⟩ }

private theorem hopA3Rel_clean_eq {S : Setup} {l qStart qRem : Nat}
    {ds₁ : KgModDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (i : Nat) :
    kgModDrvInstClean ds₁ i = CryptoVerification.E2E.bhDrvInstClean ds₂ i := by
  have hl1 := hRel.hinsts_len
  have hm1 := hRel.hmeta1_len
  have hm2 := hRel.hmeta2_len
  unfold kgModDrvInstClean CryptoVerification.E2E.bhDrvInstClean
  by_cases hi : i < ds₂.bhInsts.length
  · obtain ⟨wm, _, hI⟩ := hRel.hinstRel i hi
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
    dsimp only
    rw [hI.hsid, hI.hikACorr, hI.hbobAcc_im, hI.hrespSlot, hRel.hrevSpks]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem hopA3Rel_ikACorr_eq {S : Setup} {l qStart qRem : Nat}
    {ds₁ : KgModDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm) :
    kgModInstIkACorrupted ds₁ bi₁ = CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂ := by
  unfold kgModInstIkACorrupted CryptoVerification.E2E.bhInstIkACorrupted
  rw [hI.hsid, show bi₁.hdr.ikAPk = bi₂.hdr.ikAPk by rw [hI.hhdr]; rfl, hRel.hcorrPrins, hRel.hprins]
  rfl

private theorem hopA3Rel_update_inst {S : Setup} {l qStart qRem : Nat}
    {ds₁ : KgModDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (i : Nat) (hi : i < ds₂.bhInsts.length)
    (bi₁' : KgModInst S l) (im₁' : ModelDriverInstanceMeta S)
    (bi₂' : ModelDriverInstance S l) (im₂' : ModelDriverInstanceMeta S) (wm' : WkgInstMeta)
    (hI' : InstRel kst₂ bi₁' im₁' bi₂' im₂' wm') :
    HopA3Rel S l qStart qRem
      { ds₁ with insts := ds₁.insts.set i bi₁', instMeta := ds₁.instMeta.set i im₁' } kst₁
      { σ with insts := fun j => if j = i then some wm' else σ.insts j }
      { ds₂ with bhInsts := ds₂.bhInsts.set i bi₂', instMeta := ds₂.instMeta.set i im₂' } kst₂ :=
  { hRel with
    hinsts_len := by simp [hRel.hinsts_len], hmeta1_len := by simp [hRel.hmeta1_len],
    hmeta2_len := by simp [hRel.hmeta2_len], hqStart_le := by simpa using hRel.hqStart_le,
    hσ_none := fun j hj => by
      have hne : j ≠ i := by
        simp only [List.length_set] at hj
        omega
      simp [hne, hRel.hσ_none j (by simpa using hj)],
    hinstRel := fun j hj => by
      simp only [List.length_set] at hj
      by_cases hji : j = i
      · subst hji
        exact ⟨wm', by simp, by simpa [List.getElem_set_self] using hI'⟩
      · obtain ⟨wm, hwm, hIj⟩ := hRel.hinstRel j hj
        exact ⟨wm, by simp [hji, hwm], by simpa [List.getElem_set_ne (Ne.symm hji)] using hIj⟩,
    hdata := { hRel.hdata with } }

private theorem hopA3Rel_update_inst_sameWkg {S : Setup} {l qStart qRem : Nat}
    {ds₁ : KgModDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (i : Nat) (hi : i < ds₂.bhInsts.length)
    (bi₁' : KgModInst S l) (im₁' : ModelDriverInstanceMeta S)
    (bi₂' : ModelDriverInstance S l) (im₂' : ModelDriverInstanceMeta S)
    {wm : WkgInstMeta} (hwm : σ.insts i = some wm) (hI' : InstRel kst₂ bi₁' im₁' bi₂' im₂' wm) :
    HopA3Rel S l qStart qRem
      { ds₁ with insts := ds₁.insts.set i bi₁', instMeta := ds₁.instMeta.set i im₁' } kst₁ σ
      { ds₂ with bhInsts := ds₂.bhInsts.set i bi₂', instMeta := ds₂.instMeta.set i im₂' } kst₂ := by
  have hσ_eq : ({ σ with insts := fun j => if j = i then some wm else σ.insts j } : WkgState S) = σ := by
    cases σ
    simp only [WkgState.mk.injEq, true_and]
    funext j
    split_ifs with hji
    · subst hji
      exact hwm.symm
    · rfl
  rw [← hσ_eq]
  exact hopA3Rel_update_inst hRel i hi bi₁' im₁' bi₂' im₂' wm hI'

private theorem rhs_unclean_sm_a3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (b : Bool)
    (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S) (i : ℕ)
    (hunc : CryptoVerification.E2E.bhDrvInstClean ds₂ i = false) (sq : (SmSpec ℓ).Domain) :
    (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
      (.inr ⟨i, sq⟩)).run ds₂).run kst₂).run = pure (((bhSmDefaultWithSpqr sq, ds₂), kst₂), []) := by
  change (((cliDrvSMCoinLogged S ℓ run₀ W qep decT encT (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr)
    ⟨i, sq⟩).run ds₂).run kst₂).run = _
  unfold cliDrvSMCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hunc, Bool.not_false, ↓reduceIte, StateT.run_pure,
    kgWriterT_run_pure]

private theorem rhs_earlyCorr_sm_a3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (b : Bool)
    (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S) (i : ℕ)
    (bi₂ : ModelDriverInstance S ℓ) (im₂ : ModelDriverInstanceMeta S)
    (hclean : CryptoVerification.E2E.bhDrvInstClean ds₂ i = true)
    (hbi : ds₂.bhInsts[i]? = some bi₂) (him : ds₂.instMeta[i]? = some im₂)
    (hba : im₂.bobAccepted = false) (hik : CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂ = true)
    (sq : (SmSpec ℓ).Domain) (hbr : bhIsBobRecvSMQuery sq = true) :
    (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
      (.inr ⟨i, sq⟩)).run ds₂).run kst₂).run =
      pure (((bhSmDefaultWithSpqr sq,
        { ds₂ with instMeta := ds₂.instMeta.set i { im₂ with bobAccepted := true, ikACorrAtAccept := true } }),
          kst₂), []) := by
  change (((cliDrvSMCoinLogged S ℓ run₀ W qep decT encT (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr)
    ⟨i, sq⟩).run ds₂).run kst₂).run = _
  unfold cliDrvSMCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hbi, him, hba, Bool.not_false, hbr, hik, Bool.and_self, StateT.run_set, StateT.run_pure,
      kgWriterT_run_pure]

private theorem rhs_bobRecv_nil_a3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (b : Bool)
    (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S) (i : ℕ)
    (bi₂ : ModelDriverInstance S ℓ) (im₂ : ModelDriverInstanceMeta S) (gs₂ : GameState BinState (Plain ℓ) Bytes)
    (hclean : CryptoVerification.E2E.bhDrvInstClean ds₂ i = true)
    (hbi : ds₂.bhInsts[i]? = some bi₂) (him : ds₂.instMeta[i]? = some im₂) (hgs : bi₂.gs = some gs₂)
    (hnoEarly : (!im₂.bobAccepted && CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂) = false) :
    (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
      (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) ∧
    (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
      (.inr ⟨i, .inl (.inr (.B, []))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
  have hp_nil : ∀ acc, bhPartneredInnerBytes acc bi₂.meA.regId bi₂.hdr [] = none := fun acc => by
    cases acc <;> simp [bhPartneredInnerBytes, show bhDecodePreKeyMsgE [] = none from rfl]
  constructor
  · change (((cliDrvSMCoinLogged S ℓ run₀ W qep decT encT (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr)
      ⟨i, .inl (.inl (.inr (.B, [])))⟩).run ds₂).run kst₂).run = _
    unfold cliDrvSMCoinLogged
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hbi, him, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs,
      cliStepLocalSMCoinLogged, hp_nil, Option.isNone_none, StateT.run_pure, kgWriterT_run_pure]
  · change (((cliDrvSMCoinLogged S ℓ run₀ W qep decT encT (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr)
      ⟨i, .inl (.inr (.B, []))⟩).run ds₂).run kst₂).run = _
    unfold cliDrvSMCoinLogged
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hbi, him, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs, cliStepLocalSMCoinLogged]
    have hmal_nil : ∀ b, CryptoVerification.E2E.bhMalformedPreKeyForBob b bi₂.hdr [] = false :=
      fun _ => rfl
    cases im₂.bobAccepted <;> simp [hmal_nil, hp_nil, StateT.run_pure]

private theorem ds₁_set_same_a3 {S : Setup} {l : Nat} (ds₁ : KgModDriverState S l) (i : Nat)
    (bi₁ : KgModInst S l) (im₁ : ModelDriverInstanceMeta S) (gs₁ : GameState KgModPartyState (Plain l) Bytes)
    (hbi₁ : ds₁.insts[i]? = some bi₁) (him₁ : ds₁.instMeta[i]? = some im₁) (hgs₁ : bi₁.gs = some gs₁) :
    { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gs₁ }, instMeta := ds₁.instMeta.set i im₁ } = ds₁ := by
  have hi1 : i < ds₁.insts.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hbi₁
    cases hbi₁
  have hm1 : i < ds₁.instMeta.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at him₁
    cases him₁
  have hb1 : ds₁.insts[i]'hi1 = bi₁ := Option.some.inj (by rwa [List.getElem?_eq_getElem hi1] at hbi₁)
  have hm1_eq : ds₁.instMeta[i]'hm1 = im₁ := Option.some.inj (by rwa [List.getElem?_eq_getElem hm1] at him₁)
  rw [show ({ bi₁ with gs := some gs₁ } : KgModInst S l) = bi₁ by cases bi₁; simp_all,
    show ds₁.insts.set i bi₁ = ds₁.insts by rw [← hb1]; exact List.set_getElem_self hi1,
    show ds₁.instMeta.set i im₁ = ds₁.instMeta by rw [← hm1_eq]; exact List.set_getElem_self hm1]

private theorem rhsFused_sm_const_a3 {S : Setup} {ℓ qep qStart : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (b : Bool)
    (σ : WkgState S) (ds₂ ds₂' : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
    (i : ℕ) (hi_lt : i < qStart) (wm : WkgInstMeta) (hwm : σ.insts i = some wm) (sq : (SmSpec ℓ).Domain)
    (hcli_same : ∀ sq', (bhIsBobRecvSMQuery sq = true → bhIsBobRecvSMQuery sq' = true) →
      (sq' = sq ∨ (∃ c', sq' = .inl (.inl (.inr (.B, c')))) ∨ (∃ c', sq' = .inl (.inr (.B, c')))) →
      (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
        (.inr ⟨i, sq'⟩)).run ds₂).run kst₂).run = pure (((bhSmDefaultWithSpqr sq', ds₂'), kst₂), [])) :
    (((rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b (.inr ⟨i, sq⟩)).run (σ, ds₂)).run kst₂).run =
      pure (((bhSmDefaultWithSpqr sq, (σ, ds₂')), kst₂), []) := by
  rw [rhsFusedImpl_run_a3]
  have h1 := hcli_same sq (fun h => h) (Or.inl rfl)
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · unfold wkgHandle wkgWithInst
    simp [hi_lt, hwm, h1, bhSmDefaultWithSpqr]
  · unfold wkgHandle wkgWithInst
    simp [hi_lt, hwm, h1, bhSmDefaultWithSpqr]
  · cases p with
    | A =>
      unfold wkgHandle wkgWithInst
      simp [hi_lt, hwm, h1, bhSmDefaultWithSpqr]
    | B =>
        have hdel : ∀ c', (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
            (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂'), kst₂), []) :=
          fun c' => hcli_same _ (fun _ => rfl) (Or.inr (Or.inl ⟨c', rfl⟩))
        unfold wkgHandle wkgWithInst
        simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, pure_bind, hwm]
        cases bhDecodePreKeyMsgE c with
        | none => simp [StateT.run_lift, hdel, bhSmDefaultWithSpqr]
        | some m => cases bhPartneredInnerBytes wm.bobAcc wm.randRegIdA wm.hdr1 c with
          | none => simp [StateT.run_lift, hdel, bhSmDefaultWithSpqr]
          | some inner =>
              by_cases h1 : inner.isEmpty = true
              · simp [h1, StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, hdel,
                  bhSmDefaultWithSpqr]
              · by_cases h2 : (!wm.bobAcc) = true
                · simp [h1, h2, StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, hdel,
                    bhSmDefaultWithSpqr]
                · by_cases h3 : (bhDecodePreKeyMsgE inner).isSome = true <;>
                    simp [h1, h2, h3, StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp,
                      hdel, bhSmDefaultWithSpqr]
  · cases p with
    | A =>
      unfold wkgHandle wkgWithInst
      simp [hi_lt, hwm, h1, bhSmDefaultWithSpqr]
    | B =>
        have hinj : ∀ c', (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
            (.inr ⟨i, .inl (.inr (.B, c'))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂'), kst₂), []) :=
          fun c' => hcli_same _ (fun _ => rfl) (Or.inr (Or.inr ⟨c', rfl⟩))
        unfold wkgHandle wkgWithInst
        simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, pure_bind, hwm]
        cases bhDecodePreKeyMsgE c with
        | none =>
          simp [StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, hinj, bhSmDefaultWithSpqr]
        | some m =>
            by_cases h1 : (!wm.bobAcc) = true
            · simp [h1, StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, hinj,
                bhSmDefaultWithSpqr]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · cases bhPartneredInnerBytes true wm.randRegIdA wm.hdr1 c <;>
                  simp [StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, hinj,
                    bhSmDefaultWithSpqr]
              · simp [StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, hinj,
                  bhSmDefaultWithSpqr]
  · unfold wkgHandle wkgWithInst
    simp [hi_lt, hwm, h1, bhSmDefaultWithSpqr]

section SmSteps

variable {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt β : Type}
  (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
  (ds₁ : KgModDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
  (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
  (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂)
  (i : ℕ) (hi : i < ds₂.bhInsts.length)
  (bi₁ : KgModInst S ℓ) (im₁ : ModelDriverInstanceMeta S)
  (bi₂ : ModelDriverInstance S ℓ) (im₂ : ModelDriverInstanceMeta S) (wm : WkgInstMeta)
  (gs₁ : GameState KgModPartyState (Plain ℓ) Bytes) (gs₂ : GameState BinState (Plain ℓ) Bytes)
  (hbi₁ : ds₁.insts[i]? = some bi₁) (him₁ : ds₁.instMeta[i]? = some im₁)
  (hbi₂ : ds₂.bhInsts[i]? = some bi₂) (him₂ : ds₂.instMeta[i]? = some im₂)
  (hwm : σ.insts i = some wm) (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm)
  (hgs₁ : bi₁.gs = some gs₁) (hgs₂ : bi₂.gs = some gs₂)
  (hGs : InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted gs₁ gs₂)
  (hwm_acc : wm.bobAcc = im₂.bobAccepted) (hclean : CryptoVerification.E2E.bhDrvInstClean ds₂ i = true)

include hRel hi hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean

private theorem hopA3_sm_transmit_chall_core (hℓ : ℓ < 10 ^ 6) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (sq : (SmSpec ℓ).Domain)
    (hsq : (∃ P m r, sq = .inl (.inl (.inl (.inl (P, m, r))))) ∨ (∃ P m₀ m₁ r, sq = .inl (.inl (.inl (.inr (P,
      m₀, m₁, r))))))
    (cont₁ : (SmSpec ℓ).Range sq → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (cont₂ : (SmSpec ℓ).Range sq → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
      sq⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, sq⟩)).run (σ, ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  have hi_lt : i < qStart := by
    have := hRel.hqStart_le
    omega
  have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
  have hmlen : ∀ m : Plain ℓ, m.toList.length ≤ CryptoVerification.SignalSession.maxPlaintextBytes := fun m => by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes
    simp
    omega
  have hstep_send : ∀ (P_p : Party) (m : Plain ℓ) (isChall : Bool) (coins : BitVec 512)
      (s₁ : GameState KgModPartyState (Plain ℓ) Bytes) (s₂ : GameState BinState (Plain ℓ) Bytes)
      (hGs' : InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted s₁ s₂),
      let out₁ := kgModSend realPEParams (s₁.st P_p) m.toList coins
      let out₂ := CryptoVerification.E2E.cliPqSend run₀ realPEParams
        (CryptoVerification.E2E.cliPqDirOf bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) (s₂.st P_p))
          (s₂.st P_p) m.toList coins
      let wkgOut := if P_p == .B || wm.aliceAcked then out₂.2
        else match bhDecodePreKeyMsgE out₂.2 with
          | some m0 => CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m0.inner).bytes
          | none => out₂.2
      out₁.2 = wkgOut ∧ InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted
        (s₁.record (2 + 1) P_p out₁.1 ⟨⟨P_p, s₁.epoch P_p, s₁.idx P_p + 1⟩, m, out₁.2⟩ isChall)
        (s₂.record (2 + 1) P_p out₂.1 ⟨⟨P_p, s₂.epoch P_p, s₂.idx P_p + 1⟩, m, out₂.2⟩ isChall) := by
    intro P_p m isChall coins s₁ s₂ hGs'
    cases P_p with
    | A =>
        rcases kgModSend_a3_A (sigs := CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
          hSpec hI.horigRegA hI.hhdr0 hI.hhdr1 hGs'.hA m.toList (hmlen m) coins with
          ⟨hA', ⟨hc1, hc2⟩ | ⟨hack, inner, hc1, hc2, hne, hhd, hlen⟩ | ⟨hack, inner, hc1, hc2, hne, hhd, hlen⟩⟩
        · exact ⟨by rw [hc1, hc2]; cases wm.aliceAcked <;> rfl, instGsRel_record_A hGs' hA'
            (r₁ := ⟨⟨.A, s₁.epoch .A, s₁.idx .A + 1⟩, m, _⟩) (r₂ := ⟨⟨.A, s₂.epoch .A, s₂.idx .A + 1⟩, m, _⟩)
            ⟨by simp [hGs'.hepoch, hGs'.hidx], rfl, Or.inl ⟨hc1.trans hc2.symm, fun _ => Or.inl hc1⟩⟩ isChall⟩
        · exact ⟨by simp only [hack, Bool.or_false, hc2, bhDecodePreKeyMsgE_wirePrekey_kg]; exact hc1,
            instGsRel_record_A hGs' hA' (r₁ := ⟨⟨.A, s₁.epoch .A, s₁.idx .A + 1⟩, m, _⟩)
              (r₂ := ⟨⟨.A, s₂.epoch .A, s₂.idx .A + 1⟩, m, _⟩)
              ⟨by simp [hGs'.hepoch, hGs'.hidx], rfl, Or.inr ⟨rfl, inner, hc1, hc2, hne, hhd, hlen⟩⟩ isChall⟩
        · exact ⟨by simp only [hack, Bool.or_true, ↓reduceIte, hc1, hc2],
            instGsRel_record_A hGs' hA' (r₁ := ⟨⟨.A, s₁.epoch .A, s₁.idx .A + 1⟩, m, _⟩)
              (r₂ := ⟨⟨.A, s₂.epoch .A, s₂.idx .A + 1⟩, m, _⟩)
              ⟨by simp [hGs'.hepoch, hGs'.hidx], rfl, Or.inl ⟨hc1.trans hc2.symm, fun _ => Or.inr ⟨inner, hc1, hne, hhd, hlen⟩⟩⟩ isChall⟩
    | B =>
        have hS := kgModSend_a3_B hSpec hGs'.hB m.toList (hmlen m) coins
        exact ⟨by simp [hS.2], instGsRel_record_B hGs' hS.1
          (r₁ := ⟨⟨.B, s₁.epoch .B, s₁.idx .B + 1⟩, m, _⟩) (r₂ := ⟨⟨.B, s₂.epoch .B, s₂.idx .B + 1⟩, m, _⟩)
          ⟨by simp [hGs'.hepoch, hGs'.hidx], rfl, Or.inl ⟨hS.2, fun h => by cases h⟩⟩ isChall⟩
  have hwrap : ∀ (P_p : Party) (c₁ c₂ : Bytes),
      c₁ = (if P_p == .B || wm.aliceAcked then c₂ else match bhDecodePreKeyMsgE c₂ with
        | some m0 => CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m0.inner).bytes
        | none => c₂) →
      some c₁ = if (P_p == .B || wm.aliceAcked) = true then some c₂ else match bhDecodePreKeyMsgE c₂ with
        | some m0 =>
          some (CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m0.inner).bytes)
        | none => some c₂ := by
    intro P_p c₁ c₂ h
    rw [h]
    split_ifs <;> [rfl; cases bhDecodePreKeyMsgE c₂ <;> rfl]
  rcases hsq with ⟨P_p, m, r, rfl⟩ | ⟨P_p, m₀, m₁, r, rfl⟩
  · have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
        (.inr ⟨i, .inl (.inl (.inl (.inl (P_p, m, r))))⟩)).run ds₁).run kst₁).run =
      ((CryptoVerification.E2E.transmitRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
        (gs₁.st .A) (gs₁.st .B)))
          (2 + 1) qep (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (P_p, m, r)).run gs₁).run >>= fun ((res,
            gsOut), w) =>
        pure (((res,
          { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }),
          kst₁), w) := by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inl (.inl (P_p, m,
        r))))⟩).run ds₁).run kst₁).run = _
      unfold kgModDrvSM
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁,
        kgModStepLocalSM, kgModRunStdSM, StateT.run_lift, StateT.run_set, StateT.run_pure,
        kgModMetaAfterSM, CryptoVerification.E2E.bhIsBobAcceptSMResp, kgWriterT_run_bind,
        map_eq_bind_pure_comp, Function.comp_apply, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]; rfl
    have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
        (.inr ⟨i, .inl (.inl (.inl (.inl (P_p, m, r))))⟩)).run (σ, ds₂)).run kst₂).run =
      ((CryptoVerification.E2E.transmitRM (smSchemeCoinLogged
        (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
          (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
          (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (P_p, m,
            r)).run gs₂).run >>= fun ((optC0, gsOut), w) =>
        let out := match optC0 with
          | none => none
          | some c0 =>
              if P_p == .B || wm.aliceAcked then some c0 else match bhDecodePreKeyMsgE c0 with
                | some m0 =>
                  some (CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m0.inner).bytes)
                | none => some c0
        pure (((out, (σ,
          { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ })),
          kst₂), w) := by
      rw [rhsFusedImpl_run_a3]
      unfold wkgHandle wkgWithInst
      simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, hwm, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inr ⟨i, .inl (.inl (.inl (.inl (P_p, m, r))))⟩)).run ds₂).run kst₂).run =
        ((CryptoVerification.E2E.transmitRM (smSchemeCoinLogged
          (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
            (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
            (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (P_p, m,
              r)).run gs₂).run >>= fun ((res, gsOut), w) =>
          pure (((res,
            { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }), kst₂), w) := by
        change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
          CoinLogM) bhNoExtWithSpqr)
          ⟨i, .inl (.inl (.inl (.inl (P_p, m, r))))⟩).run ds₂).run kst₂).run = _
        unfold cliDrvSMCoinLogged
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂,
          cliStepLocalSMCoinLogged, cliRunStdSMCoinLogged, StateT.run_lift, StateT.run_set, StateT.run_pure,
          CryptoVerification.E2E.bhMetaAfterSM, CryptoVerification.E2E.bhIsBobAcceptSMResp,
          kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil,
            bind_assoc, pure_bind]; rfl
      rw [hcli]
      simp only [bind_assoc, pure_bind]
      congr 1
      funext ⟨⟨optC0, gsOut⟩, w⟩
      cases optC0 with
      | none => simp [StateT.run_pure]
      | some c0 =>
        dsimp only
        split_ifs <;> [simp [StateT.run_pure]; (cases h : bhDecodePreKeyMsgE c0 <;> simp [h, StateT.run_pure])]
    rw [hL, hR, transmitRM_run_a3, transmitRM_run_a3, hGs.hwin, instGsRel_sendOK hGs P_p]
    by_cases hskip : (!(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs₂ P_p || gs₂.win) =
      true
    · simp only [hskip, ↓reduceIte, pure_bind]
      exact hcont none _ _ _ _ _ []
        (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
        (instRel_with_gs_same hI hGs hwm_acc))
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      congr 1
      funext ⟨coins, bad⟩
      have hsendOK : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs₂ P_p = true := by
        cases h : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs₂ P_p <;>
          [simp [h] at hskip; rfl]
      rcases instGsRel_epMgmt (Δ := 2 + 1) (qep := qep) hGs P_p bad (fun hba =>
          sendOK_bob_ne_of_epochB0_a3 decT encT gs₂ P_p hsendOK (by rw [← hGs.hepoch]; exact hGs.hepochB0 hba)) with
        ⟨hn1, hn2⟩ | ⟨s₁, s₂, hs1, hs2, hGs'⟩
      · rw [hn1, hn2]
        simp only [pure_bind]
        exact hcont none _ _ _ _ _ []
          (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
          (instRel_with_gs_same hI hGs hwm_acc))
      · rw [hs1, hs2]
        simp only [pure_bind]
        obtain ⟨hct, hGs_rec⟩ := hstep_send P_p m false coins s₁ s₂ hGs'
        dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme] at hct ⊢
        rw [hwrap P_p _ _ hct]
        exact hcont _ _ _ _ _ _ [coins]
          (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂ hwm
          (instRel_with_gs_same hI hGs_rec hwm_acc))
  · have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
        (.inr ⟨i, .inl (.inl (.inl (.inr (P_p, m₀, m₁, r))))⟩)).run ds₁).run kst₁).run =
      ((CryptoVerification.E2E.challRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
        (gs₁.st .A) (gs₁.st .B)))
          (2 + 1) qep (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (P_p, m₀, m₁, r)).run gs₁).run >>= fun ((res,
            gsOut), w) =>
        pure (((res,
          { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }),
          kst₁), w) := by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inl (.inr (P_p, m₀, m₁,
        r))))⟩).run ds₁).run kst₁).run = _
      unfold kgModDrvSM
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁,
        kgModStepLocalSM, kgModRunStdSM, StateT.run_lift, StateT.run_set, StateT.run_pure,
        kgModMetaAfterSM, CryptoVerification.E2E.bhIsBobAcceptSMResp, kgWriterT_run_bind,
        map_eq_bind_pure_comp, Function.comp_apply, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]; rfl
    have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
        (.inr ⟨i, .inl (.inl (.inl (.inr (P_p, m₀, m₁, r))))⟩)).run (σ, ds₂)).run kst₂).run =
      ((CryptoVerification.E2E.challRM (smSchemeCoinLogged (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
          (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
          (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (P_p, m₀, m₁,
            r)).run gs₂).run >>= fun ((optC0, gsOut), w) =>
        let out := match optC0 with
          | none => none
          | some c0 =>
              if P_p == .B || wm.aliceAcked then some c0 else match bhDecodePreKeyMsgE c0 with
                | some m0 =>
                  some (CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m0.inner).bytes)
                | none => some c0
        pure (((out, (σ,
          { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ })),
          kst₂), w) := by
      rw [rhsFusedImpl_run_a3]
      unfold wkgHandle wkgWithInst
      simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, hwm, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inr ⟨i, .inl (.inl (.inl (.inr (P_p, m₀, m₁, r))))⟩)).run ds₂).run kst₂).run =
        ((CryptoVerification.E2E.challRM (smSchemeCoinLogged (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
            (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
            (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (P_p, m₀, m₁,
              r)).run gs₂).run >>= fun ((res, gsOut), w) =>
          pure (((res,
            { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }), kst₂), w) := by
        change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
          CoinLogM) bhNoExtWithSpqr)
          ⟨i, .inl (.inl (.inl (.inr (P_p, m₀, m₁, r))))⟩).run ds₂).run kst₂).run = _
        unfold cliDrvSMCoinLogged
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂,
          cliStepLocalSMCoinLogged, cliRunStdSMCoinLogged, StateT.run_lift, StateT.run_set, StateT.run_pure,
          CryptoVerification.E2E.bhMetaAfterSM, CryptoVerification.E2E.bhIsBobAcceptSMResp,
          kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil,
            bind_assoc, pure_bind]; rfl
      rw [hcli]
      simp only [bind_assoc, pure_bind]
      congr 1
      funext ⟨⟨optC0, gsOut⟩, w⟩
      cases optC0 with
      | none => simp [StateT.run_pure]
      | some c0 =>
        dsimp only
        split_ifs <;> [simp [StateT.run_pure]; (cases h : bhDecodePreKeyMsgE c0 <;> simp [h, StateT.run_pure])]
    rw [hL, hR, challRM_run_a3, challRM_run_a3, hGs.hwin, instGsRel_sendOK hGs P_p]
    by_cases hskip : (!(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs₂ P_p || gs₂.win) =
      true
    · simp only [hskip, ↓reduceIte, pure_bind]
      exact hcont none _ _ _ _ _ []
        (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
        (instRel_with_gs_same hI hGs hwm_acc))
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      congr 1
      funext ⟨coins, bad⟩
      have hsendOK : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs₂ P_p = true := by
        cases h : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs₂ P_p <;>
          [simp [h] at hskip; rfl]
      rcases instGsRel_epMgmt (Δ := 2 + 1) (qep := qep) hGs P_p bad (fun hba =>
          sendOK_bob_ne_of_epochB0_a3 decT encT gs₂ P_p hsendOK (by rw [← hGs.hepoch]; exact hGs.hepochB0 hba)) with
        ⟨hn1, hn2⟩ | ⟨s₁, s₂, hs1, hs2, hGs'⟩
      · rw [hn1, hn2]
        simp only [pure_bind]
        exact hcont none _ _ _ _ _ []
          (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
          (instRel_with_gs_same hI hGs hwm_acc))
      · rw [hs1, hs2]
        dsimp only
        rw [instGsRel_safeCh hGs' P_p, hGs'.hepoch,
          show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).base =
            (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base from rfl]
        by_cases hch : (!s₂.safeCh (2 + 1) P_p || !(CryptoVerification.E2E.bhConfigSpkS (Msg :=
          Plain ℓ) decT encT).base.challAllowedIn (s₂.epoch P_p)) = true
        · simp only [hch, ↓reduceIte, pure_bind]
          exact hcont none _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
            (instRel_with_gs_same hI hGs hwm_acc))
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, hGs.hb, pure_bind]
          obtain ⟨hct,
            hGs_rec⟩ :=
            hstep_send P_p (((CryptoVerification.E2E.bhConfigSpkS (Msg :=
            Plain ℓ) decT encT).base.challMsg (s₂.epoch P_p)).getD (if gs₂.b then m₁ else m₀)) true coins s₁ s₂ hGs'
          dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme] at hct ⊢
          rw [hwrap P_p _ _ hct]
          rw [hGs'.hepoch] at hGs_rec
          exact hcont _ _ _ _ _ _ [coins]
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂ hwm
            (instRel_with_gs_same hI hGs_rec hwm_acc))

private theorem hopA3_sm_deliver_A (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams) (c : Bytes)
    (cont₁ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (cont₂ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → WkgState S × ModelDriverState S ℓ →
      SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
      .inl (.inl (.inr (.A, c)))⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inl (.inr (.A,
      c)))⟩)).run (σ, ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  have hi_lt : i < qStart := by
    have := hRel.hqStart_le
    omega
  have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
  cases hdec : bhDecodePreKeyMsgE c with
  | some m =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
          (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
        change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inr (.A,
          c)))⟩).run ds₁).run kst₁).run = _
        unfold kgModDrvSM
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁, kgModStepLocalSM, hdec,
            Option.isSome_some, StateT.run_pure, kgWriterT_run_pure]
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
          (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)), kst₂),
            []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle wkgWithInst
        simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hwm, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b)
            (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
          change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
            CoinLogM) bhNoExtWithSpqr)
            ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds₂).run kst₂).run = _
          unfold cliDrvSMCoinLogged
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂, cliStepLocalSMCoinLogged,
              hdec, Option.isSome_some, StateT.run_pure, kgWriterT_run_pure]
        rw [hcli]
        simp [StateT.run_pure]
      rw [hL, hR]
      simp only [pure_bind]
      exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
  | none =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
          (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run ds₁).run kst₁).run =
        ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
          (gs₁.st .A) (gs₁.st .B)))
            (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (.A, c)).run gs₁).run >>= fun ((res, gsOut), w) =>
          pure (((res,
            { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }),
            kst₁), w) := by
        change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inr (.A,
          c)))⟩).run ds₁).run kst₁).run = _
        unfold kgModDrvSM
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁, kgModStepLocalSM, hdec,
            Option.isSome_none,
          kgModRunStdSM, StateT.run_lift, StateT.run_set, StateT.run_pure, kgModMetaAfterSM,
            CryptoVerification.E2E.bhIsBobAcceptSMResp,
          kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil,
            bind_assoc, pure_bind]; rfl
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
          (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run (σ, ds₂)).run kst₂).run =
        ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged
          (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
            (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
            (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.A, c)).run gs₂).run >>= fun ((optRr,
              gsOut), w) =>
          let σ' := match optRr with
            | some (.accepted _ _ _) =>
              { σ with insts := fun j => if j = i then some { wm with aliceAcked := true } else σ.insts j }
            | _ => σ
          pure (((optRr, (σ',
            { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ })), kst₂), w) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle wkgWithInst
        simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hwm, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b)
            (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run ds₂).run kst₂).run =
          ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged
            (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
              (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
              (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.A, c)).run gs₂).run >>= fun ((res,
                gsOut), w) =>
            pure (((res,
              { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }), kst₂), w) := by
          change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
            CoinLogM) bhNoExtWithSpqr)
            ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds₂).run kst₂).run = _
          unfold cliDrvSMCoinLogged
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂, cliStepLocalSMCoinLogged,
              hdec, Option.isSome_none,
            cliRunStdSMCoinLogged, StateT.run_lift, StateT.run_set, StateT.run_pure,
              CryptoVerification.E2E.bhMetaAfterSM,
            CryptoVerification.E2E.bhIsBobAcceptSMResp, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def,
            kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]; rfl
        rw [hcli]
        simp only [bind_assoc, pure_bind]
        congr 1
        funext ⟨⟨optRr, gsOut⟩, w⟩
        cases optRr with
        | none => simp [StateT.run_pure]
        | some rr => cases rr <;> simp [StateT.run_set, StateT.run_pure]
      rw [hL, hR, deliverRM_run_a3 _ _ (fun _ _ _ => rfl), deliverRM_run_a3 _ _ (fun _ _ _ => rfl), hGs.hwin]
      by_cases hwin : gs₂.win = true
      · simp only [hwin, ↓reduceIte, pure_bind]
        exact hcont none _ _ _ _ _ []
          (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
          (instRel_with_gs_same hI hGs hwm_acc))
      · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
        unfold CryptoGames.SM.GameState.inTransit
        dsimp only [Party.other]
        rcases list_forall2_find_bob_a3 hGs.htrans c with ⟨hn1, hn2⟩ | ⟨r₁, r₂, hs1, hs2, hpos, _⟩
        · rw [hn1, hn2]
          simp only [pure_bind]
          exact hcont none _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
            (instRel_with_gs_same hI hGs hwm_acc))
        · rw [hs1, hs2]
          simp only [bind_assoc]
          congr 1
          funext rc
          dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme]
          rcases kgModReceive_a3_A (sigs := CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) hSpec hGs.hA c hdec rc with
            ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hA'⟩
          · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
            rw [hr1, hr2]
            simp only [pure_bind]
            exact hcont (some .rejected) _ _ _ _ _ []
              (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
              { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
          · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
            rw [hr1, hr2]
            simp only [pure_bind, hGs.hchall, hpos]
            exact hcont _ _ _ _ _ _ []
              (hopA3Rel_update_inst hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂
              { wm with aliceAcked :=
                true } (instRel_with_gs_aliceAcked hI (instGsRel_accept_A hGs hA' r₂.pos) hwm_acc))

private theorem hopA3_sm_inject_A (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams) (c : Bytes)
    (cont₁ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (cont₂ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → WkgState S × ModelDriverState S ℓ →
      SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i, .inl (.inr (.A,
      c))⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inr (.A, c))⟩)).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  have hi_lt : i < qStart := by
    have := hRel.hqStart_le
    omega
  have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
  by_cases hpk : (c.head? == some CryptoVerification.E2E.wirePrekey) = true
  · have hpk_msg : (c.head? == some msgTypePreKey) = true := hpk
    have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
        (.inr ⟨i, .inl (.inr (.A, c))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.A, c))⟩).run ds₁).run kst₁).run = _
      unfold kgModDrvSM
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁, kgModStepLocalSM, hpk_msg,
        StateT.run_pure, kgWriterT_run_pure]
    have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
        (.inr ⟨i, .inl (.inr (.A, c))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)), kst₂), []) := by
      rw [rhsFusedImpl_run_a3]
      unfold wkgHandle wkgWithInst
      simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, hwm, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inr ⟨i, .inl (.inr (.A, c))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
        change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
          CoinLogM) bhNoExtWithSpqr)
          ⟨i, .inl (.inr (.A, c))⟩).run ds₂).run kst₂).run = _
        unfold cliDrvSMCoinLogged
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂, cliStepLocalSMCoinLogged,
          hpk, StateT.run_pure, kgWriterT_run_pure]
      rw [hcli]
      simp [StateT.run_pure]
    rw [hL, hR]
    simp only [pure_bind]
    exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
  · have hpk_f : (c.head? == some CryptoVerification.E2E.wirePrekey) = false :=
      Bool.eq_false_iff.mpr hpk
    have hpk_msg_f : (c.head? == some msgTypePreKey) = false := hpk_f
    have hdec : bhDecodePreKeyMsgE c = none :=
      bhDecodePreKeyMsgE_head_ne_kg (fun h => hpk (beq_iff_eq.mpr h))
    have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
        (.inr ⟨i, .inl (.inr (.A, c))⟩)).run ds₁).run kst₁).run =
      ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
        (gs₁.st .A) (gs₁.st .B)))
          (2 + 1) qep (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (.A, c)).run gs₁).run >>= fun ((res, gsOut), w) =>
        pure (((res,
          { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }),
          kst₁), w) := by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.A, c))⟩).run ds₁).run kst₁).run = _
      unfold kgModDrvSM
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁, kgModStepLocalSM, hpk_msg_f,
        kgModRunStdSM, StateT.run_lift, StateT.run_set, StateT.run_pure, kgModMetaAfterSM,
          CryptoVerification.E2E.bhIsBobAcceptSMResp,
        kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil,
          bind_assoc, pure_bind]; rfl
    have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
        (.inr ⟨i, .inl (.inr (.A, c))⟩)).run (σ, ds₂)).run kst₂).run =
      ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged
        (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
          (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
          (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.A,
            c)).run gs₂).run >>= fun ((optRr, gsOut), w) =>
        let σ' := match optRr with
          | some (.accepted _ _ _) =>
            { σ with insts := fun j => if j = i then some { wm with aliceAcked := true } else σ.insts j }
          | _ => σ
        pure (((optRr, (σ',
          { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ })), kst₂), w) := by
      rw [rhsFusedImpl_run_a3]
      unfold wkgHandle wkgWithInst
      simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, hwm, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inr ⟨i, .inl (.inr (.A, c))⟩)).run ds₂).run kst₂).run =
        ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged
          (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
            (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
            (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.A,
              c)).run gs₂).run >>= fun ((res, gsOut), w) =>
          pure (((res,
            { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }), kst₂), w) := by
        change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
          CoinLogM) bhNoExtWithSpqr)
          ⟨i, .inl (.inr (.A, c))⟩).run ds₂).run kst₂).run = _
        unfold cliDrvSMCoinLogged
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂, cliStepLocalSMCoinLogged,
          hpk_f, cliRunStdSMCoinLogged, StateT.run_lift, StateT.run_set, StateT.run_pure,
            CryptoVerification.E2E.bhMetaAfterSM,
          CryptoVerification.E2E.bhIsBobAcceptSMResp, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def,
          kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]; rfl
      rw [hcli]
      simp only [bind_assoc, pure_bind]
      congr 1
      funext ⟨⟨optRr, gsOut⟩, w⟩
      cases optRr with
      | none => simp [StateT.run_pure]
      | some rr => cases rr <;> simp [StateT.run_set, StateT.run_pure]
    have hit_eq : (gs₁.inTransit Party.A.other c).isSome = (gs₂.inTransit Party.A.other c).isSome := by
      unfold CryptoGames.SM.GameState.inTransit
      dsimp only [Party.other]
      rcases list_forall2_find_bob_a3 hGs.htrans c with ⟨h1, h2⟩ | ⟨_, _, h1, h2, _⟩ <;> simp [h1, h2]
    rw [hL, hR, injectRM_run_a3, injectRM_run_a3, hGs.hwin, hit_eq, instGsRel_safeInj hGs,
      show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).injOK c =
        (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c from rfl]
    by_cases hskip : (gs₂.win || (gs₂.inTransit Party.A.other c).isSome || !gs₂.safeInj (2 + 1) ||
        !(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c) = true
    · simp only [hskip, ↓reduceIte, pure_bind]
      exact hcont none _ _ _ _ _ []
        (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
        (instRel_with_gs_same hI hGs hwm_acc))
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      congr 1
      funext rc
      dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme]
      rcases kgModReceive_a3_A (sigs := CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) hSpec hGs.hA c hdec rc with
        ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hA'⟩
      · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
        rw [hr1, hr2]
        simp only [pure_bind]
        exact hcont (some .rejected) _ _ _ _ _ []
          (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
          (instRel_with_gs_same hI hGs hwm_acc))
      · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
        rw [hr1, hr2]
        dsimp only
        rw [instGsRel_trivial hGs ⟨Party.A.other, t, idx⟩,
          show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).base =
            (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base from rfl]
        split_ifs
        · simp only [pure_bind]
          exact hcont (some .rejected) _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
            { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
        · simp only [pure_bind]
          exact hcont _ _ _ _ _ _ []
            (hopA3Rel_update_inst hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂
            { wm with aliceAcked := true } (instRel_with_gs_aliceAcked hI (instGsRel_accept_A hGs hA' ⟨Party.A.other,
              t, idx⟩) hwm_acc))
        · simp only [pure_bind]
          exact hcont (some .rejected) _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂ hwm
            (instRel_with_gs_same hI (instGsRel_win hGs) hwm_acc))
        · simp only [pure_bind]
          exact hcont (some .rejected) _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
            { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))

private theorem hopA3_sm_corr (P_p : Party)
    (cont₁ : Option BinState → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (cont₂ : Option BinState → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
      .inr P_p⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inr P_p⟩)).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  have hi_lt : i < qStart := by
    have := hRel.hqStart_le
    omega
  have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
  have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
    .inr P_p⟩)).run ds₁).run kst₁).run =
      ((liftStateT (n := CoinLogM) (Option.map KgModPartyState.bin <$>
          CryptoGames.SM.corrR (kgModConfigSpkS (Msg := Plain ℓ) decT encT) P_p)).run gs₁).run >>= fun ((res,
            gsOut), w) =>
        pure (((res,
          { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }),
          kst₁), w) := by
    change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inr P_p⟩).run ds₁).run kst₁).run = _
    unfold kgModDrvSM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₁, kgModStepLocalSM, kgModRunStdSM,
      StateT.run_lift, StateT.run_set, StateT.run_pure, kgModMetaAfterSM, CryptoVerification.E2E.bhIsBobAcceptSMResp,
      kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil,
        bind_assoc, pure_bind]; rfl
  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inr P_p⟩)).run (σ,
    ds₂)).run kst₂).run =
      ((liftStateT (n := CoinLogM) (CryptoGames.SM.corrR (CryptoVerification.E2E.bhConfigSpkS (Msg :=
        Plain ℓ) decT encT) P_p)).run gs₂).run >>=
        fun ((optBs, gsOut), w) =>
          let x1 := match P_p with | .A => keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1 | .B => keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1
          let out :=
            match optBs with | none => none | some bs => some { bs with bytes := rewrapSessionRecord x1 bs.bytes }
          pure (((out, (σ,
            { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ })), kst₂), w) := by
    rw [rhsFusedImpl_run_a3]
    have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some b)
        (.inr ⟨i, .inr P_p⟩)).run ds₂).run kst₂).run =
      ((liftStateT (n := CoinLogM) (CryptoGames.SM.corrR (CryptoVerification.E2E.bhConfigSpkS (Msg :=
        Plain ℓ) decT encT) P_p)).run gs₂).run >>=
        fun ((res, gsOut), w) =>
          pure (((res,
            { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }), kst₂), w) := by
      change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
        CoinLogM) bhNoExtWithSpqr)
        ⟨i, .inr P_p⟩).run ds₂).run kst₂).run = _
      unfold cliDrvSMCoinLogged
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs₂, cliStepLocalSMCoinLogged,
          cliRunStdSMCoinLogged,
        StateT.run_lift, StateT.run_set, StateT.run_pure, CryptoVerification.E2E.bhMetaAfterSM,
          CryptoVerification.E2E.bhIsBobAcceptSMResp,
        kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil,
          bind_assoc, pure_bind]; rfl
    have hw_run : ((wkgHandle S ℓ qStart (.inr ⟨i, .inr P_p⟩)).run σ) =
        (query (spec := CliSpec S ℓ) (.inr ⟨i, .inr P_p⟩) >>= fun optBs => pure (
          (match optBs with
           | none => none
           | some bs =>
               some { bs with bytes := rewrapSessionRecord (match P_p with
                 | .A => keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1
                 | .B => keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) bs.bytes }), σ)) := by
      unfold wkgHandle wkgWithInst
      simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, hwm, StateT.run_lift, bind_assoc]
      congr 1
      funext optBs
      cases optBs with
      | none => simp [StateT.run_pure]
      | some _ =>
        simp only [StateT.run_pure]
        cases P_p <;> rfl
    rw [hw_run, rhs_sim_bind_a3, rhs_sim_query_a3, hcli, bind_assoc, bind_assoc]
    congr 1
    funext ⟨⟨optBs, gsOut⟩, w⟩
    rw [pure_bind]
    dsimp only
    rw [rhs_sim_pure_a3, pure_bind, pure_bind, List.append_nil]
    cases optBs <;> cases P_p <;> rfl
  rw [hL, hR, corrRM_run_a3, corrRM_id_run_a3, hGs.hwin, instGsRel_corrAllowed hGs P_p,
    show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).r1 =
      (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).r1 from rfl,
    instGsRel_inWindow hGs P_p, instGsRel_corrOK hGs P_p]
  have hite_t : ∀ {α : Type} {c : Prop} [Decidable c] {a b : α}, c → (if c then a else b) = a := by
    intro _ _ _ _ _ h
    split_ifs
    rfl
  have hite_f : ∀ {α : Type} {c : Prop} [Decidable c] {a b : α}, ¬c → (if c then a else b) = b := by
    intro _ _ _ _ _ h
    split_ifs
    rfl
  by_cases hskip : (gs₂.win || !gs₂.corrAllowed P_p ||
      ((CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).r1 && CryptoGames.SM.inWindow gs₂ P_p) ||
      !(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).corrOK gs₂ P_p) = true
  · rw [hite_t hskip, hite_t hskip, pure_bind, pure_bind]
    exact hcont none _ _ _ _ _ []
      (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
      (instRel_with_gs_same hI hGs hwm_acc))
  · rw [hite_f hskip, hite_f hskip, pure_bind, pure_bind]
    have hcorrOK : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).corrOK gs₂ P_p = true := by
      cases h : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).corrOK gs₂ P_p <;>
        [simp [h] at hskip; rfl]
    let bs₂ := gs₂.st P_p
    let newBytes := rewrapSessionRecord
      (match P_p with | .A => keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1 | .B => keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1)
      (gs₂.st P_p).bytes
    have hbin_eq : (gs₁.st P_p).bin = { bs₂ with bytes := newBytes } := by
        cases P_p with
        | A =>
            have hrew := rewrap_partyInvA_a3 hGs.hA
            dsimp only [bs₂, newBytes]
            cases h1 : (gs₁.st .A).bin
            cases h2 : gs₂.st .A
            have hp1 := hGs.hA.hp₁
            have hp2 := hGs.hA.hp₂
            have hep := hGs.hA.hep
            rw [h1] at hp1 hep hrew
            rw [h2] at hp2 hep hrew
            dsimp only at hp1 hp2 hep hrew ⊢
            rw [hp1, hp2, hrew, hep]
        | B =>
            have hne0 := corrOK_bob_epoch_ne0_a3 decT encT gs₂ hcorrOK
            have hba : im₂.bobAccepted = true := by
              cases hba : im₂.bobAccepted <;> [exact absurd (by rw [← hGs.hepoch]; exact hGs.hepochB0 hba) hne0; rfl]
            have hB' : PartyInvB bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm true (gs₁.st .B) (gs₂.st .B) :=
              hba ▸ hGs.hB
            have hrew := rewrap_partyInvB_a3 hB'
            dsimp only [bs₂, newBytes]
            cases h1 : (gs₁.st .B).bin
            cases h2 : gs₂.st .B
            have hp1 := hB'.hp₁
            have hp2 := hB'.hp₂
            have hep := hB'.hep
            rw [h1] at hp1 hep hrew
            rw [h2] at hp2 hep hrew
            dsimp only at hp1 hp2 hep hrew ⊢
            rw [hp1, hp2, hrew, hep]
    rw [hbin_eq]
    cases P_p <;> exact hcont _ _ _ _ _ _ []
      (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂ hwm
      (instRel_with_gs_same hI (instGsRel_afterCorr hGs _) hwm_acc))

private theorem hopA3_sm_deliver_B (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (hnoEarly : (!im₂.bobAccepted && CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂) = false) (c : Bytes)
    (cont₁ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (cont₂ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → WkgState S × ModelDriverState S ℓ →
      SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
      .inl (.inl (.inr (.B, c)))⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inl (.inr (.B,
      c)))⟩)).run (σ, ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  have hi_lt : i < qStart := by
    have := hRel.hqStart_le
    omega
  have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
  have hnoEarly₁ : (!im₁.bobAccepted && kgModInstIkACorrupted ds₁ bi₁) = false := by
    rw [hI.hbobAcc_im, hopA3Rel_ikACorr_eq hRel hI]
    exact hnoEarly
  have hnilR := (rhs_bobRecv_nil_a3 (qep :=
    qep) P_a3 run₀ realPEParams decT encT b ds₂ kst₂ i bi₂ im₂ gs₂ hclean hbi₂ him₂ hgs₂ hnoEarly).1
  have hL_run : ∀ (c' : Bytes) (_ : (bhPartneredInnerBytes im₁.bobAccepted bi₁.regIdA bi₁.hdr c').isNone = false),
      let gsIn₁ := bhAlignTransForBob im₁.bobAccepted bi₁.regIdA bi₁.hdr c' gs₁
      (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
        .inl (.inl (.inr (.B, c')))⟩)).run ds₁).run kst₁).run =
        ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
          (gs₁.st .A) (gs₁.st .B)))
            (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c')).run gsIn₁).run >>= fun ((r, gsOut), w) =>
          let gs' := match r with
            | some (.accepted _ _ _) =>
                match gsIn₁.inTransit .A c' with
                | some rMatched => { gsOut with trans := gs₁.trans.filter (fun rec => rec.pos != rMatched.pos) }
                | none => { gsOut with trans := gs₁.trans }
            | _ => { gsOut with trans := gs₁.trans }
          pure (((r, { ds₁ with
            insts := ds₁.insts.set i { bi₁ with gs := some gs' }
            instMeta := ds₁.instMeta.set i (kgModMetaAfterSM (PQC := BitVec 512) ds₁ bi₁ im₁ (.inl (.inl (.inr (.B, c')))) r) }), kst₁), w) := by
    intro c' hpart
    change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inr (.B,
      c')))⟩).run ds₁).run kst₁).run = _
    unfold kgModDrvSM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM, hpart, kgModRunStdSM,
      StateT.run_lift, StateT.run_set, StateT.run_pure, kgWriterT_run_bind, map_eq_bind_pure_comp,
      Function.comp_def, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]
    congr 1
    funext ⟨⟨r, gsOut⟩, w⟩
    cases r with | none => rfl | some rr => cases rr <;> rfl
  have hR_cli : ∀ (c' : Bytes) (_ : (bhPartneredInnerBytes im₂.bobAccepted bi₂.meA.regId bi₂.hdr c').isNone = false),
      let gsIn₂ := bhAlignTransForBob im₂.bobAccepted bi₂.meA.regId bi₂.hdr c' gs₂
      (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
          (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩)).run ds₂).run kst₂).run =
        ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged
          (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
            (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
            (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c')).run gsIn₂).run >>= fun ((r,
              gsOut), w) =>
          let gs' := match r with
            | some (.accepted _ _ _) =>
                match gsIn₂.inTransit .A c' with
                | some rMatched => { gsOut with trans := gs₂.trans.filter (fun rec => rec.pos != rMatched.pos) }
                | none => { gsOut with trans := gs₂.trans }
            | _ => { gsOut with trans := gs₂.trans }
          pure (((r, { ds₂ with
            bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gs' }
            instMeta := ds₂.instMeta.set i (CryptoVerification.E2E.bhMetaAfterSM (PQC := BitVec 512) ds₂ bi₂ im₂ (.inl (.inl (.inr (.B, c')))) r) }), kst₂), w) := by
    intro c' hpart
    change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
      CoinLogM) bhNoExtWithSpqr)
      ⟨i, .inl (.inl (.inr (.B, c')))⟩).run ds₂).run kst₂).run = _
    unfold cliDrvSMCoinLogged
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs₂, cliStepLocalSMCoinLogged, hpart,
        cliRunStdSMCoinLogged,
      StateT.run_lift, StateT.run_set, StateT.run_pure, kgWriterT_run_bind, map_eq_bind_pure_comp,
      Function.comp_def, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]
    congr 1
    funext ⟨⟨r, gsOut⟩, w⟩
    cases r with | none => rfl | some rr => cases rr <;> rfl
  have hL_none_of_inTr : ∀ (hpart : (bhPartneredInnerBytes im₁.bobAccepted bi₁.regIdA bi₁.hdr c).isNone = false)
      (hit : (bhAlignTransForBob im₁.bobAccepted bi₁.regIdA bi₁.hdr c gs₁).inTransit .A c = none),
      (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
        .inl (.inl (.inr (.B, c)))⟩)).run ds₁).run kst₁).run =
        pure (((none, ds₁), kst₁), []) := by
    intro hpart hit
    have hprops := bhAlignTransForBob_props_a3 im₁.bobAccepted bi₁.regIdA bi₁.hdr c gs₁
    rw [hL_run c hpart]
    dsimp only
    rw [deliverRM_run_a3 _ _ (fun _ _ _ => rfl), hprops.1]
    by_cases hwin : gs₁.win = true
    · simp only [hwin, ↓reduceIte, pure_bind, hprops.2.2.2.1, kgModMetaAfterSM,
        CryptoVerification.E2E.bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true]
      exact congrArg (fun d => (pure (((none, d), kst₁),
        []) : ProbComp _)) (ds₁_set_same_a3 ds₁ i bi₁ im₁ gs₁ hbi₁ him₁ hgs₁)
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Party.other]
      rw [hit]
      dsimp only
      simp only [pure_bind, hprops.2.2.2.1, kgModMetaAfterSM, CryptoVerification.E2E.bhIsBobAcceptSMResp,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun d => (pure (((none, d), kst₁),
        []) : ProbComp _)) (ds₁_set_same_a3 ds₁ i bi₁ im₁ gs₁ hbi₁ him₁ hgs₁)
  have hpost_step : ∀ (c₂ inner : Bytes) (hba : im₂.bobAccepted = true)
      (hp₁_t : bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c = some inner)
      (hp₂_t : bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c₂ = some inner)
      (hc₁_in : CryptoVerification.E2E.bhWireInnerBytes c = some inner)
      (hc₂_in : CryptoVerification.E2E.bhWireInnerBytes c₂ = some inner)
      (hR_eq : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inl (.inr (.B,
        c)))⟩)).run (σ, ds₂)).run kst₂).run =
        (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
          (.inr ⟨i, .inl (.inl (.inr (.B, c₂)))⟩)).run ds₂).run kst₂).run >>= fun (((r, ds₂'), kst₂'),
            w) => pure (((r, (σ, ds₂')), kst₂'), w))
      (hrcv_all : inner.length ≤ 1_002_030 → ∀ rc,
        (kgModReceive X_a3 realPEParams ℓ wm.randRegIdA wm.hdr1 (gs₁.st .B) c rc = none ∧
         CryptoVerification.E2E.cliPqReceive run₀ realPEParams ℓ bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
           (gs₂.st .B) c₂ rc = none) ∨
        (∃ s₁' s₂' t idx pt,
          kgModReceive X_a3 realPEParams ℓ wm.randRegIdA wm.hdr1 (gs₁.st .B) c rc = some (s₁', t, idx, pt) ∧
          CryptoVerification.E2E.cliPqReceive run₀ realPEParams ℓ bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
            (gs₂.st .B) c₂ rc = some (s₂', t, idx, pt) ∧
          PartyInvB bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm true s₁' s₂')),
      ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
        .inl (.inl (.inr (.B, c)))⟩)).run ds₁).run kst₁).run >>=
        fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
      ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inl (.inr (.B,
        c)))⟩)).run (σ, ds₂)).run kst₂).run >>=
        fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
    intro c₂ inner hba hp₁_t hp₂_t hc₁_in hc₂_in hR_eq hrcv_all
    have hba₁ : im₁.bobAccepted = true := hI.hbobAcc_im.trans hba
    have hwm_eq : { wm with bobRemoteRegId := wm.bobRemoteRegId, bobAcc := true } = wm := by
      have : wm.bobAcc = true := hwm_acc.trans hba
      cases wm
      simp_all
    have hp₁ := bhAlignTransForBob_props_a3 im₁.bobAccepted bi₁.regIdA bi₁.hdr c gs₁
    have hp₂ := bhAlignTransForBob_props_a3 im₂.bobAccepted bi₂.meA.regId bi₂.hdr c₂ gs₂
    rw [hR_eq, hR_cli c₂ (by rw [hba, hp₂_t]; rfl), hL_run c (by rw [hba₁, hp₁_t]; rfl)]
    dsimp only
    rw [deliverRM_run_a3 _ _ (fun _ _ _ => rfl), deliverRM_run_a3 _ _ (fun _ _ _ => rfl)]
    simp only [bind_assoc, pure_bind, hp₁.1, hp₂.1, hp₁.2.1, hp₂.2.1, hp₁.2.2.1, hp₂.2.2.1, hGs.hwin]
    by_cases hwin : gs₂.win = true
    · simp only [hwin, ↓reduceIte, pure_bind]
      rw [hp₁.2.2.2.1, hp₂.2.2.2.1]
      simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM, hba₁, hba, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact hcont none _ _ _ _ _ []
        (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
        (instRel_with_gs_same hI hGs hwm_acc))
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
      unfold CryptoGames.SM.GameState.inTransit
      dsimp only [Party.other]
      have hal1 : (bhAlignTransForBob im₁.bobAccepted bi₁.regIdA bi₁.hdr c gs₁).trans =
        CryptoVerification.E2E.bhAlignTransList inner c gs₁.trans := by
        unfold bhAlignTransForBob
        rw [hba₁]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp₁_t]
      have hal2 : (bhAlignTransForBob im₂.bobAccepted bi₂.meA.regId bi₂.hdr c₂ gs₂).trans =
        CryptoVerification.E2E.bhAlignTransList inner c₂ gs₂.trans := by
        unfold bhAlignTransForBob
        rw [hba]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp₂_t]
      rw [hal1, hal2]
      rcases list_forall2_find_aligned_a3 hGs.htrans inner c c₂ hc₁_in hc₂_in with ⟨hn1,
        hn2⟩ | ⟨r₁, r₂, hs1, hs2, hpos, _, _, _, hlen_in⟩
      · rw [hn1, hn2]
        simp only [pure_bind]
        rw [hp₁.2.2.2.1, hp₂.2.2.2.1]
        simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM, hba₁, hba, Bool.not_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hcont none _ _ _ _ _ []
          (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
          (instRel_with_gs_same hI hGs hwm_acc))
      · rw [hs1, hs2]
        simp only [bind_assoc]
        congr 1
        funext rc
        dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme]
        rcases hrcv_all hlen_in rc with ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hB'⟩
        · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
          rw [hr1, hr2]
          simp only [pure_bind]
          rw [hp₁.2.2.2.1, hp₂.2.2.2.1]
          simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM, hba₁, hba, Bool.not_true,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hcont (some .rejected) _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
            (instRel_with_gs_same hI hGs hwm_acc))
        · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
          rw [hr1, hr2]
          simp only [pure_bind, hGs.hchall, hpos]
          rw [hp₁.2.2.2.2, hp₂.2.2.2.2]
          simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM, hba₁, hba, Bool.not_true,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hGs_acc :=
            instGsRel_accept_B_withTrans hGs (regB := wm.bobRemoteRegId) (by rw [hwm_eq]; exact hB') r₂.pos
            (by rw [hwm_eq]; exact list_forall2_filter_pos_a3 hGs.htrans (fun p => p != r₂.pos))
          rw [hwm_eq] at hGs_acc
          exact hcont _ _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁ { bi₂ with gs := some _ } im₂ hwm
            (instRel_with_gs_same hI (hba ▸ hGs_acc) hwm_acc))
  cases hdec : bhDecodePreKeyMsgE c with
  | none =>
      have hp_eq : bhPartneredInnerBytes im₁.bobAccepted bi₁.regIdA bi₁.hdr c =
        bhPartneredInnerBytes im₂.bobAccepted bi₂.meA.regId bi₂.hdr c := by
        unfold bhPartneredInnerBytes
        rw [hI.hbobAcc_im, hdec]
      cases hp : bhPartneredInnerBytes im₂.bobAccepted bi₂.meA.regId bi₂.hdr c with
      | none =>
          have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
              (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
            change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inr (.B,
              c)))⟩).run ds₁).run kst₁).run = _
            unfold kgModDrvSM
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte,
              hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM, hp_eq, hp,
                Option.isNone_none, StateT.run_pure, kgWriterT_run_pure]
          have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
              (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)),
                kst₂), []) := by
            rw [rhsFusedImpl_run_a3]
            unfold wkgHandle wkgWithInst
            simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_get,
              pure_bind, hwm, hdec, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
            have hcli :
              (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
                (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
              change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
                CoinLogM) bhNoExtWithSpqr)
                ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds₂).run kst₂).run = _
              unfold cliDrvSMCoinLogged
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte,
                hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs₂, cliStepLocalSMCoinLogged, hp,
                  Option.isNone_none, StateT.run_pure, kgWriterT_run_pure]
            rw [hcli]
            simp [StateT.run_pure]
          rw [hL, hR]
          simp only [pure_bind]
          exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
      | some inner =>
          have hba : im₂.bobAccepted = true := by
            cases h : im₂.bobAccepted
            · unfold bhPartneredInnerBytes at hp
              rw [h, hdec] at hp
              simp at hp
            · rfl
          have hc_in := bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp
          exact hpost_step c inner hba (by rw [← hI.hbobAcc_im.trans hba, hp_eq, hp]) (by rw [← hba, hp]) hc_in hc_in
            (by rw [rhsFusedImpl_run_a3]; unfold wkgHandle wkgWithInst
                simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
                  pure_bind, hwm, hdec, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3, bind_assoc]
                congr 1; funext ⟨⟨⟨r, ds₂'⟩, kst₂'⟩, w⟩; simp [StateT.run_pure])
            (fun _ rc => kgModReceive_a3_B_postAccept_whisper hSpec hI.hhdr1 (hba ▸ hGs.hB) c hdec rc)
  | some m =>
      have hp1_eq : bhPartneredInnerBytes im₁.bobAccepted bi₁.regIdA bi₁.hdr c =
          bhPartneredInnerBytes wm.bobAcc wm.randRegIdA wm.hdr1 c := by
        rw [hI.hbobAcc_im, ← hwm_acc, hI.hregA, hI.hhdr, hI.hhdr1]
      cases hp : bhPartneredInnerBytes wm.bobAcc wm.randRegIdA wm.hdr1 c with
      | none =>
          have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
              (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
            change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inl (.inr (.B,
              c)))⟩).run ds₁).run kst₁).run = _
            unfold kgModDrvSM
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte,
              hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM, hp1_eq, hp,
                Option.isNone_none, StateT.run_pure, kgWriterT_run_pure]
          have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
              (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)),
                kst₂), []) := by
            rw [rhsFusedImpl_run_a3]
            unfold wkgHandle wkgWithInst
            simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_get,
              pure_bind, hwm, hdec, hp, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3,
                hnilR]; simp [StateT.run_pure]
          rw [hL, hR]
          simp only [pure_bind]
          exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
      | some inner =>
          have hc_in := bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp
          by_cases hemp : inner.isEmpty = true
          · have hinv :=
              list_forall2_find_invalid_inner_none_a3 hGs.htrans inner c hc_in (Or.inl (List.isEmpty_iff.mp hemp))
            have hL_none := hL_none_of_inTr (by rw [hp1_eq, hp]; rfl) (by
              unfold bhAlignTransForBob CryptoGames.SM.GameState.inTransit
              cases hba : im₁.bobAccepted with
              | false => exact hinv.1
              | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [show bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c = some inner by rw [← hba, hp1_eq, hp]]; exact hinv.2)
            have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)),
                  kst₂), []) := by
              rw [rhsFusedImpl_run_a3]
              unfold wkgHandle wkgWithInst
              simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_get,
                pure_bind, hwm, hdec, hp, hemp, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3,
                  hnilR]; simp [StateT.run_pure]
            rw [hL_none, hR]
            simp only [pure_bind]
            exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
          · have hemp_f : inner.isEmpty = false := Bool.eq_false_iff.mpr hemp
            cases hba : im₂.bobAccepted with
            | false =>
                have hba₁ : im₁.bobAccepted = false := hI.hbobAcc_im.trans hba
                have hba_w : wm.bobAcc = false := hwm_acc.trans hba
                have hne_ik : CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂ = false := by
                  rw [hba] at hnoEarly
                  simpa using hnoEarly
                have hne_ik₁ : kgModInstIkACorrupted ds₁ bi₁ = false := by
                  rw [hopA3Rel_ikACorr_eq hRel hI]
                  exact hne_ik
                rw [hba_w] at hp
                unfold bhPartneredInnerBytes at hp
                rw [hdec] at hp
                simp only [Bool.not_false, ↓reduceIte] at hp
                have hc_eq_m : c =
                  CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m.inner).bytes ∧
                  m.inner = inner := by
                  split_ifs at hp with heq
                  exact ⟨beq_iff_eq.mp heq, Option.some.inj hp⟩
                have hc₁_eq : c =
                  CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes :=
                  hc_eq_m.2 ▸ hc_eq_m.1
                have hm_reg : m.regId = wm.randRegIdA := by
                  rw [hc₁_eq, bhDecodePreKeyMsgE_wirePrekey_kg] at hdec
                  exact congrArg CryptoVerification.E2E.PreKeyMessageFields.regId (Option.some.inj hdec).symm
                set c₀ := CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes
                have hp₀ : bhPartneredInnerBytes false bi₂.meA.regId bi₂.hdr c₀ = some inner := by
                  unfold bhPartneredInnerBytes
                  rw [show bhDecodePreKeyMsgE c₀ =
                    some (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner) from bhDecodePreKeyMsgE_wirePrekey_kg _]
                  simp [c₀, hI.horigRegA, hI.hhdr0, bhExpectedPreKeyMsg]
                have hp_w : bhPartneredInnerBytes false wm.randRegIdA wm.hdr1 c = some inner := by
                  unfold bhPartneredInnerBytes
                  rw [hdec, hc₁_eq]
                  simp [hc_eq_m.2]
                have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                    (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run (σ, ds₂)).run kst₂).run =
                  (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
                    some b)
                    (.inr ⟨i, .inl (.inl (.inr (.B, c₀)))⟩)).run ds₂).run kst₂).run >>= fun (((optRr, ds₂'),
                      kst₂'), w) =>
                    let σ' := match optRr with
                      | some (.accepted _ _ _) =>
                        { σ with insts := fun j => if j =
                          i then some { wm with bobRemoteRegId := m.regId, bobAcc := true } else σ.insts j }
                      | _ => σ
                    pure (((optRr, (σ', ds₂')), kst₂'), w) := by
                  rw [rhsFusedImpl_run_a3]
                  unfold wkgHandle wkgWithInst
                  simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                    StateT.run_get,
                    pure_bind, hwm, hdec, hba_w, hp_w, hemp_f, Bool.not_false, StateT.run_lift, bind_assoc,
                      rhs_sim_bind_a3, rhs_sim_query_a3]
                  apply congrArg (Bind.bind _)
                  funext ⟨⟨⟨optRr, ds₂'⟩, kst₂'⟩, w⟩
                  cases optRr with
                  | none => simp [StateT.run_pure]
                  | some rr => cases rr <;> simp [StateT.run_set, StateT.run_pure]
                have hp₁ := bhAlignTransForBob_props_a3 im₁.bobAccepted bi₁.regIdA bi₁.hdr c gs₁
                have hp₂ := bhAlignTransForBob_props_a3 im₂.bobAccepted bi₂.meA.regId bi₂.hdr c₀ gs₂
                rw [hR, hR_cli c₀ (by rw [hba, hp₀]; rfl), hL_run c (by rw [hp1_eq, hba_w, hp_w]; rfl)]
                dsimp only
                rw [deliverRM_run_a3 _ _ (fun _ _ _ => rfl), deliverRM_run_a3 _ _ (fun _ _ _ => rfl)]
                simp only [bind_assoc, pure_bind, hp₁.1, hp₂.1, hp₁.2.1, hp₂.2.1, hp₁.2.2.1, hp₂.2.2.1, hGs.hwin]
                by_cases hwin : gs₂.win = true
                · simp only [hwin, ↓reduceIte, pure_bind]
                  rw [hp₁.2.2.2.1, hp₂.2.2.2.1]
                  simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM,
                    CryptoVerification.E2E.bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  exact hcont none _ _ _ _ _ []
                    (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
                    { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
                · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
                  unfold CryptoGames.SM.GameState.inTransit
                  dsimp only [Party.other]
                  rw [show (bhAlignTransForBob im₁.bobAccepted bi₁.regIdA bi₁.hdr c gs₁).trans = gs₁.trans by unfold bhAlignTransForBob; rw [hba₁]; rfl,
                    show (bhAlignTransForBob im₂.bobAccepted bi₂.meA.regId bi₂.hdr c₀ gs₂).trans = gs₂.trans by unfold bhAlignTransForBob; rw [hba]; rfl]
                  rcases list_forall2_find_preAccept_a3 hGs.htrans inner with ⟨hn1,
                    hn2⟩ | ⟨r₁, r₂, hs1, hs2, hpos, _, _, _, hlen_in⟩
                  · rw [show gs₁.trans.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none by rw [hc₁_eq]; exact hn1, hn2]
                    simp only [pure_bind]
                    rw [hp₁.2.2.2.1, hp₂.2.2.2.1]
                    simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM,
                      CryptoVerification.E2E.bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    exact hcont none _ _ _ _ _ []
                      (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
                      { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
                  · rw [show gs₁.trans.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = some r₁ by rw [hc₁_eq]; exact hs1, hs2]
                    simp only [bind_assoc]
                    congr 1
                    funext rc
                    have hrcv :=
                      kgModReceive_a3_B_preAccept hSpec hI.horigRegA hI.hhdr0 hI.hhdr1 hI.hspk0 hI.hpq0
                      hI.hkeysSpk0 hI.hkeysKpk0 hI.hopkMatch hI.hopkLt
                      (hba ▸ hGs.hB) inner hlen_in rc
                    dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme] at hrcv ⊢
                    rcases hrcv with ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hB'⟩
                    · rw [show kgModReceive X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr (gs₁.st .B) c rc = none by rw [hc₁_eq, hI.hregA, hI.hhdr, ← hI.hhdr1]; exact hr1, hr2]
                      simp only [pure_bind]
                      rw [hp₁.2.2.2.1, hp₂.2.2.2.1]
                      simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM,
                        CryptoVerification.E2E.bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      exact hcont (some .rejected) _ _ _ _ _ []
                        (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
                        { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
                    · rw [show kgModReceive X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr (gs₁.st .B) c rc = some (s₁', t, idx, pt) by rw [hc₁_eq, hI.hregA, hI.hhdr, ← hI.hhdr1]; exact hr1, hr2]
                      simp only [pure_bind, hGs.hchall, hpos]
                      rw [hp₁.2.2.2.2, hp₂.2.2.2.2]
                      simp only [kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM,
                        CryptoVerification.E2E.bhIsBobAcceptSMResp, hba₁, hba, Bool.not_false, Bool.and_self,
                          ↓reduceIte, hne_ik₁, hne_ik]
                      rw [hm_reg]
                      exact hcont _ _ _ _ _ _ []
                        (hopA3Rel_update_inst hRel i hi { bi₁ with gs := some _ }
                        { im₁ with bobAccepted := true, ikACorrAtAccept := false }
                        { bi₂ with gs := some _ }
                        { im₂ with bobAccepted := true, ikACorrAtAccept := false }
                          { wm with bobRemoteRegId := wm.randRegIdA, bobAcc := true }
                        (instRel_with_gs_bobAccept hI (instGsRel_accept_B_withTrans hGs hB' r₂.pos
                          (list_forall2_filter_pos_a3 hGs.htrans (fun p => p != r₂.pos)))))
            | true =>
                have hba₁ : im₁.bobAccepted = true := hI.hbobAcc_im.trans hba
                have hba_w : wm.bobAcc = true := hwm_acc.trans hba
                by_cases hpk_in : (bhDecodePreKeyMsgE inner).isSome = true
                · obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hpk_in
                  have hinv := list_forall2_find_invalid_inner_none_a3 hGs.htrans inner c hc_in
                    (Or.inr (by rw [(bhDecodePreKeyMsgE_eq_some_imp_kg hm').1]; rfl))
                  have hL_none := hL_none_of_inTr (by rw [hp1_eq, hp]; rfl) (by
                    unfold bhAlignTransForBob CryptoGames.SM.GameState.inTransit
                    rw [hba₁]
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, show bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c = some inner by rw [← hba₁, hp1_eq, hp]]; exact hinv.2)
                  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                      (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ,
                        ds₂)), kst₂), []) := by
                    rw [rhsFusedImpl_run_a3]
                    unfold wkgHandle wkgWithInst
                    simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                      StateT.run_get,
                      pure_bind, hwm, hdec, hba_w, show bhPartneredInnerBytes true wm.randRegIdA wm.hdr1 c =
                        some inner from hba_w ▸ hp,
                      hemp_f, hpk_in, StateT.run_lift, bind_assoc, rhs_sim_bind_a3, rhs_sim_query_a3, hnilR,
                        StateT.run_pure, rhs_sim_pure_a3, List.nil_append]
                  rw [hL_none, hR]
                  simp only [pure_bind]
                  exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
                · have hpk_f : (bhDecodePreKeyMsgE inner).isSome = false := Bool.eq_false_iff.mpr hpk_in
                  have hp_m : bhHdrOfPreKeyMsg m = wm.hdr1 ∧ m.inner = inner := by
                    rw [hba_w] at hp
                    unfold bhPartneredInnerBytes at hp
                    rw [hdec] at hp
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                    split_ifs at hp with heq
                    exact ⟨beq_iff_eq.mp heq, Option.some.inj hp⟩
                  set c₂ := CryptoVerification.E2E.wireWhisper :: inner
                  have hp₂_t := bhPartneredInnerBytes_wireWhisper_a3 bi₂.meA.regId bi₂.hdr inner
                  have hp_t_w : bhPartneredInnerBytes true wm.randRegIdA wm.hdr1 c = some inner := hba_w ▸ hp
                  exact hpost_step c₂ inner hba (by rw [← hba₁, hp1_eq, hp]) hp₂_t hc_in
                    (bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp₂_t)
                    (by rw [rhsFusedImpl_run_a3]; unfold wkgHandle wkgWithInst
                        simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
                          pure_bind, hwm, hdec, hba_w, hp_t_w, hemp_f, hpk_f, Bool.false_eq_true, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3, bind_assoc]
                        congr 1; funext ⟨⟨⟨r, ds₂'⟩, kst₂'⟩, w⟩; simp [StateT.run_pure])
                    (fun hlen_in rc => by
                      have hc_le : c.length ≤ m.inner.length + 1717 := by
                        rw [(bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1]
                        exact preKeyMsgFields_wire_len_le_a3 m (by rw [hp_m.2]; omega)
                      have hcap_val : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
                      rw [show c₂ = CryptoVerification.E2E.wireWhisper :: m.inner by rw [hp_m.2]]
                      exact kgModReceive_a3_B_postAccept_prekey hSpec hI.hhdr1 (hba ▸ hGs.hB) c m hdec hp_m.1
                        (by rw [hp_m.2] at hc_le; omega) (by unfold CryptoVerification.E2E.shortCiphertext; simp; rw [hp_m.2] at hc_le; omega)
                        (by rw [hp_m.2]; omega) rc)

private theorem hopA3_sm_inject_B (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (hnoEarly : (!im₂.bobAccepted && CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂) = false) (c : Bytes)
    (cont₁ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (cont₂ : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → WkgState S × ModelDriverState S ℓ →
      SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i, .inl (.inr (.B,
      c))⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  have hi_lt : i < qStart := by
    have := hRel.hqStart_le
    omega
  have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
  have hnoEarly₁ : (!im₁.bobAccepted && kgModInstIkACorrupted ds₁ bi₁) = false := by
    rw [hI.hbobAcc_im, hopA3Rel_ikACorr_eq hRel hI]
    exact hnoEarly
  have hnilR := (rhs_bobRecv_nil_a3 (qep :=
    qep) P_a3 run₀ realPEParams decT encT b ds₂ kst₂ i bi₂ im₂ gs₂ hclean hbi₂ him₂ hgs₂ hnoEarly).2
  by_cases hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob im₂.bobAccepted bi₂.hdr c = true
  · have hdec := CryptoVerification.E2E.bhMalformedPreKeyForBob_imp_decode_none hmal
    have hmal₁ : CryptoVerification.E2E.bhMalformedPreKeyForBob im₁.bobAccepted bi₁.hdr c = true := by
      rw [hI.hbobAcc_im, hI.hhdr]; exact hmal
    have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
        (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₁).run kst₁).run =
        ((CryptoVerification.E2E.injectRM
            (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr (gs₁.st .A) (gs₁.st .B)))
            (2 + 1) qep (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c)).run gs₁).run >>=
          fun ((r, gsOut), w) =>
            pure (((match r with | some .rejected => none | _ => r,
              { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut },
                         instMeta := ds₁.instMeta.set i
                           (kgModMetaAfterSM (PQC := BitVec 512) ds₁ bi₁ im₁ (.inl (.inr (.B, c))) r) }), kst₁), w) := by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B, c))⟩).run ds₁).run kst₁).run = _
      unfold kgModDrvSM
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁,
        kgModStepLocalSM, hmal₁, kgModRunStdSM, StateT.run_lift, StateT.run_set, StateT.run_pure,
        kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure,
        List.append_nil, bind_assoc]
      rfl
    have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
        (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run =
        ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged
            (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
              (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
            (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c)).run gs₂).run >>=
          fun ((r, gsOut), w) =>
            pure (((match r with | some .rejected => none | _ => r,
              (σ, { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut },
                             instMeta := ds₂.instMeta.set i
                               (CryptoVerification.E2E.bhMetaAfterSM (PQC := BitVec 512) ds₂ bi₂ im₂ (.inl (.inr (.B, c))) r) })), kst₂), w) := by
      rw [rhsFusedImpl_run_a3]; unfold wkgHandle wkgWithInst
      simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, pure_bind, hwm, hdec, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3,
        bind_assoc]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
          (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₂).run kst₂).run =
          ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged
              (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
                (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
              (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c)).run gs₂).run >>=
            fun ((r, gsOut), w) =>
              pure (((match r with | some .rejected => none | _ => r,
                { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut },
                           instMeta := ds₂.instMeta.set i
                             (CryptoVerification.E2E.bhMetaAfterSM (PQC := BitVec 512) ds₂ bi₂ im₂ (.inl (.inr (.B, c))) r) }), kst₂), w) := by
        change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT
          (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr)
          ⟨i, .inl (.inr (.B, c))⟩).run ds₂).run kst₂).run = _
        unfold cliDrvSMCoinLogged
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs₂,
          cliStepLocalSMCoinLogged, hmal, cliRunStdSMCoinLogged, StateT.run_lift, StateT.run_set,
          StateT.run_pure, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def,
          kgWriterT_run_pure, List.append_nil, bind_assoc]
        rfl
      rw [hcli]; simp only [bind_assoc, pure_bind]
      congr 1; funext ⟨⟨r, gsOut⟩, w⟩
      simp [StateT.run_pure]
    obtain ⟨hit1, hit2⟩ := inTransit_A_none_of_malformed_a3 hGs.htrans hmal
    have hinT1 : gs₁.inTransit Party.B.other c = none := hit1
    have hinT2 : gs₂.inTransit Party.B.other c = none := hit2
    have hinj_eq : (kgModConfigSpkS (Msg := Plain ℓ) decT encT).injOK c =
        (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c := rfl
    rw [hL, hR, injectRM_run_a3, injectRM_run_a3, hGs.hwin, hinT1, hinT2, instGsRel_safeInj hGs, hinj_eq]
    by_cases hskip : (gs₂.win || (none : Option (CryptoGames.SM.Record (Plain ℓ) Bytes)).isSome ||
        !gs₂.safeInj (2 + 1) ||
        !(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c) = true
    · simp only [hskip, ↓reduceIte, pure_bind, kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM,
        CryptoVerification.E2E.bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true]
      exact hcont none _ _ _ _ _ [] (hopA3Rel_update_inst_sameWkg hRel i hi
        { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
        (instRel_with_gs_same hI hGs hwm_acc))
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      congr 1; funext rc
      obtain ⟨hr1, hr2⟩ := kgModReceive_a3_B_malformed hSpec hI.hhdr1 hGs.hB c hmal rc
      dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme]
      rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
      rw [hr1, hr2]
      simp only [pure_bind, kgModMetaAfterSM, CryptoVerification.E2E.bhMetaAfterSM,
        CryptoVerification.E2E.bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hcont none _ _ _ _ _ [] (hopA3Rel_update_inst_sameWkg hRel i hi
        { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
        (instRel_with_gs_same hI hGs hwm_acc))
  have hmal_f : CryptoVerification.E2E.bhMalformedPreKeyForBob im₂.bobAccepted bi₂.hdr c = false :=
    Bool.eq_false_iff.mpr hmal
  have hmal₁_f : CryptoVerification.E2E.bhMalformedPreKeyForBob im₁.bobAccepted bi₁.hdr c = false := by
    rw [hI.hbobAcc_im, hI.hhdr]; exact hmal_f
  cases hba : im₂.bobAccepted with
  | false =>
      have hba₁ : im₁.bobAccepted = false := hI.hbobAcc_im.trans hba
      have hba_w : wm.bobAcc = false := hwm_acc.trans hba
      rw [hba] at hmal_f
      rw [hba₁] at hmal₁_f
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
          (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
        change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B, c))⟩).run ds₁).run kst₁).run = _
        unfold kgModDrvSM
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM]
        simp [hba₁, hmal₁_f, StateT.run_pure]
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
          (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)), kst₂), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle wkgWithInst
        simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, pure_bind, hwm]
        cases hdec : bhDecodePreKeyMsgE c with
        | some m => simp [hba_w, StateT.run_lift, hnilR]
        | none =>
            simp only [StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
            have hcli :
              (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
                (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
              change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
                CoinLogM) bhNoExtWithSpqr)
                ⟨i, .inl (.inr (.B, c))⟩).run ds₂).run kst₂).run = _
              unfold cliDrvSMCoinLogged
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte,
                hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs₂, cliStepLocalSMCoinLogged]
              simp [hba, hmal_f, StateT.run_pure]
            rw [hcli]
            simp [StateT.run_pure]
      rw [hL, hR]
      simp only [pure_bind]
      exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
  | true =>
      have hba₁ : im₁.bobAccepted = true := hI.hbobAcc_im.trans hba
      have hba_w : wm.bobAcc = true := hwm_acc.trans hba
      rw [hba] at hmal_f
      rw [hba₁] at hmal₁_f
      have hwm_eq : { wm with bobRemoteRegId := wm.bobRemoteRegId, bobAcc := true } = wm := by
        cases wm
        simp_all
      have hL_run : ∀ (c' : Bytes)
          (hmal' : CryptoVerification.E2E.bhMalformedPreKeyForBob true bi₁.hdr c' = false)
          (_ : ((bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c').isNone || bhPartneredInTransitA true bi₁.regIdA
            bi₁.hdr c' gs₁) = false),
          (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
            .inl (.inr (.B, c'))⟩)).run ds₁).run kst₁).run =
            ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
              (gs₁.st .A) (gs₁.st .B)))
                (2 + 1) qep (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c')).run gs₁).run >>= fun ((r,
                  gsOut), w) =>
              pure (((r,
                { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }), kst₁), w) := by
        intro c' hmal' hskip
        change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B, c'))⟩).run ds₁).run kst₁).run = _
        unfold kgModDrvSM
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hgs₁, kgModStepLocalSM, hba₁, hmal', hskip, kgModRunStdSM,
          StateT.run_lift, StateT.run_set, StateT.run_pure, kgModMetaAfterSM, Bool.false_and, kgWriterT_run_bind,
          map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]; rfl
      have hR_cli : ∀ (c' : Bytes)
          (hmal' : CryptoVerification.E2E.bhMalformedPreKeyForBob true bi₂.hdr c' = false)
          (_ : ((bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c').isNone || bhPartneredInTransitA true
            bi₂.meA.regId bi₂.hdr c' gs₂) = false),
          (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
              (.inr ⟨i, .inl (.inr (.B, c'))⟩)).run ds₂).run kst₂).run =
            ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged
              (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
                (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
                (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.B,
                  c')).run gs₂).run >>= fun ((r, gsOut), w) =>
              pure (((r,
                { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }), kst₂), w) := by
        intro c' hmal' hskip
        change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
          CoinLogM) bhNoExtWithSpqr)
          ⟨i, .inl (.inr (.B, c'))⟩).run ds₂).run kst₂).run = _
        unfold cliDrvSMCoinLogged
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hgs₂, cliStepLocalSMCoinLogged, hba, hmal', hskip,
          cliRunStdSMCoinLogged, StateT.run_lift, StateT.run_set, StateT.run_pure, CryptoVerification.E2E.bhMetaAfterSM,
          Bool.false_and, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure,
            List.append_nil, bind_assoc, pure_bind]; rfl
      have hstep_core : ∀ (c₁ c₂ inner : Bytes)
          (hc₁_in : CryptoVerification.E2E.bhWireInnerBytes c₁ = some inner)
          (hc₂_in : CryptoVerification.E2E.bhWireInnerBytes c₂ = some inner)
          (hnot1 : gs₁.trans.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct ==
            some inner) = false)
          (hnot2 : gs₂.trans.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct ==
            some inner) = false)
          (hinj : CryptoVerification.E2E.bhInjOK decT encT c₁ = CryptoVerification.E2E.bhInjOK decT encT c₂)
          (hrcv_all : ∀ rc,
            (kgModReceive X_a3 realPEParams ℓ wm.randRegIdA wm.hdr1 (gs₁.st .B) c₁ rc = none ∧
             CryptoVerification.E2E.cliPqReceive run₀ realPEParams ℓ bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
               (gs₂.st .B) c₂ rc = none) ∨
            (∃ s₁' s₂' t idx pt,
              kgModReceive X_a3 realPEParams ℓ wm.randRegIdA wm.hdr1 (gs₁.st .B) c₁ rc = some (s₁', t, idx, pt) ∧
              CryptoVerification.E2E.cliPqReceive run₀ realPEParams ℓ bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂)
                (gs₂.st .B) c₂ rc = some (s₂', t, idx, pt) ∧
              PartyInvB bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm true s₁' s₂')),
          (((CryptoVerification.E2E.injectRM (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ bi₁.regIdA bi₁.hdr
            (gs₁.st .A) (gs₁.st .B)))
              (2 + 1) qep (kgModConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c₁)).run gs₁).run >>=
            fun ((r, gsOut),
              w) => cont₁ r
              { ds₁ with insts := ds₁.insts.set i { bi₁ with gs := some gsOut }, instMeta := ds₁.instMeta.set i im₁ }
              kst₁ w) =
          (((CryptoVerification.E2E.injectRM (smSchemeCoinLogged
            (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi₂
              (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) bi₂.stA0 bi₂.stB0))
              (2 + 1) qep (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT) (.B, c₂)).run gs₂).run >>=
            fun ((r, gsOut), w) => cont₂ r (σ,
              { ds₂ with bhInsts := ds₂.bhInsts.set i { bi₂ with gs := some gsOut }, instMeta := ds₂.instMeta.set i im₂ }) kst₂ w) := by
        intro c₁ c₂ inner hc₁_in hc₂_in hnot1 hnot2 hinj hrcv_all
        rw [injectRM_run_a3, injectRM_run_a3, hGs.hwin]
        dsimp only [Party.other]
        have hit1 : (gs₁.inTransit .A c₁).isSome = false := by
          rw [inTransit_A_none_of_not_any_inner_a3 gs₁ c₁ inner hc₁_in hnot1]
          rfl
        have hit2 : (gs₂.inTransit .A c₂).isSome = false := by
          rw [inTransit_A_none_of_not_any_inner_a3 gs₂ c₂ inner hc₂_in hnot2]
          rfl
        simp only [hit1, hit2, instGsRel_safeInj hGs,
          show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).injOK c₁ =
            (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c₂ from hinj]
        by_cases hskip : (gs₂.win || false || !gs₂.safeInj (2 + 1) || !(CryptoVerification.E2E.bhConfigSpkS (Msg :=
          Plain ℓ) decT encT).injOK c₂) = true
        · simp only [hskip, ↓reduceIte, pure_bind]
          exact hcont none _ _ _ _ _ []
            (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁ { bi₂ with gs := some gs₂ } im₂ hwm
            (instRel_with_gs_same hI hGs hwm_acc))
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
          congr 1
          funext rc
          dsimp only [kgModScheme, CryptoVerification.E2E.cliPqScheme]
          rcases hrcv_all rc with ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hB'⟩
          · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
            rw [hr1, hr2]
            simp only [pure_bind]
            exact hcont (some .rejected) _ _ _ _ _ []
              (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
              { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
          · rw [← hI.hregA, hI.hhdr1, ← hI.hhdr] at hr1
            rw [hr1, hr2]
            dsimp only
            by_cases hq : qep + 1 < t
            · simp only [hq, ↓reduceIte, pure_bind]
              exact hcont (some .rejected) _ _ _ _ _ []
                (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
                { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
            · simp only [hq, ↓reduceIte,
                show gs₁.trivial (2 + 1) ⟨Party.A, t, idx⟩ = gs₂.trivial (2 + 1) ⟨Party.A, t,
                  idx⟩ from instGsRel_trivial hGs ⟨Party.A, t, idx⟩,
                show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).base =
                  (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base from rfl]
              by_cases htriv : gs₂.trivial (2 + 1) ⟨Party.A, t, idx⟩ = true
              · simp only [htriv, ↓reduceIte, pure_bind]
                have hGs_acc :=
                  instGsRel_accept_B_withTrans hGs (regB := wm.bobRemoteRegId) (by rw [hwm_eq]; exact hB') ⟨Party.A,
                  t, idx⟩
                  (by rw [hwm_eq]; exact list_forall2_filter_pos_a3 hGs.htrans (fun p => p != ⟨Party.A, t, idx⟩))
                rw [hwm_eq] at hGs_acc
                exact hcont _ _ _ _ _ _ []
                  (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁
                  { bi₂ with gs := some _ } im₂ hwm
                  (instRel_with_gs_same hI (hba ▸ hGs_acc) hwm_acc))
              · simp only [htriv]
                by_cases hfull : (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base.injectFull t =
                  true
                · simp only [hfull, ↓reduceIte]
                  exact hcont (some .rejected) _ _ _ _ _ []
                    (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some _ } im₁
                    { bi₂ with gs := some _ } im₂ hwm (instRel_with_gs_same hI (instGsRel_win hGs) hwm_acc))
                · simp only [hfull]
                  exact hcont (some .rejected) _ _ _ _ _ []
                    (hopA3Rel_update_inst_sameWkg hRel i hi { bi₁ with gs := some gs₁ } im₁
                    { bi₂ with gs := some gs₂ } im₂ hwm (instRel_with_gs_same hI hGs hwm_acc))
      cases hdec : bhDecodePreKeyMsgE c with
      | none =>
          have hp_eq : bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c =
            bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c := by
            unfold bhPartneredInnerBytes
            rw [hdec]
          have hpit_eq : bhPartneredInTransitA true bi₁.regIdA bi₁.hdr c gs₁ =
            bhPartneredInTransitA true bi₂.meA.regId bi₂.hdr c gs₂ := by
            unfold bhPartneredInTransitA
            rw [hp_eq]
            cases bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c with
            | none => rfl | some inner => exact list_forall2_any_inner_a3 hGs.htrans inner
          by_cases hguard :
            ((bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c).isNone || bhPartneredInTransitA true
            bi₂.meA.regId bi₂.hdr c gs₂) = true
          · have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
                (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
              change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B,
                c))⟩).run ds₁).run kst₁).run = _
              unfold kgModDrvSM
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte,
                hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM]
              simp [hba₁, hmal₁_f, hp_eq, hpit_eq, hguard, StateT.run_pure]
            have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)), kst₂), []) := by
              rw [rhsFusedImpl_run_a3]
              unfold wkgHandle wkgWithInst
              simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_get,
                pure_bind, hwm, hdec, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
              have hcli :
                (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
                some b)
                  (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
                change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
                  CoinLogM) bhNoExtWithSpqr)
                  ⟨i, .inl (.inr (.B, c))⟩).run ds₂).run kst₂).run = _
                unfold cliDrvSMCoinLogged
                simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte,
                  hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs₂, cliStepLocalSMCoinLogged]
                simp [hba, hmal_f, hguard, StateT.run_pure]
              rw [hcli]
              simp [StateT.run_pure]
            rw [hL, hR]
            simp only [pure_bind]
            exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
          · have hgf :
              ((bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c).isNone || bhPartneredInTransitA true
              bi₂.meA.regId bi₂.hdr c gs₂) = false := Bool.eq_false_iff.mpr hguard
            have hparts := Bool.or_eq_false_iff.mp hgf
            obtain ⟨inner, hp⟩ : ∃ inner, bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c = some inner := by
              cases h : bhPartneredInnerBytes true bi₂.meA.regId bi₂.hdr c <;> [simp [h] at hparts; exact ⟨_, rfl⟩]
            have hc_in := bhWireInnerBytes_of_partnered_a3 true bi₂.meA.regId bi₂.hdr c inner hp
            have hnot2 : gs₂.trans.any (fun r => r.pos.sender == .A && CryptoVerification.E2E.bhWireInnerBytes r.ct ==
              some inner) = false := by
              have h2 := hparts.2
              unfold bhPartneredInTransitA at h2
              rw [hp] at h2
              exact h2
            have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, .inl (.inr (.B,
              c))⟩)).run (σ, ds₂)).run kst₂).run =
                (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
                  some b)
                  (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₂).run kst₂).run >>= fun (((r, ds₂'), kst₂'),
                    w) => pure (((r, (σ, ds₂')), kst₂'), w) := by
              rw [rhsFusedImpl_run_a3]
              unfold wkgHandle wkgWithInst
              simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_get,
                pure_bind, hwm, hdec, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3, bind_assoc]
              congr 1
              funext ⟨⟨⟨r, ds₂'⟩, kst₂'⟩, w⟩
              simp [StateT.run_pure]
            rw [hL_run c hmal₁_f (by rw [hp_eq, hpit_eq]; exact hgf), hR, hR_cli c hmal_f hgf]
            simp only [bind_assoc, pure_bind]
            exact hstep_core c c inner hc_in hc_in
              (by rw [list_forall2_any_inner_a3 hGs.htrans inner]; exact hnot2) hnot2 rfl
              (fun rc => kgModReceive_a3_B_postAccept_whisper hSpec hI.hhdr1 (hba ▸ hGs.hB) c hdec rc)
      | some m =>
          by_cases hlen_ok : (decide (c.length ≤ CryptoVerification.SignalSession.stdinCapBytes) &&
              CryptoVerification.E2E.shortCiphertext c && decide (m.inner.length + 2048 < 2 ^ 32)) = true
          · have hp_eq : bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c =
              bhPartneredInnerBytes true wm.randRegIdA wm.hdr1 c := by
              rw [hI.hregA, hI.hhdr, hI.hhdr1]
            cases hp : bhPartneredInnerBytes true wm.randRegIdA wm.hdr1 c with
            | none =>
                have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
                    (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
                  change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B,
                    c))⟩).run ds₁).run kst₁).run = _
                  unfold kgModDrvSM
                  simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
                    ↓reduceIte,
                    hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM]
                  simp [hba₁, hmal₁_f, hp_eq, hp, StateT.run_pure]
                have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                    (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)),
                      kst₂), []) := by
                  rw [rhsFusedImpl_run_a3]
                  unfold wkgHandle wkgWithInst
                  simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                    StateT.run_get,
                    pure_bind, hwm, hdec, hba_w, hlen_ok, hp, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3,
                      hnilR]; simp [StateT.run_pure]
                rw [hL, hR]
                simp only [pure_bind]
                exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
            | some inner =>
                have hp_m : bhHdrOfPreKeyMsg m = wm.hdr1 ∧ m.inner = inner := by
                  unfold bhPartneredInnerBytes at hp
                  rw [hdec] at hp
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                  split_ifs at hp with heq
                  exact ⟨beq_iff_eq.mp heq, Option.some.inj hp⟩
                set c₂ := CryptoVerification.E2E.wireWhisper :: inner
                have hp₂ := bhPartneredInnerBytes_wireWhisper_a3 bi₂.meA.regId bi₂.hdr inner
                have hpit_eq : bhPartneredInTransitA true bi₁.regIdA bi₁.hdr c gs₁ =
                  bhPartneredInTransitA true bi₂.meA.regId bi₂.hdr c₂ gs₂ := by
                  unfold bhPartneredInTransitA
                  rw [hp_eq, hp, hp₂]
                  exact list_forall2_any_inner_a3 hGs.htrans inner
                by_cases hpit : bhPartneredInTransitA true bi₂.meA.regId bi₂.hdr c₂ gs₂ = true
                · have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
                      (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
                    change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B,
                      c))⟩).run ds₁).run kst₁).run = _
                    unfold kgModDrvSM
                    simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte,
                      hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM]
                    simp [hba₁, hmal₁_f, hpit_eq, hpit, StateT.run_pure]
                  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                      (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)),
                        kst₂), []) := by
                    rw [rhsFusedImpl_run_a3]
                    unfold wkgHandle wkgWithInst
                    simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                      StateT.run_get,
                      pure_bind, hwm, hdec, hba_w, hlen_ok, hp, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
                    have hmal_c₂ : CryptoVerification.E2E.bhMalformedPreKeyForBob true bi₂.hdr c₂ = false := by
                      unfold CryptoVerification.E2E.bhMalformedPreKeyForBob
                      have hd₂ : bhDecodePreKeyMsgE c₂ = none :=
                        bhDecodePreKeyMsgE_head_ne_kg (by simp [c₂, CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey])
                      rw [hd₂]; simp [c₂, CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey]
                    have hcli :
                      (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
                      some b)
                        (.inr ⟨i, .inl (.inr (.B, c₂))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂), kst₂), []) := by
                      change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT (liftQueryImplStateT2 (n :=
                        CoinLogM) bhNoExtWithSpqr)
                        ⟨i, .inl (.inr (.B, c₂))⟩).run ds₂).run kst₂).run = _
                      unfold cliDrvSMCoinLogged
                      simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte,
                        hbi₂, him₂, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly, hgs₂,
                          cliStepLocalSMCoinLogged]
                      simp [hba, hmal_c₂, hpit, StateT.run_pure]
                    rw [hcli]
                    simp [StateT.run_pure]
                  rw [hL, hR]
                  simp only [pure_bind]
                  exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel
                · have hpit_f : bhPartneredInTransitA true bi₂.meA.regId bi₂.hdr c₂ gs₂ = false :=
                    Bool.eq_false_iff.mpr hpit
                  have hnot2 : gs₂.trans.any (fun r => r.pos.sender ==
                    .A && CryptoVerification.E2E.bhWireInnerBytes r.ct == some inner) = false := by
                    unfold bhPartneredInTransitA at hpit_f
                    rw [hp₂] at hpit_f
                    exact hpit_f
                  have hl1 := (Bool.and_eq_true _ _).mp hlen_ok
                  have hl2 := (Bool.and_eq_true _ _).mp hl1.1
                  have hcap_c : c.length ≤ CryptoVerification.SignalSession.stdinCapBytes := of_decide_eq_true hl2.1
                  have hshort_c : CryptoVerification.E2E.shortCiphertext c = true := hl2.2
                  have hinner_lt : m.inner.length + 2048 < 2 ^ 32 := of_decide_eq_true hl1.2
                  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i,
                    .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run =
                      (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
                        some b)
                        (.inr ⟨i, .inl (.inr (.B, c₂))⟩)).run ds₂).run kst₂).run >>= fun (((r, ds₂'), kst₂'),
                          w) => pure (((r, (σ, ds₂')), kst₂'), w) := by
                    rw [rhsFusedImpl_run_a3]
                    unfold wkgHandle wkgWithInst
                    simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                      StateT.run_get,
                      pure_bind, hwm, hdec, hba_w, hlen_ok, hp, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3,
                        bind_assoc]
                    congr 1
                    funext ⟨⟨⟨r, ds₂'⟩, kst₂'⟩, w⟩
                    simp [StateT.run_pure]
                  have hmal_c₂ : CryptoVerification.E2E.bhMalformedPreKeyForBob true bi₂.hdr c₂ = false := by
                    unfold CryptoVerification.E2E.bhMalformedPreKeyForBob
                    have hd₂ : bhDecodePreKeyMsgE c₂ = none :=
                      bhDecodePreKeyMsgE_head_ne_kg (by simp [c₂, CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey])
                    rw [hd₂]; simp [c₂, CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey]
                  rw [hL_run c hmal₁_f (by rw [hp_eq, hp, hpit_eq, hpit_f]; rfl),
                    hR, hR_cli c₂ hmal_c₂ (by rw [hp₂, hpit_f]; rfl)]
                  simp only [bind_assoc, pure_bind]
                  exact hstep_core c c₂ inner (bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp)
                    (bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp₂)
                    (by rw [list_forall2_any_inner_a3 hGs.htrans inner]; exact hnot2) hnot2
                    (by rw [show c₂ = CryptoVerification.E2E.wireWhisper :: m.inner by rw [hp_m.2]]
                        exact bhInjOK_wireWhisper_eq_prekey_a3 decT encT c m hdec hcap_c hshort_c hinner_lt)
                    (fun rc => by rw [show c₂ = CryptoVerification.E2E.wireWhisper :: m.inner by rw [hp_m.2]]
                                  exact kgModReceive_a3_B_postAccept_prekey hSpec hI.hhdr1 (hba ▸ hGs.hB) c m hdec hp_m.1 hcap_c hshort_c hinner_lt rc)
          · have hinj_f : CryptoVerification.E2E.bhInjOK decT encT c = false := by
              unfold CryptoVerification.E2E.bhInjOK
              rw [hdec]
              have hlf := Bool.eq_false_iff.mpr hlen_ok
              cases h1 : decide (c.length ≤ CryptoVerification.SignalSession.stdinCapBytes) <;>
                cases h2 : CryptoVerification.E2E.shortCiphertext c <;>
                cases h3 : decide (m.inner.length + 2048 < 2 ^ 32) <;>
                simp only [h1, h2, h3, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false] at hlf ⊢
              cases hlf
            have hL_none : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
                (.inr ⟨i, .inl (.inr (.B, c))⟩)).run ds₁).run kst₁).run = pure (((none, ds₁), kst₁), []) := by
              by_cases hskip :
                ((bhPartneredInnerBytes true bi₁.regIdA bi₁.hdr c).isNone || bhPartneredInTransitA true
                bi₁.regIdA bi₁.hdr c gs₁) = true
              · change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, .inl (.inr (.B,
                  c))⟩).run ds₁).run kst₁).run = _
                unfold kgModDrvSM
                simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte,
                  hbi₁, him₁, bhIsBobRecvSMQuery, Bool.and_true, hnoEarly₁, hgs₁, kgModStepLocalSM]
                simp [hba₁, hmal₁_f, hskip, StateT.run_pure]
              · rw [hL_run c hmal₁_f (Bool.eq_false_iff.mpr hskip), injectRM_run_a3]
                simp only [show (kgModConfigSpkS (Msg := Plain ℓ) decT encT).injOK c = false from hinj_f,
                  Bool.not_false, Bool.or_true, ↓reduceIte, pure_bind]
                exact congrArg (fun d => (pure (((none, d), kst₁),
                  []) : ProbComp _)) (ds₁_set_same_a3 ds₁ i bi₁ im₁ gs₁ hbi₁ him₁ hgs₁)
            have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
                (.inr ⟨i, .inl (.inr (.B, c))⟩)).run (σ, ds₂)).run kst₂).run = pure (((none, (σ, ds₂)), kst₂), []) := by
              rw [rhsFusedImpl_run_a3]
              unfold wkgHandle wkgWithInst
              simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_get,
                pure_bind, hwm, hdec, hba_w, hlen_ok, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3,
                  hnilR]; simp [StateT.run_pure]
            rw [hL_none, hR]
            simp only [pure_bind]
            exact hcont none ds₁ kst₁ σ ds₂ kst₂ [] hRel

end SmSteps

private theorem hopA3_sm_step {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt β : Type}
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (ds₁ : KgModDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) (i : ℕ) (sq : (SmSpec ℓ).Domain)
    (cont₁ : (SmSpec ℓ).Range sq → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (cont₂ : (SmSpec ℓ).Range sq → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ u ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ u ds₁' kst₁' w = cont₂ u (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
      sq⟩)).run ds₁).run kst₁).run >>=
      fun (((u, ds₁'), kst₁'), w) => cont₁ u ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, sq⟩)).run (σ, ds₂)).run kst₂).run >>=
      fun (((u, s₂'), kst₂'), w) => cont₂ u s₂' kst₂' w) := by
  by_cases hi : i < ds₂.bhInsts.length
  · have hi_lt : i < qStart := by have := hRel.hqStart_le; omega
    have hl1 := hRel.hinsts_len
    have hm1 := hRel.hmeta1_len
    have hm2 := hRel.hmeta2_len
    obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel i hi
    set bi₁ := ds₁.insts[i]'(by omega); set im₁ := ds₁.instMeta[i]'(by omega)
    set bi₂ := ds₂.bhInsts[i]'hi; set im₂ := ds₂.instMeta[i]'(by omega)
    have hbi₁ : ds₁.insts[i]? = some bi₁ := List.getElem?_eq_getElem (by omega)
    have him₁ : ds₁.instMeta[i]? = some im₁ := List.getElem?_eq_getElem (by omega)
    have hbi₂ : ds₂.bhInsts[i]? = some bi₂ := List.getElem?_eq_getElem hi
    have him₂ : ds₂.instMeta[i]? = some im₂ := List.getElem?_eq_getElem (by omega)
    cases hclean : CryptoVerification.E2E.bhDrvInstClean ds₂ i with
    | false =>
        have hclean₁ : kgModDrvInstClean ds₁ i = false := by rw [hopA3Rel_clean_eq hRel i, hclean]
        have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
          sq⟩)).run ds₁).run kst₁).run =
            pure (((bhSmDefaultWithSpqr sq, ds₁), kst₁), []) := by
          change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, sq⟩).run ds₁).run kst₁).run = _
          unfold kgModDrvSM
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_false, ↓reduceIte,
            StateT.run_pure, kgWriterT_run_pure]
        have hR := rhsFused_sm_const_a3 (qep := qep) P_a3 run₀ realPEParams decT encT b σ ds₂ ds₂ kst₂ i hi_lt wm hwm sq
          (fun sq' _ _ => rhs_unclean_sm_a3 P_a3 run₀ realPEParams decT encT b ds₂ kst₂ i hclean sq')
        rw [hL, hR]
        simp only [pure_bind]
        exact hcont _ ds₁ kst₁ σ ds₂ kst₂ [] hRel
    | true =>
        have hclean₁ : kgModDrvInstClean ds₁ i = true := by rw [hopA3Rel_clean_eq hRel i, hclean]
        have hik_false : im₂.ikACorrAtAccept = false := by
          unfold CryptoVerification.E2E.bhDrvInstClean at hclean
          rw [hbi₂, him₂] at hclean
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclean
          exact hclean.1.2
        obtain ⟨gs₁, gs₂, hgs₁, hgs₂, hgb, hgw, hGs_imp⟩ := hI.hgs
        obtain ⟨hwm_acc, hGs⟩ := hGs_imp hik_false
        by_cases hearly :
          (!im₂.bobAccepted && bhIsBobRecvSMQuery sq && CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂) = true
        · have hep1 := (Bool.and_eq_true _ _).mp hearly
          have hep2 := (Bool.and_eq_true _ _).mp hep1.1
          have hba : im₂.bobAccepted = false := by simpa using hep2.1
          have hba₁ : im₁.bobAccepted = false := hI.hbobAcc_im.trans hba
          have hbr : bhIsBobRecvSMQuery sq = true := hep2.2
          have hik : CryptoVerification.E2E.bhInstIkACorrupted ds₂ bi₂ = true := hep1.2
          have hik₁ : kgModInstIkACorrupted ds₁ bi₁ = true := by
            rw [hopA3Rel_ikACorr_eq hRel hI]
            exact hik
          have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
            sq⟩)).run ds₁).run kst₁).run =
              pure (((bhSmDefaultWithSpqr sq,
                { ds₁ with instMeta := ds₁.instMeta.set i { im₁ with bobAccepted := true, ikACorrAtAccept := true } }),
                kst₁), []) := by
            change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, sq⟩).run ds₁).run kst₁).run = _
            unfold kgModDrvSM
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte,
              hbi₁, him₁, hba₁, Bool.not_false, hbr, hik₁, Bool.and_self, StateT.run_set, StateT.run_pure,
                kgWriterT_run_pure]
          have hR := rhsFused_sm_const_a3 (qep := qep) P_a3 run₀ realPEParams decT encT b σ ds₂
            { ds₂ with instMeta :=
              ds₂.instMeta.set i { im₂ with bobAccepted := true, ikACorrAtAccept := true } } kst₂ i hi_lt wm hwm sq
            (fun sq' hbr' _ =>
              rhs_earlyCorr_sm_a3 P_a3 run₀ realPEParams decT encT b ds₂ kst₂ i bi₂ im₂ hclean hbi₂ him₂ hba hik sq'
              (hbr' hbr))
          rw [hL, hR]
          simp only [pure_bind]
          have hupd :=
            hopA3Rel_update_inst_sameWkg hRel i hi bi₁ { im₁ with bobAccepted := true, ikACorrAtAccept := true }
            bi₂ { im₂ with bobAccepted := true, ikACorrAtAccept := true } hwm
            { hI with hbobAcc_im := rfl, hikACorr := rfl, hgs := ⟨gs₁, gs₂, hgs₁, hgs₂, hgb, hgw,
              fun hf => by cases hf⟩ }
          rw [List.set_getElem_self (by omega : i < ds₁.insts.length), List.set_getElem_self hi] at hupd
          exact hcont _ _ _ _ _ _ [] hupd
        · rcases sq with (((⟨P_p, m, r⟩ | ⟨P_p, m₀, m₁, r⟩) | ⟨P_p, c⟩) | ⟨P_p, c⟩) | P_p
          · exact hopA3_sm_transmit_chall_core run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂
              wm gs₁ gs₂ hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean hℓ hSpec _ (Or.inl ⟨P_p, m,
              r, rfl⟩) cont₁ cont₂ hcont
          · exact hopA3_sm_transmit_chall_core run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂
              wm gs₁ gs₂ hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean hℓ hSpec _ (Or.inr ⟨P_p, m₀,
              m₁, r, rfl⟩) cont₁ cont₂ hcont
          · cases P_p with
            | A =>
              exact hopA3_sm_deliver_A run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂ wm gs₁
                gs₂ hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean hSpec c cont₁ cont₂ hcont
            | B =>
              exact hopA3_sm_deliver_B run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂ wm gs₁
                gs₂ hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean hSpec
                (by simp only [bhIsBobRecvSMQuery, Bool.and_true] at hearly; exact Bool.eq_false_iff.mpr hearly)
                c cont₁ cont₂ hcont
          · cases P_p with
            | A =>
              exact hopA3_sm_inject_A run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂ wm gs₁ gs₂
                hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean hSpec c cont₁ cont₂ hcont
            | B =>
              exact hopA3_sm_inject_B run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂ wm gs₁ gs₂
                hbi₁ him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean hSpec
                (by simp only [bhIsBobRecvSMQuery, Bool.and_true] at hearly; exact Bool.eq_false_iff.mpr hearly)
                c cont₁ cont₂ hcont
          · exact hopA3_sm_corr run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i hi bi₁ im₁ bi₂ im₂ wm gs₁ gs₂ hbi₁
              him₁ hbi₂ him₂ hwm hI hgs₁ hgs₂ hGs hwm_acc hclean P_p cont₁ cont₂ hcont
  · have hl1 := hRel.hinsts_len
    have hnone1 : ds₁.insts[i]? = none := List.getElem?_eq_none (by omega)
    have hnone_σ : σ.insts i = none := hRel.hσ_none i (by omega)
    have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) (.inr ⟨i,
      sq⟩)).run ds₁).run kst₁).run =
        pure (((bhSmDefaultWithSpqr sq, ds₁), kst₁), []) := by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, sq⟩).run ds₁).run kst₁).run = _
      unfold kgModDrvSM kgModDrvInstClean
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hnone1, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, StateT.run_pure, kgWriterT_run_pure]
    have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inr ⟨i, sq⟩)).run (σ,
      ds₂)).run kst₂).run =
        pure (((bhSmDefaultWithSpqr sq, (σ, ds₂)), kst₂), []) := by
      rw [rhsFusedImpl_run_a3]
      have hw : ∀ {α : Type} (d : α) f, ((wkgWithInst (S := S) (ℓ := ℓ) qStart i d f).run σ) = pure (d,
        σ) := fun d f => by
        unfold wkgWithInst
        by_cases hlt : i < qStart <;> simp [hlt, StateT.run_bind, StateT.run_get, hnone_σ, StateT.run_pure]
      rcases sq with (((_ | _) | ⟨p, _⟩) | ⟨p, _⟩) | _
      · unfold wkgHandle
        rw [hw]
        simp [bhSmDefaultWithSpqr]
      · unfold wkgHandle
        rw [hw]
        simp [bhSmDefaultWithSpqr]
      · cases p <;> (unfold wkgHandle; rw [hw]; simp [bhSmDefaultWithSpqr])
      · cases p <;> (unfold wkgHandle; rw [hw]; simp [bhSmDefaultWithSpqr])
      · unfold wkgHandle
        rw [hw]
        simp [bhSmDefaultWithSpqr]
    rw [hL, hR]
    simp only [pure_bind]
    exact hcont _ ds₁ kst₁ σ ds₂ kst₂ [] hRel


/-! ### 4.5b `KeyInd` step and `startDR` step -/

private theorem sampleScalar32_bind_congr_a3 {α : Type} {f g : SignalPqxdh.Bytes → ProbComp α}
    (h : ∀ sk, sk.length = 32 → f sk = g sk) :
    (SignalPqxdh.sampleScalar32 >>= f) = (SignalPqxdh.sampleScalar32 >>= g) := by
  unfold SignalPqxdh.sampleScalar32 SignalPqxdh.sampleBytes32
  rw [bind_map_left, bind_map_left]
  congr 1
  funext w
  exact h (SignalPqxdh.word256ToBytes w) (by simp [SignalPqxdh.word256ToBytes])

private theorem sampleKemKeyGen_bind_congr_a3 {α : Type} {P : SignalPqxdh.Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {f g : SignalPqxdh.Bytes × SignalPqxdh.Bytes → ProbComp α}
    (h : ∀ pk sk, pk.length = 1568 → sk.length = 3168 → f (pk, sk) = g (pk, sk)) :
    (SignalPqxdh.sampleKemKeyGen P >>= f) = (SignalPqxdh.sampleKemKeyGen P >>= g) := by
  unfold SignalPqxdh.sampleKemKeyGen
  simp only [bind_assoc, pure_bind]
  congr 1
  funext seed
  have hv := hP.kemKeyGen_valid seed
  exact h _ _ hv.1 hv.2

private theorem recordKeyIndResp_bind_congr_a3 {S : Setup} {α : Type}
    (P : SignalPqxdh.Primitives) (r : SignalPqxdh.KeyIndRespEntry S) (kst : SignalPqxdh.KeyIndState S)
    {f g : Unit × SignalPqxdh.KeyIndState S → ProbComp α}
    (h : ∀ dk, f ((), { kst with respSessions := { r with drKeyRand := dk } :: kst.respSessions }) =
               g ((), { kst with respSessions := { r with drKeyRand := dk } :: kst.respSessions })) :
    ((SignalPqxdh.recordKeyIndResp S P r).run kst >>= f) =
    ((SignalPqxdh.recordKeyIndResp S P r).run kst >>= g) := by
  unfold SignalPqxdh.recordKeyIndResp
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases kst.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r) with
  | some s =>
    simp only [StateT.run_set, pure_bind]
    exact h s.drKeyRand
  | none =>
      have hl : (liftM SignalPqxdh.sampleDRKey96 : StateT
        (SignalPqxdh.KeyIndState S) ProbComp SignalPqxdh.DRKey).run kst =
          SignalPqxdh.sampleDRKey96 >>= fun dk => pure (dk, kst) := by
        change (StateT.lift SignalPqxdh.sampleDRKey96).run kst = _
        rw [StateT.run_lift]
      simp only [StateT.run_bind, hl, StateT.run_set, bind_assoc, pure_bind]
      congr 1
      funext dk
      exact h dk

private theorem st2_run_lift_liftStateT_a3 {S : Setup} {ℓ : ℕ} {α : Type}
    (m : StateT (SignalPqxdh.KeyIndState S) ProbComp α)
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    (((StateT.lift (liftStateT m) : KgModDrvM S ℓ α).run ds).run kst).run =
      (m.run kst) >>= fun (a, kst') => pure (((a, ds), kst'), []) := by
  have h := st2_run_lift_liftStateT_bind m (fun a => (pure a : KgModDrvM S ℓ α)) ds kst
  rw [bind_pure] at h
  rw [h]
  simp only [StateT.run_pure, kgWriterT_run_pure]

private theorem sigVerify_len64_a3 {P : SignalPqxdh.Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk msg sig : SignalPqxdh.Bytes} (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold SignalPqxdh.xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

private theorem sigSign_len64_a3 {P : SignalPqxdh.Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk msg r : SignalPqxdh.Bytes) : (P.sigSign sk msg r).length = 64 :=
  sigVerify_len64_a3 hP (hP.sig_corr sk msg r)

private theorem resolveSigPk_eq_ikB_a3 {S : Setup} {l : Nat}
    {ds₂ : ModelDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hdata : KeyIndDataInv S l ds₂ kst₂) {ikB : SignalPqxdh.Bytes}
    (hHon : (match SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals ikB with
      | some (_, e) => e.ikAPk == ikB | none => true) = true) :
    SignalPqxdh.resolveSigPk P_a3 kst₂.principals ikB = ikB := by
  unfold SignalPqxdh.resolveSigPk
  cases hfind : SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals ikB with
  | none => rfl
  | some p =>
      rcases p with ⟨idx, e⟩
      rw [hfind] at hHon
      dsimp only at hHon ⊢
      have hmem : (idx, e) ∈ kst₂.principals := List.mem_of_find?_eq_some hfind
      rw [(hdata.hprin_wf (idx, e) hmem).2.2.2]
      exact beq_iff_eq.mp hHon

private theorem liftQueryImplStateT2_run_a3 {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp))) (q : spec.Domain) (s₁ : σ₁) (s₂ : σ₂) :
    (((liftQueryImplStateT2 (n := CoinLogM) impl q).run s₁).run s₂).run =
      (((impl q).run s₁).run s₂) >>= fun x => pure (x, []) := by
  unfold liftQueryImplStateT2
  change (liftM (((impl q).run s₁).run s₂) : CoinLogM _).run = _
  rw [kgWriterT_run_liftM, map_eq_bind_pure_comp]
  rfl

private theorem instRel_of_respSpk_eq_a3 {S : Setup} {l : Nat}
    {kst₂ kst₂' : SignalPqxdh.KeyIndState S} {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm) (hspk : kst₂'.spkBundles = kst₂.spkBundles) :
    InstRel kst₂' bi₁ im₁ bi₂ im₂ wm := by
  have hsigs : CryptoVerification.E2E.cliPqSigsOf kst₂' bi₂ = CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂ := by
    unfold CryptoVerification.E2E.cliPqSigsOf
    rw [hspk]
  exact { hI with hrespSpkSome := by rw [hspk]; exact hI.hrespSpkSome, hgs := by rw [hsigs]; exact hI.hgs }

private theorem instRel_of_spkBundles_cons_a3 {S : Setup} {l : Nat}
    {kst₂ kst₂' : SignalPqxdh.KeyIndState S} {u : Fin S.N_id} {j : Fin S.N_recv}
    {e : SignalPqxdh.SpkBundleEntry} (hnot : kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
    (hspk : kst₂'.spkBundles = ((u.val, j.val), e) :: kst₂.spkBundles)
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm) : InstRel kst₂' bi₁ im₁ bi₂ im₂ wm := by
  obtain ⟨⟨k', b'⟩, hfind⟩ := Option.isSome_iff_exists.mp hI.hrespSpkSome
  have hk' : k' = (bi₂.respSlot.1.val, bi₂.respSlot.2.val) := by simpa using List.find?_some hfind
  subst hk'
  have hne : ((u.val, j.val) == (bi₂.respSlot.1.val, bi₂.respSlot.2.val)) = false :=
    list_find?_cons_ne_of_any_false hnot hfind
  have hf' : kst₂'.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val)) =
      kst₂.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val)) := by
    rw [hspk, List.find?_cons]
    dsimp only
    rw [hne]
  have hsigs : CryptoVerification.E2E.cliPqSigsOf kst₂' bi₂ = CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂ := by
    unfold CryptoVerification.E2E.cliPqSigsOf
    rw [hf']
  exact { hI with hrespSpkSome := by rw [hf']; exact hI.hrespSpkSome, hgs := by rw [hsigs]; exact hI.hgs }

private theorem instRel_of_spkBundles_reveal_a3 {S : Setup} {l : Nat}
    {kst₂ kst₂' : SignalPqxdh.KeyIndState S} {u : Fin S.N_id} {j : Fin S.N_recv}
    (hspk : kst₂'.spkBundles = kst₂.spkBundles.map fun (idx, e) =>
      if idx == (u.val, j.val) then (idx, { e with revealed := true }) else (idx, e))
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm) : InstRel kst₂' bi₁ im₁ bi₂ im₂ wm := by
  have hfm := list_find?_map_pred
    (fun (p : (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry) =>
      if p.1 == (u.val, j.val) then (p.1, { p.2 with revealed := true }) else p)
    (fun p => p.1 == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))
    (fun p => p.1 == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))
    (fun ⟨_, _⟩ => by split_ifs <;> rfl) kst₂.spkBundles
  have hsigs : CryptoVerification.E2E.cliPqSigsOf kst₂' bi₂ = CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂ := by
    unfold CryptoVerification.E2E.cliPqSigsOf
    rw [hspk, hfm]
    cases kst₂.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val)) with
    | none => rfl | some p => simp only [Option.map_some]; split_ifs <;> rfl
  exact { hI with hrespSpkSome := by rw [hspk, hfm, Option.isSome_map]; exact hI.hrespSpkSome,
                  hgs := by rw [hsigs]; exact hI.hgs }

private theorem bhNoOpkRespPromoted_eq_a3 {S : Setup} {l qStart qRem : Nat}
    {ds₁ : KgModDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (u : Fin S.N_id) :
    CryptoVerification.E2E.bhNoOpkRespPromoted ds₁.instMeta u =
      CryptoVerification.E2E.bhNoOpkRespPromoted ds₂.instMeta u :=
  list_any_iff_of_len (hRel.hmeta1_len.trans hRel.hmeta2_len.symm) fun j hj => by
    have hj' : j < ds₂.bhInsts.length := by
      have := hRel.hmeta2_len
      omega
    obtain ⟨_, _, hI⟩ := hRel.hinstRel j hj'
    simp [hI.hrespPrin, hI.hopkId_im]

section KiSteps

variable {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt β : Type}
  (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
  (ds₁ : KgModDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
  (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
  (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂)

include hRel

private theorem hopA3_ki_initPrin (hP : CryptoWellFormedPrimitivesδ P_a3) (u : Fin S.N_id)
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr (.initPrin u))))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr (.initPrin u))))).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  have hany_lift : (liftKst kst₂).principals.any (fun (idx, _) => idx == u.val) = kst₂.principals.any (fun (idx,
    _) => idx == u.val) := by
    unfold liftKst
    simp [List.any_map, Function.comp_def]
  have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
      (.inl (.inl (.inr (.initPrin u))))).run ds₁).run (liftKst kst₂)).run =
      if kst₂.principals.any (fun (idx, _) => idx == u.val) then pure (((.noneResp, ds₁), liftKst kst₂), [])
      else SignalPqxdh.sampleScalar32 >>= fun rawSk => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r256 =>
        let ikSk := clampScalar25519_32 rawSk
        let ikPk := P_a3.x25519Base ikSk
        pure (((.initPrinResp ikPk ikPk,
          { kgModDrvMirror ds₁ (.initPrin u) (.initPrinResp ikPk ikPk) with prinRegIds := (u,
            bv256LowU32 r256) :: ds₁.prinRegIds }),
          { liftKst kst₂ with principals := (u.val,
            { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk, corrupted := false }) ::
            (liftKst kst₂).principals }), []) := by
    change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.initPrin u)).run ds₁).run (liftKst kst₂)).run = _
    unfold kgLazyDrvKeygenKiM
    simp only [st2_run_lift_get_bind, hany_lift]
    split_ifs <;> simp [StateT.run_pure]
  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
      (.inl (.inl (.inr (.initPrin u))))).run (σ, ds₂)).run kst₂).run =
      if kst₂.principals.any (fun (idx, _) => idx == u.val) then pure (((.noneResp, (σ, ds₂)), kst₂), [])
      else SignalPqxdh.sampleScalar32 >>= fun rawSk => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r256 =>
        let ikPk := P_a3.x25519Base rawSk
        pure (((.initPrinResp ikPk ikPk,
          ({ σ with prins := (u, ikPk, bv256LowU32 r256) :: σ.prins },
            CryptoVerification.E2E.bhDrvMirror ds₂ (.initPrin u) (.initPrinResp ikPk ikPk))),
          { kst₂ with principals := (u.val,
            { secIKA0 := rawSk, ikAPk := ikPk, secIKAsign := rawSk, ikSignPk := ikPk, corrupted := false }) ::
            kst₂.principals }), []) := by
    rw [rhsFusedImpl_run_a3]
    unfold wkgHandle
    simp only [StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
    have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some b)
        (.inl (.inl (.inr (.initPrin u))))).run ds₂).run kst₂).run =
        if kst₂.principals.any (fun (idx, _) => idx == u.val) then pure (((.noneResp, ds₂), kst₂), [])
        else SignalPqxdh.sampleScalar32 >>= fun rawSk =>
          let ikPk := P_a3.x25519Base rawSk
          pure (((.initPrinResp ikPk ikPk,
            CryptoVerification.E2E.bhDrvMirror ds₂ (.initPrin u) (.initPrinResp ikPk ikPk)),
            { kst₂ with principals := (u.val,
              { secIKA0 := rawSk, ikAPk := ikPk, secIKAsign := rawSk, ikSignPk := ikPk, corrupted := false }) ::
              kst₂.principals }), []) := by
      change (((liftQueryImplStateT2 (n :=
        CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.initPrin u)).run ds₂).run kst₂).run = _
      rw [liftQueryImplStateT2_run_a3]
      unfold CryptoVerification.E2E.bhDrvKeyInd SignalPqxdh.pqxdhKeyIndImpl
      simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_modify,
        StateT.run_pure, pure_bind, bind_assoc]
      split_ifs
      · rfl
      · simp only [liftM, monadLift]
        rfl
    rw [hcli]
    split_ifs
    · simp only [StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append, translateKeyIndRUp]
    · simp only [bind_assoc, pure_bind, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        rhs_sim_bind_a3, rhs_sim_wkgLiftUnif_a3, rhs_sim_pure_a3, List.nil_append]
  rw [hL, hR]
  by_cases hany : kst₂.principals.any (fun (idx, _) => idx == u.val) = true
  · simp only [hany, ↓reduceIte, pure_bind]
    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  · have hany_f : kst₂.principals.any (fun (idx, _) => idx == u.val) = false := Bool.eq_false_iff.mpr hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine sampleScalar32_bind_congr_a3 fun rawSk hraw_len => ?_
    apply congrArg (Bind.bind ($ᵗ BitVec 256))
    funext r256
    simp only [pure_bind, modelPrimsWithKeygen_x25519Base_clamp32_a3 hP rawSk]
    set ikPk := P_a3.x25519Base rawSk
    set e₂ : SignalPqxdh.PrincipalEntry :=
      { secIKA0 := rawSk, ikAPk := ikPk, secIKAsign := rawSk, ikSignPk := ikPk, corrupted := false }
    set kst₂' : SignalPqxdh.KeyIndState S := { kst₂ with principals := (u.val, e₂) :: kst₂.principals }
    refine hcont _ _ _ _ _ _ [] { hRel with
      hkst := by
        unfold liftKst liftPrinEntry
        dsimp only
        rfl,
      hprins := by
        dsimp only [kgModDrvMirror, CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
        rw [hRel.hprins],
      hprins_σ := by
        dsimp only [CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
        simp [hRel.hprins_σ],
      hregIds := by simp [hRel.hregIds],
      hinstRel := fun idx hidx => by
        obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
        exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩,
      hdata := { hRel.hdata with
        hprin_wf := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | htl
          exact ⟨hraw_len, rfl, rfl, rfl⟩
          exact hRel.hdata.hprin_wf p htl,
        hprins_any := fun u' => by
          dsimp only [CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror, kst₂']
          simp only [List.any_cons, hRel.hdata.hprins_any u']
          rfl,
        hprins_nodup := by
          dsimp only [CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, hRel.hdata.hprins_nodup⟩
          rcases List.mem_map.mp hmem with ⟨⟨u', pk'⟩, hm, hu'⟩
          dsimp only at hu'
          subst hu'
          have h1 : ds₂.prins.any (fun (a, _) => a == u') = true := List.any_eq_true.mpr ⟨(u', pk'), hm, beq_self_eq_true _⟩
          rw [hRel.hdata.hprins_any u', hany_f] at h1
          exact Bool.noConfusion h1,
        hprins_mem := fun u' pk' hm => by
          dsimp only [CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror, kst₂'] at hm ⊢
          rcases List.mem_cons.mp hm with h1 | htl
          · cases h1
            exact ⟨e₂, by simp, rfl⟩
          · obtain ⟨e, hf, hpk⟩ := hRel.hdata.hprins_mem u' pk' htl
            exact ⟨e, by simp [list_find?_cons_ne_of_any_false hany_f hf, hf], hpk⟩,
        hspk_wf := fun b' hb' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, pe, hf, hv1, hv2⟩ := hRel.hdata.hspk_wf b' hb'
          exact ⟨h1, h2, h3, h4, h5, h6, pe, by simp [kst₂', list_find?_cons_ne_of_any_false hany_f hf, hf], hv1, hv2⟩,
        hsends_wf := fun x hx => by
          obtain ⟨ui, ti, h1, h2, ⟨pe, hf, hik⟩, hrest⟩ := hRel.hdata.hsends_wf x hx
          exact ⟨ui, ti, h1, h2, ⟨pe, by simp [kst₂', list_find?_cons_ne_of_any_false hany_f hf, hf], hik⟩, hrest⟩ } }

private theorem hopA3_ki_genSPK (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr (.genSPK u j))))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr (.genSPK u j))))).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  have hj0 : j.val = 0 := by
    have := j.isLt
    have := hSetup.2.1
    omega
  have hany_lift : (liftKst kst₂).spkBundles.any (fun (k, _) => k == (u.val, j.val)) = kst₂.spkBundles.any (fun (k,
    _) => k == (u.val, j.val)) := by
    unfold liftKst
    simp [List.any_map, Function.comp_def]
  have hfind_lift : (liftKst kst₂).principals.find? (fun (idx, _) => idx == u.val) =
      (kst₂.principals.find? (fun (idx, _) => idx == u.val)).map fun (idx, e) => (idx, liftPrinEntry e) :=
    list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.principals
  have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
      (.inl (.inl (.inr (.genSPK u j))))).run ds₁).run (liftKst kst₂)).run =
      if kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then pure (((.noneResp, ds₁), liftKst kst₂), [])
      else match kst₂.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (((.noneResp, ds₁), liftKst kst₂), [])
        | some (_, uEntry) => SignalPqxdh.sampleScalar32 >>= fun rawSk =>
            let spkSk := clampScalar25519_32 rawSk
            let spkPk := P_a3.x25519Base spkSk
            SignalPqxdh.sampleRandom64 >>= fun rSpk =>
              let spkSig := P_a3.sigSign (clampScalar25519_32 uEntry.secIKAsign) (SignalPqxdh.encodeEC spkPk) rSpk
              SignalPqxdh.sampleKemKeyGen P_a3 >>= fun (pqspkPk, pqspkSk) =>
                SignalPqxdh.sampleRandom64 >>= fun rLr =>
                  let pqspkSig :=
                    P_a3.sigSign (clampScalar25519_32 uEntry.secIKAsign) (SignalPqxdh.encodeKEM pqspkPk) rLr
                  let bEntry : SignalPqxdh.SpkBundleEntry :=
                    { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
                  let bnd : SignalPqxdh.PreKeyBundleInput :=
                    { ikB := uEntry.ikAPk, spkId := 1, spkB := spkPk, spkSig := spkSig, opkB? := none, pqspkId := 1, pqspkB := pqspkPk, pqspkSig := pqspkSig }
                  pure (((.bundleResp bnd, kgModDrvMirror ds₁ (.genSPK u j) (.bundleResp bnd)),
                    { liftKst kst₂ with spkBundles := ((u.val, j.val),
                      bEntry) :: (liftKst kst₂).spkBundles }), []) := by
    change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.genSPK u j)).run ds₁).run (liftKst kst₂)).run = _
    unfold kgLazyDrvKeygenKiM
    simp only [st2_run_lift_get_bind, hany_lift]
    split_ifs
    · simp [StateT.run_pure]
    · rw [hfind_lift]
      cases kst₂.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure]
      | some _ =>
        simp only [Option.map_some, liftPrinEntry, st2_run_lift_prob_bind, st2_run_lift_set_bind,
          st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
      (.inl (.inl (.inr (.genSPK u j))))).run (σ, ds₂)).run kst₂).run =
      if kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then pure (((.noneResp, (σ, ds₂)), kst₂), [])
      else match kst₂.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (((.noneResp, (σ, ds₂)), kst₂), [])
        | some (_, uEntry) => SignalPqxdh.sampleScalar32 >>= fun spkSk =>
            let spkPk := P_a3.x25519Base spkSk
            SignalPqxdh.sampleRandom64 >>= fun rSpk =>
              let spkSig := P_a3.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) rSpk
              SignalPqxdh.sampleKemKeyGen P_a3 >>= fun (pqspkPk, pqspkSk) =>
                SignalPqxdh.sampleRandom64 >>= fun rLr =>
                  let pqspkSig := P_a3.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqspkPk) rLr
                  let bEntry : SignalPqxdh.SpkBundleEntry :=
                    { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
                  let bnd0 : SignalPqxdh.PreKeyBundleInput :=
                    { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
                  pure (((.bundleResp (shiftBundleUp bnd0), (stepWkgMirrorNonInit σ (.genSPK u j) (.bundleResp bnd0),
                    CryptoVerification.E2E.bhDrvMirror ds₂ (.genSPK u j) (.bundleResp bnd0))),
                    { kst₂ with spkBundles := ((u.val, j.val), bEntry) :: kst₂.spkBundles }), []) := by
    rw [rhsFusedImpl_run_a3]
    unfold wkgHandle
    simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
    have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some b)
        (.inl (.inl (.inr (.genSPK u j))))).run ds₂).run kst₂).run =
        if kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then pure (((.noneResp, ds₂), kst₂), [])
        else match kst₂.principals.find? (fun (idx, _) => idx == u.val) with
          | none => pure (((.noneResp, ds₂), kst₂), [])
          | some (_, uEntry) => SignalPqxdh.sampleScalar32 >>= fun spkSk =>
              let spkPk := P_a3.x25519Base spkSk
              SignalPqxdh.sampleRandom64 >>= fun rSpk =>
                let spkSig := P_a3.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) rSpk
                SignalPqxdh.sampleKemKeyGen P_a3 >>= fun (pqspkPk, pqspkSk) =>
                  SignalPqxdh.sampleRandom64 >>= fun rLr =>
                    let pqspkSig := P_a3.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqspkPk) rLr
                    let bEntry : SignalPqxdh.SpkBundleEntry :=
                      { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
                    let bnd0 : SignalPqxdh.PreKeyBundleInput :=
                      { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
                    pure (((.bundleResp bnd0, CryptoVerification.E2E.bhDrvMirror ds₂ (.genSPK u j) (.bundleResp bnd0)),
                      { kst₂ with spkBundles := ((u.val, j.val), bEntry) :: kst₂.spkBundles }), []) := by
      change (((liftQueryImplStateT2 (n :=
        CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.genSPK u j)).run ds₂).run kst₂).run = _
      rw [liftQueryImplStateT2_run_a3]
      unfold CryptoVerification.E2E.bhDrvKeyInd SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_modify, StateT.run_pure, pure_bind,
        bind_assoc]
      split_ifs
      · rfl
      · cases kst₂.principals.find? (fun (idx, _) => idx == u.val) with
        | none => rfl
        | some _ =>
          simp only [liftM, monadLift]
          rfl
    rw [hcli]
    split_ifs
    · simp only [StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
        stepWkgMirrorNonInit, translateKeyIndRUp]
    · cases kst₂.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append,
          stepWkgMirrorNonInit, translateKeyIndRUp]
  rw [hL, hR]
  by_cases hany : kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true
  · simp only [hany, ↓reduceIte, pure_bind]
    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  · have hany_f : kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false := Bool.eq_false_iff.mpr hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    cases hfp : kst₂.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [pure_bind]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
    | some p =>
        rcases p with ⟨uIdx, uEntry⟩
        have hu_idx : uIdx = u.val := by simpa using List.find?_some hfp
        subst hu_idx
        have hu_wf := hRel.hdata.hprin_wf (u.val, uEntry) (List.mem_of_find?_eq_some hfp)
        have hsec_len : uEntry.secIKAsign.length = 32 := by
          rw [hu_wf.2.2.1]
          exact hu_wf.1
        simp only [bind_assoc]
        refine sampleScalar32_bind_congr_a3 fun spkSk hspk_len => ?_
        congr 1
        funext rSpk
        refine sampleKemKeyGen_bind_congr_a3 hP fun pqspkPk pqspkSk hpqPk_len hpqSk_len => ?_
        congr 1
        funext rLr
        simp only [pure_bind, modelPrimsWithKeygen_x25519Base_clamp32_a3 hP spkSk,
          modelPrimsWithKeygen_sigSign_clamp32_a3 _ _ _ hsec_len]
        set spkPk := P_a3.x25519Base spkSk
        set spkSig := P_a3.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) rSpk
        set pqspkSig := P_a3.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqspkPk) rLr
        set bEntry₂ : SignalPqxdh.SpkBundleEntry :=
          { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
        set bnd0 : SignalPqxdh.PreKeyBundleInput :=
          { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
        rw [show ({ ikB := uEntry.ikAPk, spkId := 1, spkB := spkPk, spkSig := spkSig, opkB? := none, pqspkId := 1, pqspkB := pqspkPk, pqspkSig := pqspkSig } : SignalPqxdh.PreKeyBundleInput) = shiftBundleUp bnd0 by unfold shiftBundleUp; simp [bnd0, hj0]]
        set kst₂' : SignalPqxdh.KeyIndState S :=
          { kst₂ with spkBundles := ((u.val, j.val), bEntry₂) :: kst₂.spkBundles }
        refine hcont _ _ _ _ _ _ [] { hRel with
          hkst := by
            unfold liftKst liftSpkEntry
            dsimp only
            rfl,
          hbundles := by
            dsimp only [kgModDrvMirror, CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror, shiftBundleUp]
            rw [hRel.hbundles],
          hbundles_σ := by
            dsimp only [stepWkgMirrorNonInit, CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
            rw [hRel.hbundles_σ],
          hinstRel := fun idx hidx => by
            obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
            exact ⟨wm, hwm, instRel_of_spkBundles_cons_a3 hany_f rfl hI⟩,
          hdata := { hRel.hdata with
            hspk_wf := fun b' hb' => by
              rcases List.mem_cons.mp hb' with rfl | htl
              · exact ⟨hspk_len, rfl, hpqPk_len, hpqSk_len, sigSign_len64_a3 hP _ _ _, sigSign_len64_a3 hP _ _ _,
                  uEntry, hfp, by rw [hu_wf.2.1, ← hu_wf.2.2.1]; exact hP.sig_corr uEntry.secIKAsign _ rSpk,
                  by rw [hu_wf.2.1, ← hu_wf.2.2.1]; exact hP.sig_corr uEntry.secIKAsign _ rLr⟩
              · exact hRel.hdata.hspk_wf b' htl,
            hbundles_mem := fun u' j' sB pB hm => by
              dsimp only [CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror, kst₂'] at hm ⊢
              rcases List.mem_cons.mp hm with h1 | htl
              · cases h1
                exact ⟨bEntry₂, by simp, rfl, rfl⟩
              · obtain ⟨e, hf, h1, h2⟩ := hRel.hdata.hbundles_mem u' j' sB pB htl
                exact ⟨e, by simp [list_find?_cons_ne_of_any_false hany_f hf, hf], h1, h2⟩ } }

private theorem hopA3_ki_genOPK (hP : CryptoWellFormedPrimitivesδ P_a3) (u : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk)
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr (.genOPK u j o))))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr (.genOPK u j o))))).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  have hany_opk_lift : (liftKst kst₂).opkEntries.any (fun (k, _) => k == (u.val, j.val,
    o.val)) = kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) := by
    unfold liftKst
    simp [List.any_map, Function.comp_def]
  have hany_prin_lift : (liftKst kst₂).principals.any (fun (idx, _) => idx == u.val) = kst₂.principals.any (fun (idx,
    _) => idx == u.val) := by
    unfold liftKst
    simp [List.any_map, Function.comp_def]
  have hσ_prin : σ.prins.any (fun (u', _, _) => u' == u) = kst₂.principals.any (fun (idx, _) => idx == u.val) := by
    rw [← hRel.hdata.hprins_any u, ← hRel.hprins_σ, List.any_map]
    rfl
  have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
      (.inl (.inl (.inr (.genOPK u j o))))).run ds₁).run (liftKst kst₂)).run =
      if kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then pure (((.noneResp, ds₁), liftKst kst₂), [])
      else if !kst₂.principals.any (fun (idx, _) => idx == u.val) then pure (((.noneResp, ds₁), liftKst kst₂), [])
      else SignalPqxdh.sampleScalar32 >>= fun rawSk =>
        let opkSk := clampScalar25519_32 rawSk
        let opkPk := P_a3.x25519Base opkSk
        pure (((.pkResp opkPk, kgModDrvMirror ds₁ (.genOPK u j o) (.pkResp opkPk)),
          { liftKst kst₂ with opkEntries := ((u.val, j.val, o.val),
            { opkSk := opkSk, opkPk := opkPk, consumed := false }) :: (liftKst kst₂).opkEntries }), []) := by
    change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.genOPK u j o)).run ds₁).run (liftKst kst₂)).run = _
    unfold kgLazyDrvKeygenKiM
    simp only [st2_run_lift_get_bind, hany_opk_lift, hany_prin_lift]
    split_ifs
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · simp
  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
      (.inl (.inl (.inr (.genOPK u j o))))).run (σ, ds₂)).run kst₂).run =
      if !kst₂.principals.any (fun (idx, _) => idx == u.val) then pure (((.noneResp, (σ, ds₂)), kst₂), [])
      else if kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then pure (((.noneResp, (σ, ds₂)),
        kst₂), [])
      else SignalPqxdh.sampleScalar32 >>= fun opkSk =>
        let opkPk := P_a3.x25519Base opkSk
        pure (((.pkResp opkPk, (stepWkgMirrorNonInit σ (.genOPK u j o) (.pkResp opkPk),
          CryptoVerification.E2E.bhDrvMirror ds₂ (.genOPK u j o) (.pkResp opkPk))),
          { kst₂ with opkEntries := ((u.val, j.val, o.val),
            { opkSk := opkSk, opkPk := opkPk, consumed := false }) :: kst₂.opkEntries }), []) := by
    rw [rhsFusedImpl_run_a3]
    unfold wkgHandle
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hσ_prin]
    by_cases hp : (!kst₂.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [hp, ↓reduceIte, StateT.run_pure, rhs_sim_pure_a3, pure_bind]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      simp only [rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inl (.inl (.inr (.genOPK u j o))))).run ds₂).run kst₂).run =
          if kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then pure (((.noneResp, ds₂), kst₂), [])
          else SignalPqxdh.sampleScalar32 >>= fun opkSk =>
            let opkPk := P_a3.x25519Base opkSk
            pure (((.pkResp opkPk, CryptoVerification.E2E.bhDrvMirror ds₂ (.genOPK u j o) (.pkResp opkPk)),
              { kst₂ with opkEntries := ((u.val, j.val, o.val),
                { opkSk := opkSk, opkPk := opkPk, consumed := false }) :: kst₂.opkEntries }), []) := by
        change (((liftQueryImplStateT2 (n :=
          CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.genOPK u j o)).run ds₂).run kst₂).run = _
        rw [liftQueryImplStateT2_run_a3]
        unfold CryptoVerification.E2E.bhDrvKeyInd SignalPqxdh.pqxdhKeyIndImpl
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_modify, StateT.run_pure,
          pure_bind, bind_assoc]
        by_cases ho : kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true <;>
          (simp only [ho, Bool.false_eq_true, ↓reduceIte]; rfl)
      rw [hcli]
      by_cases ho : kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true
      · simp only [ho, ↓reduceIte, StateT.run_set, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
          stepWkgMirrorNonInit, translateKeyIndRUp]
      · simp only [ho, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, StateT.run_set, StateT.run_pure,
          rhs_sim_pure_a3, List.nil_append, translateKeyIndRUp]
  rw [hL, hR]
  by_cases ho : kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true
  · by_cases hp : (!kst₂.principals.any (fun (idx, _) => idx == u.val)) = true <;>
      simp only [ho, hp, Bool.false_eq_true, ↓reduceIte,
        pure_bind] <;> exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  · by_cases hp : (!kst₂.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [ho, hp, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
    · have ho_f : kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false := Bool.eq_false_iff.mpr ho
      simp only [ho, hp, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine sampleScalar32_bind_congr_a3 fun opkSk hopk_len => ?_
      simp only [pure_bind, modelPrimsWithKeygen_x25519Base_clamp32_a3 hP opkSk]
      set opkPk := P_a3.x25519Base opkSk
      set oEntry₂ : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      set kst₂' : SignalPqxdh.KeyIndState S :=
        { kst₂ with opkEntries := ((u.val, j.val, o.val), oEntry₂) :: kst₂.opkEntries }
      refine hcont _ _ _ _ _ _ [] { hRel with
        hkst := by
          unfold liftKst liftOpkEntry
          dsimp only
          rfl,
        hopks := by
          dsimp only [kgModDrvMirror, CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
          rw [hRel.hopks],
        hopks_σ := by
          dsimp only [stepWkgMirrorNonInit, CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
          rw [hRel.hopks_σ],
        hinstRel := fun idx hidx => by
          obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
          exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩,
        hdata := { hRel.hdata with
          hopk_wf := fun o' ho' => by
            rcases List.mem_cons.mp ho' with rfl | htl
            exact ⟨hopk_len, rfl⟩
            exact hRel.hdata.hopk_wf o' htl,
          hopks_mem := fun u' j' o' pk' hm => by
            dsimp only [CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror, kst₂'] at hm ⊢
            rcases List.mem_cons.mp hm with h1 | htl
            · cases h1
              exact ⟨oEntry₂, by simp, rfl⟩
            · obtain ⟨e, hf, hpk⟩ := hRel.hdata.hopks_mem u' j' o' pk' htl
              exact ⟨e, by simp [list_find?_cons_ne_of_any_false ho_f hf, hf], hpk⟩ } }

private theorem hopA3_ki_initiate_core (hP : CryptoWellFormedPrimitivesδ P_a3)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bnd : SignalPqxdh.PreKeyBundleInput)
    (kq : SignalPqxdh.KeyIndQuery S)
    (hkq : (∃ i, sid = .sendOPK u i ∧ kq = .initiateOPK u i bnd) ∨ (∃ i,
      sid = .sendNoOPK u i ∧ kq = .initiateNoOPK u i bnd))
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr kq)))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr kq)))).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  set bnd0 := shiftBundleDown bnd
  have hbnd_up : shiftBundleUp bnd0 = bnd := shiftBundleUp_down_a3 bnd
  have hik_ok : CryptoVerification.E2E.bhDrvInitiateIkOk P_a3 ds₁.toModelDriverBase bnd =
      CryptoVerification.E2E.bhDrvInitiateIkOk P_a3 ds₂.toModelDriverBase bnd0 := by
    unfold CryptoVerification.E2E.bhDrvInitiateIkOk
    rw [hRel.hprins]
    rfl
  have hinit_prin : CryptoVerification.E2E.bhDrvSessionInitPrin? sid = some u := by
    rcases hkq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  have hmir_hdr : ∀ hdr0 : SignalPqxdh.HandshakeHdr,
      kgModDrvMirror ds₁ kq (.hdrResp (shiftHdrUp hdr0)) =
        { ds₁ with toModelDriverBase := { ds₁.toModelDriverBase with sends := (sid, bnd, shiftHdrUp hdr0) :: ds₁.sends } } ∧
      CryptoVerification.E2E.bhDrvMirror ds₂ (translateKeyIndQDown kq) (.hdrResp hdr0) =
        { ds₂ with toModelDriverBase := { ds₂.toModelDriverBase with sends := (sid, bnd0, hdr0) :: ds₂.sends } } ∧
      stepWkgMirrorNonInit σ (translateKeyIndQDown kq) (.hdrResp hdr0) =
        { σ with sends := (sid, bnd0, hdr0) :: σ.sends } := fun _ => by
    rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have hmir_none : kgModDrvMirror ds₁ kq .noneResp = ds₁ ∧
      CryptoVerification.E2E.bhDrvMirror ds₂ (translateKeyIndQDown kq) .noneResp = ds₂ ∧
      stepWkgMirrorNonInit σ (translateKeyIndQDown kq) .noneResp = σ := by
    rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  let bad := (match (generalizing := false) kq with | .initiateOPK _ _ _ => bnd0.opkB?.isNone | .initiateNoOPK _ _ _ => bnd0.opkB?.isSome | _ => false) || !CryptoVerification.E2E.bhDrvInitiateIkOk P_a3 ds₂.toModelDriverBase bnd0
  have hL_red : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
    some b) (.inl (.inl (.inr kq)))).run ds₁).run (liftKst kst₂)).run =
      if bad then pure (((.noneResp, ds₁), liftKst kst₂), [])
      else (((kgModInitiateM S P_a3 sid u bnd).run ds₁).run (liftKst kst₂)).run >>= fun (((r, d1), k1), w) =>
        pure (((r, kgModDrvMirror d1 kq r), k1), w) := by
    dsimp only [bad]
    clear hmir_hdr hmir_none
    rcases hkq with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.initiateOPK u i bnd)).run ds₁).run (liftKst kst₂)).run = _
      unfold kgLazyDrvKeygenKiM
      simp only [st2_run_get_bind, hik_ok, show bnd.opkB?.isNone = bnd0.opkB?.isNone by simp [bnd0, shiftBundleDown]]
      split_ifs
      · simp [StateT.run_pure]
      · simp only [StateT.run_bind, kgWriterT_run_bind, StateT.run_modify, StateT.run_pure, kgWriterT_run_pure,
          map_eq_bind_pure_comp, Function.comp_def, pure_bind, List.append_nil]
    · change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.initiateNoOPK u i bnd)).run ds₁).run (liftKst kst₂)).run = _
      unfold kgLazyDrvKeygenKiM
      simp only [st2_run_get_bind, hik_ok, show bnd.opkB?.isSome = bnd0.opkB?.isSome by simp [bnd0, shiftBundleDown]]
      split_ifs
      · simp [StateT.run_pure]
      · simp only [StateT.run_bind, kgWriterT_run_bind, StateT.run_modify, StateT.run_pure, kgWriterT_run_pure,
          map_eq_bind_pure_comp, Function.comp_def, pure_bind, List.append_nil]
  have hR_red : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr kq)))).run (σ,
    ds₂)).run kst₂).run =
      if bad then pure (((.noneResp, (σ, ds₂)), kst₂), [])
      else (((CryptoVerification.E2E.bhRunInitiate S P_a3 sid u bnd0 false).run ds₂).run kst₂) >>= fun ((r0, d2), k2) =>
        pure (((translateKeyIndRUp r0, (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) r0,
          CryptoVerification.E2E.bhDrvMirror d2 (translateKeyIndQDown kq) r0)), k2), []) := by
    dsimp only [bad]
    clear hmir_hdr hmir_none
    rw [rhsFusedImpl_run_a3]
    rcases hkq with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · unfold wkgHandle
      simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inl (.inl (.inr (.initiateOPK u i bnd0))))).run ds₂).run kst₂).run =
          if bnd0.opkB?.isNone || !CryptoVerification.E2E.bhDrvInitiateIkOk P_a3 ds₂.toModelDriverBase bnd0 then
            pure (((.noneResp, ds₂), kst₂), [])
          else (((CryptoVerification.E2E.bhRunInitiate S P_a3 (.sendOPK u i) u bnd0 false).run ds₂).run kst₂) >>=
            fun ((r0, d2), k2) =>
            pure (((r0, CryptoVerification.E2E.bhDrvMirror d2 (.initiateOPK u i bnd0) r0), k2), []) := by
        change (((liftQueryImplStateT2 (n :=
          CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false)
          (.initiateOPK u i bnd0)).run ds₂).run kst₂).run = _
        rw [liftQueryImplStateT2_run_a3]
        unfold CryptoVerification.E2E.bhDrvKeyInd
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · simp [StateT.run_pure]
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
      rw [hcli]
      split_ifs
      · simp only [StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
          stepWkgMirrorNonInit, translateKeyIndRUp]
      · simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append]
        rfl
    · unfold wkgHandle
      simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
      have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
        some b)
          (.inl (.inl (.inr (.initiateNoOPK u i bnd0))))).run ds₂).run kst₂).run =
          if bnd0.opkB?.isSome || !CryptoVerification.E2E.bhDrvInitiateIkOk P_a3 ds₂.toModelDriverBase bnd0 then
            pure (((.noneResp, ds₂), kst₂), [])
          else (((CryptoVerification.E2E.bhRunInitiate S P_a3 (.sendNoOPK u i) u bnd0 false).run ds₂).run kst₂) >>=
            fun ((r0, d2), k2) =>
            pure (((r0, CryptoVerification.E2E.bhDrvMirror d2 (.initiateNoOPK u i bnd0) r0), k2), []) := by
        change (((liftQueryImplStateT2 (n :=
          CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false)
          (.initiateNoOPK u i bnd0)).run ds₂).run kst₂).run = _
        rw [liftQueryImplStateT2_run_a3]
        unfold CryptoVerification.E2E.bhDrvKeyInd
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · simp [StateT.run_pure]
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
      rw [hcli]
      split_ifs
      · simp only [StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
          stepWkgMirrorNonInit, translateKeyIndRUp]
      · simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append]
        rfl
  rw [hL_red, hR_red]
  by_cases hbad : bad = true
  · simp only [hbad, ↓reduceIte, pure_bind]
    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    unfold kgModInitiateM CryptoVerification.E2E.bhRunInitiate
    rw [st2_run_lift_get_bind]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
    have hused_eq : (liftKst kst₂).sessions.any (fun e => e.sid == sid) =
      kst₂.sessions.any (fun e => e.sid == sid) := by
      unfold liftKst
      simp [List.any_map, Function.comp_def, liftInitEntry]
    have hfind_eq : (liftKst kst₂).principals.find? (fun (idx, _) => idx == u.val) =
        (kst₂.principals.find? (fun (idx, _) => idx == u.val)).map fun (idx, e) => (idx, liftPrinEntry e) :=
      list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.principals
    have hfh_eq : SignalPqxdh.findHonestPrincipal P_a3 (liftKst kst₂).principals bnd.ikB =
        (SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB).map fun (idx, e) => (idx, liftPrinEntry e) :=
      findHonestPrincipal_liftKst P_a3 kst₂ bnd0.ikB
    have hhon_eq : (match SignalPqxdh.findHonestPrincipal P_a3 (liftKst kst₂).principals bnd.ikB with | some (_, e) => e.ikAPk == bnd.ikB | none => true) =
        (match SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with | some (_, e) => e.ikAPk == bnd0.ikB | none => true) := by
      rw [hfh_eq]
      cases SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB <;> rfl
    rw [hused_eq]
    by_cases hused : kst₂.sessions.any (fun e => e.sid == sid) = true
    · simp only [hused, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, hmir_none.1, hmir_none.2.1,
        hmir_none.2.2, translateKeyIndRUp]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
    · have hused_f : kst₂.sessions.any (fun e => e.sid == sid) = false := Bool.eq_false_iff.mpr hused
      simp only [hused, Bool.false_eq_true, ↓reduceIte, hfind_eq]
      cases hfp : kst₂.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
          simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind, hmir_none.1, hmir_none.2.1,
            hmir_none.2.2, translateKeyIndRUp]
          exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
      | some p =>
          rcases p with ⟨uIdx, uEntry⟩
          have hu_idx : uIdx = u.val := by simpa using List.find?_some hfp
          subst hu_idx
          have hkosk_eq : SignalPqxdh.koskBundleOk P_a3 (liftKst kst₂).principals (liftKst kst₂).spkBundles
              (liftKst kst₂).opkEntries (liftKst kst₂).advKeys bnd =
              SignalPqxdh.koskBundleOk P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries kst₂.advKeys bnd0 := by
            rw [← hbnd_up]
            exact koskBundleOk_liftKst P_a3 kst₂ bnd0
          simp only [Option.map_some, liftPrinEntry, hkosk_eq]
          have eq_ite : ∀ {α₁ α₂ : Type} {F : α₁ → ProbComp β} {G : α₂ → ProbComp β} {c₁ c₂ : Bool}
              {a₁ a₂ : α₁} {b₁ b₂ : α₂}, c₁ = c₂ → (c₂ = true → F a₁ = G b₁) → (c₂ = false → F a₂ = G b₂) →
              F (if c₁ then a₁ else a₂) = G (if c₂ then b₁ else b₂) := by
            intro _ _ _ _ c₁ c₂ _ _ _ _ hc ht hf
            rcases hc with rfl
            cases c₁ <;> [exact hf rfl; exact ht rfl]
          refine eq_ite
            (F := fun m : KgModDrvM S ℓ SignalPqxdh.KeyIndResponse =>
              (((m.run ds₁).run (liftKst kst₂)).run : ProbComp _) >>= fun x =>
                cont₁ x.1.1.1 (kgModDrvMirror x.1.1.2 kq x.1.1.1) x.1.2 x.2)
            (G := fun m : CryptoVerification.E2E.BHDrvM S ℓ SignalPqxdh.KeyIndResponse =>
              ((m.run ds₂).run kst₂ : ProbComp _) >>= fun x =>
                cont₂ (translateKeyIndRUp x.1.1)
                  (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) x.1.1,
                   CryptoVerification.E2E.bhDrvMirror x.1.2 (translateKeyIndQDown kq) x.1.1) x.2 [])
            (congrArg (!·) hhon_eq) ?_ ?_
          · intro _
            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, hmir_none.1, hmir_none.2.1, hmir_none.2.2,
              translateKeyIndRUp]
            exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
          · intro hhon_f
            have hhon_t :
              (match SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with | some (_, e) => e.ikAPk == bnd0.ikB | none => true) = true := by
              cases h : SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB <;> [rfl; simpa [h] using hhon_f]
            by_cases hkosk :
              (!(SignalPqxdh.koskBundleOk P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries kst₂.advKeys bnd0)) =
              true
            · simp only [hkosk, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, hmir_none.1,
                hmir_none.2.1, hmir_none.2.2, translateKeyIndRUp]
              exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
            simp only [hkosk, Bool.false_eq_true, ↓reduceIte]
            have hl_t :
              (liftM ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _) : StateT
              (SignalPqxdh.KeyIndState S) ProbComp _).run kst₂ =
                ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _) >>= fun t => pure (t, kst₂) := by
              change (StateT.lift ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)).run kst₂ = _
              rw [StateT.run_lift]
            rw [st2_run_lift_prob_bind]
            simp only [StateT.run_bind, StateT.run_lift, hl_t, bind_assoc, pure_bind]
            congr 1
            funext t_init
            have hsigPk_ikB := resolveSigPk_eq_ikB_a3 hRel.hdata hhon_t
            have hsig_eq :
              (P_a3.sigVerify (SignalPqxdh.resolveSigPk P_a3 (liftKst kst₂).principals bnd.ikB)
              (SignalPqxdh.encodeEC bnd.spkB) bnd.spkSig &&
                P_a3.sigVerify (SignalPqxdh.resolveSigPk P_a3 (liftKst kst₂).principals bnd.ikB)
                  (SignalPqxdh.encodeKEM bnd.pqspkB) bnd.pqspkSig) =
                (P_a3.sigVerify (SignalPqxdh.resolveSigPk P_a3 kst₂.principals bnd0.ikB)
                  (SignalPqxdh.encodeEC bnd0.spkB) bnd0.spkSig &&
                P_a3.sigVerify (SignalPqxdh.resolveSigPk P_a3 kst₂.principals bnd0.ikB)
                  (SignalPqxdh.encodeKEM bnd0.pqspkB) bnd0.pqspkSig) := by
              rw [show SignalPqxdh.resolveSigPk P_a3 (liftKst kst₂).principals bnd.ikB =
                SignalPqxdh.resolveSigPk P_a3 kst₂.principals bnd0.ikB from resolveSigPk_liftKst P_a3 kst₂ bnd0.ikB]
              rfl
            rw [hsig_eq]
            by_cases hsig :
              (!(P_a3.sigVerify (SignalPqxdh.resolveSigPk P_a3 kst₂.principals bnd0.ikB)
              (SignalPqxdh.encodeEC bnd0.spkB) bnd0.spkSig &&
                P_a3.sigVerify (SignalPqxdh.resolveSigPk P_a3 kst₂.principals bnd0.ikB)
                  (SignalPqxdh.encodeKEM bnd0.pqspkB) bnd0.pqspkSig)) = true
            · simp only [hsig, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, hmir_none.1,
                hmir_none.2.1, hmir_none.2.2, translateKeyIndRUp]
              exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
            · have hsig_t : P_a3.sigVerify bnd0.ikB (SignalPqxdh.encodeEC bnd0.spkB) bnd0.spkSig = true ∧
                  P_a3.sigVerify bnd0.ikB (SignalPqxdh.encodeKEM bnd0.pqspkB) bnd0.pqspkSig = true := by
                rw [hsigPk_ikB] at hsig
                exact (Bool.and_eq_true _ _).mp
                  (by cases h : (P_a3.sigVerify bnd0.ikB _ _ && P_a3.sigVerify bnd0.ikB _ _) <;> [simp [h] at hsig; rfl])
              simp only [hsig, Bool.false_eq_true, ↓reduceIte,
                show P_a3.kemEncaps bnd.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) =
                P_a3.kemEncaps bnd0.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) from rfl]
              cases hkem : P_a3.kemEncaps bnd0.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
              | none =>
                  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, hmir_none.1, hmir_none.2.1,
                    hmir_none.2.2, translateKeyIndRUp]
                  exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
              | some ssCt =>
                  rcases ssCt with ⟨ss, kemCt⟩
                  have hdh4 : bnd.opkB?.map (fun (_,
                    opkPk) => P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) opkPk) =
                      bnd0.opkB?.map (fun (_,
                        opkPk) => P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) opkPk) := by
                    dsimp only [bnd0, shiftBundleDown]
                    cases bnd.opkB? <;> rfl
                  have hopk_snd : bnd.opkB?.map Prod.snd = bnd0.opkB?.map Prod.snd := by
                    dsimp only [bnd0, shiftBundleDown]
                    cases bnd.opkB? <;> rfl
                  set hdr0 : SignalPqxdh.HandshakeHdr :=
                    { ikAPk := uEntry.ikAPk, ekAPk := P_a3.x25519Base (CryptoVerification.E2E.tapeEkASk t_init), spkId := bnd0.spkId, opkId? := bnd0.opkB?.map Prod.fst, pqspkId := bnd0.pqspkId, kemCt := kemCt }
                  have hhdr1_eq :
                    ({ ikAPk := uEntry.ikAPk, ekAPk := P_a3.x25519Base (CryptoVerification.E2E.tapeEkASk t_init), spkId := bnd.spkId, opkId? := bnd.opkB?.map Prod.fst, pqspkId := bnd.pqspkId, kemCt := kemCt } : SignalPqxdh.HandshakeHdr) = shiftHdrUp hdr0 := by
                    rw [← hbnd_up]
                    unfold shiftBundleUp shiftHdrUp
                    simp [hdr0, Option.map_map, Function.comp_def]
                  have hl_pure : ∀ (x : SignalPqxdh.DRKey × List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)),
                      (liftM (pure x : ProbComp _) : StateT (SignalPqxdh.KeyIndState S) ProbComp _).run kst₂ = pure (x,
                        kst₂) := fun x => by
                    change (StateT.lift (pure x : ProbComp _)).run kst₂ = _
                    rw [StateT.run_lift, pure_bind]
                  simp only [modelPrimsWithKeygen_x25519_clamp32_a3 hP uEntry.secIKA0 bnd0.spkB, hdh4,
                    show bnd.ikB = bnd0.ikB from rfl, show bnd.spkB = bnd0.spkB from rfl, show bnd.pqspkB =
                      bnd0.pqspkB from rfl,
                    show (liftKst kst₂).roCache =
                      kst₂.roCache from rfl, SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte]
                  rw [st2_run_lift_prob_bind]
                  simp only [StateT.run_bind, StateT.run_lift, hl_pure, pure_bind, bind_assoc,
                    isHonestUncorruptedPeer_liftKst P_a3 kst₂ bnd0.ikB,
                    show SignalPqxdh.checkBundleProvenance P_a3 (liftKst kst₂).principals (liftKst kst₂).spkBundles
                      (liftKst kst₂).opkEntries bnd =
                      SignalPqxdh.checkBundleProvenance P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries
                        bnd0 by rw [← hbnd_up]; exact checkBundleProvenance_liftKst P_a3 kst₂ bnd0,
                    hopk_snd, hhdr1_eq]
                  set drKeyReal := P_a3.hkdfDerive96 (SignalPqxdh.buildSecrets (P_a3.x25519 uEntry.secIKA0 bnd0.spkB)
                    (P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) bnd0.ikB)
                    (P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) bnd0.spkB)
                    (bnd0.opkB?.map fun (_, opkPk) => P_a3.x25519 (CryptoVerification.E2E.tapeEkASk t_init) opkPk) ss)
                  set prov :=
                    SignalPqxdh.checkBundleProvenance P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries bnd0
                  set sessEntry0 : SignalPqxdh.KeyIndInitiatorEntry S :=
                    { sid := sid, honestPeer := SignalPqxdh.isHonestUncorruptedPeer P_a3 kst₂.principals bnd0.ikB,
                      peerIkPk := bnd0.ikB, peerSpkPk := bnd0.spkB, peerOpkPk? := bnd0.opkB?.map Prod.snd,
                      peerPqspkPk := bnd0.pqspkB, spkHonest := prov.1, opkHonest := prov.2.1, pqspkHonest := prov.2.2,
                      ekASk := CryptoVerification.E2E.tapeEkASk t_init,
                      fresh := (SignalPqxdh.isHonestUncorruptedPeer P_a3 kst₂.principals bnd0.ikB).isSome,
                      drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr0, tested := false }
                  have hstep_dr : ∀ drKeyRand : SignalPqxdh.DRKey,
                      let kst₂' : SignalPqxdh.KeyIndState S :=
                        { kst₂ with sessions := { sessEntry0 with drKeyRand := drKeyRand } :: kst₂.sessions, roCache := kst₂.roCache }
                      let ds₁_t : KgModDriverState S ℓ :=
                        { ds₁ with initTapes := (sid, u, bnd, t_init) :: ds₁.initTapes }
                      let ds₂_t : ModelDriverState S ℓ :=
                        { ds₂ with initTapes := (sid, u, bnd0, t_init) :: ds₂.initTapes }
                      match SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                      | some _ => cont₁ (.hdrResp (shiftHdrUp hdr0)) (kgModDrvMirror ds₁_t kq (.hdrResp
                          (shiftHdrUp hdr0))) (liftKst kst₂') [] =
                          cont₂ (.hdrResp (shiftHdrUp hdr0))
                            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) (.hdrResp hdr0),
                            CryptoVerification.E2E.bhDrvMirror ds₂_t (translateKeyIndQDown kq) (.hdrResp hdr0)) kst₂' []
                      | none => cont₁ (.initUnfreshResp drKeyReal (shiftHdrUp hdr0)) (kgModDrvMirror ds₁_t kq
                          (.initUnfreshResp drKeyReal (shiftHdrUp hdr0))) (liftKst kst₂') [] =
                          cont₂ (.initUnfreshResp drKeyReal (shiftHdrUp hdr0))
                            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) (.initUnfreshResp drKeyReal hdr0),
                            CryptoVerification.E2E.bhDrvMirror ds₂_t (translateKeyIndQDown kq)
                              (.initUnfreshResp drKeyReal hdr0)) kst₂' [] := by
                    intro drKeyRand kst₂' ds₁_t ds₂_t
                    have htapes' : ∀ x ∈ (sid, u, bnd0,
                      t_init) :: ds₂.initTapes, kst₂'.sessions.any (fun e => e.sid == x.1) = true := fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | htl
                      · simp [kst₂', sessEntry0]
                      · simp [kst₂', hRel.hdata.htapes_sess x htl]
                    have hsends_old : ∀ x ∈ ds₂.sends, ∃ u_i t_i, ((sid, u, bnd0,
                      t_init) :: ds₂.initTapes).find? (fun (s, _, _, _) => s == x.1) = some (x.1, u_i, x.2.1, t_i) ∧
                        CryptoVerification.E2E.bhDrvSessionInitPrin? x.1 = some u_i ∧ (∃ pe,
                          kst₂'.principals.find? (fun (idx, _) => idx == u_i.val) = some (u_i.val,
                          pe) ∧ x.2.2.ikAPk = pe.ikAPk) ∧
                        x.2.2.ekAPk = P_a3.x25519Base (CryptoVerification.E2E.tapeEkASk t_i) ∧ x.2.2.spkId =
                          x.2.1.spkId ∧ x.2.2.pqspkId = x.2.1.pqspkId ∧
                        x.2.2.opkId? = x.2.1.opkB?.map Prod.fst ∧ (∃ ss',
                          P_a3.kemEncaps x.2.1.pqspkB (CryptoVerification.E2E.tapeKemCoins t_i) = some (ss',
                          x.2.2.kemCt)) ∧
                        P_a3.sigVerify x.2.1.ikB (SignalPqxdh.encodeEC x.2.1.spkB) x.2.1.spkSig = true ∧
                        P_a3.sigVerify x.2.1.ikB (SignalPqxdh.encodeKEM x.2.1.pqspkB) x.2.1.pqspkSig = true :=
                          fun x hx => by
                      obtain ⟨ui, ti, htf, hrest⟩ := hRel.hdata.hsends_wf x hx
                      have hne : (sid == x.1) = false := by
                        by_contra h
                        have heq : sid = x.1 := beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h)
                        subst heq
                        have h1 := hRel.hdata.htapes_sess _ (List.mem_of_find?_eq_some htf)
                        rw [hused_f] at h1
                        cases h1
                      exact ⟨ui, ti, by simp [hne, htf], hrest⟩
                    cases SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                    | some _ =>
                        have hrel' : HopA3Rel S ℓ qStart qRem (kgModDrvMirror ds₁_t kq (.hdrResp (shiftHdrUp hdr0)))
                          (liftKst kst₂')
                            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) (.hdrResp hdr0))
                            (CryptoVerification.E2E.bhDrvMirror ds₂_t (translateKeyIndQDown kq)
                              (.hdrResp hdr0)) kst₂' := by
                          have hm1 : kgModDrvMirror ds₁_t kq (.hdrResp (shiftHdrUp hdr0)) =
                            { ds₁_t with toModelDriverBase := { ds₁_t.toModelDriverBase with sends := (sid, bnd, shiftHdrUp hdr0) :: ds₁_t.sends } } := by
                            rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
                          have hm2 : CryptoVerification.E2E.bhDrvMirror ds₂_t (translateKeyIndQDown kq)
                            (.hdrResp hdr0) =
                            { ds₂_t with toModelDriverBase := { ds₂_t.toModelDriverBase with sends := (sid, bnd0, hdr0) :: ds₂_t.sends } } := by
                            rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
                          rw [hm1, hm2, (hmir_hdr hdr0).2.2]
                          exact { hRel with
                            hkst := rfl
                            hsends := by simp [ds₁_t, ds₂_t, hRel.hsends, hbnd_up]
                            hsends_σ := by simp [ds₂_t, hRel.hsends_σ]
                            hinitTapes := by simp [ds₁_t, ds₂_t, hRel.hinitTapes, hbnd_up]
                            hinstRel := fun idx hidx => by
                              obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                              exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
                            hdata := { hRel.hdata with
                              htapes_sess := htapes'
                              hsends_wf := fun x hx => by
                                rcases List.mem_cons.mp hx with rfl | htl
                                · exact ⟨u, t_init, by simp [ds₂_t], hinit_prin, ⟨uEntry, hfp, rfl⟩, rfl, rfl, rfl, rfl, ⟨ss, hkem⟩, hsig_t.1, hsig_t.2⟩
                                · exact hsends_old x htl } }
                        exact hcont _ _ _ _ _ _ [] hrel'
                    | none =>
                        have hrel' : HopA3Rel S ℓ qStart qRem
                          (kgModDrvMirror ds₁_t kq (.initUnfreshResp drKeyReal (shiftHdrUp hdr0))) (liftKst kst₂')
                            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) (.initUnfreshResp drKeyReal hdr0))
                            (CryptoVerification.E2E.bhDrvMirror ds₂_t (translateKeyIndQDown kq)
                              (.initUnfreshResp drKeyReal hdr0)) kst₂' := by
                          have hm1 : kgModDrvMirror ds₁_t kq (.initUnfreshResp drKeyReal (shiftHdrUp hdr0)) =
                            ds₁_t := by
                            rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
                          have hm2 : CryptoVerification.E2E.bhDrvMirror ds₂_t (translateKeyIndQDown kq)
                            (.initUnfreshResp drKeyReal hdr0) = ds₂_t := by
                            rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
                          have hmσ : stepWkgMirrorNonInit σ (translateKeyIndQDown kq)
                            (.initUnfreshResp drKeyReal hdr0) = σ := by
                            rcases hkq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
                          rw [hm1, hm2, hmσ]
                          exact { hRel with
                            hkst := rfl
                            hinitTapes := by simp [ds₁_t, ds₂_t, hRel.hinitTapes, hbnd_up]
                            hinstRel := fun idx hidx => by
                              obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                              exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
                            hdata := { hRel.hdata with htapes_sess := htapes', hsends_wf := hsends_old } }
                        exact hcont _ _ _ _ _ _ [] hrel'
                  have hprk := keyIndPartnerRandKey?_liftKst P_a3 kst₂ sessEntry0
                  conv_lhs at hprk => dsimp only [liftInitEntry, sessEntry0]
                  rw [hprk]
                  cases SignalPqxdh.keyIndPartnerRandKey? P_a3 kst₂.respSessions sessEntry0 with
                  | some dk =>
                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify, pure_bind,
                        bind_assoc,
                        findHonestPrincipal_liftKst P_a3 kst₂ bnd0.ikB]
                      have hs := hstep_dr dk
                      cases hfh_r : SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                      | none =>
                        simp only [hfh_r, Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind,
                          translateKeyIndRUp] at hs ⊢
                        exact hs
                      | some _ =>
                        simp only [hfh_r, Option.map_some, StateT.run_pure, kgWriterT_run_pure, pure_bind,
                          translateKeyIndRUp] at hs ⊢
                        exact hs
                  | none =>
                      have hl_dk :
                        (liftM SignalPqxdh.sampleDRKey96 : StateT (SignalPqxdh.KeyIndState S) ProbComp _).run kst₂ =
                          SignalPqxdh.sampleDRKey96 >>= fun dk => pure (dk, kst₂) := by
                        change (StateT.lift SignalPqxdh.sampleDRKey96).run kst₂ = _
                        rw [StateT.run_lift]
                      rw [st2_run_lift_prob_bind]
                      simp only [StateT.run_bind, StateT.run_lift, hl_dk, StateT.run_set, StateT.run_modify,
                        bind_assoc, pure_bind,
                        findHonestPrincipal_liftKst P_a3 kst₂ bnd0.ikB]
                      congr 1
                      funext dk
                      have hs := hstep_dr dk
                      cases hfh_r : SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                      | none =>
                        simp only [hfh_r, Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind,
                          translateKeyIndRUp] at hs ⊢
                        exact hs
                      | some _ =>
                        simp only [hfh_r, Option.map_some, StateT.run_pure, kgWriterT_run_pure, pure_bind,
                          translateKeyIndRUp] at hs ⊢
                        exact hs

private theorem hopA3_ki_acceptOPK (hP : CryptoWellFormedPrimitivesδ P_a3)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr)
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr (.acceptOPK k j o hdr))))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr (.acceptOPK k j o hdr))))).run
      (σ, ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  set hdr0 := shiftHdrDown hdr; have hhdr_up : shiftHdrUp hdr0 = hdr := shiftHdrUp_down_a3 hdr
  have hik_ok : CryptoVerification.E2E.bhDrvAcceptIkOk ds₁.toModelDriverBase hdr =
    CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 := by
    unfold CryptoVerification.E2E.bhDrvAcceptIkOk
    rw [hRel.hprins]
    rfl
  have hopk_prom : CryptoVerification.E2E.keygenOpkRespPromoted ds₁.instMeta k j o =
    CryptoVerification.E2E.bhOpkRespPromoted ds₂.instMeta k j o :=
    list_any_iff_of_len (hRel.hmeta1_len.trans hRel.hmeta2_len.symm) fun idx hidx => by
      have hidx' : idx < ds₂.bhInsts.length := by
        have := hRel.hmeta1_len
        have := hRel.hmeta2_len
        omega
      obtain ⟨_, _, hI⟩ := hRel.hinstRel idx hidx'
      rw [hI.hrespPrin, hI.hrespSpkIdx, hI.hopkId_im]
      cases hoid : (ds₂.instMeta[idx]'(by have := hRel.hmeta2_len; omega)).instOpkId? with
      | none => simp
      | some id₂ =>
          have hlt := hI.hopkId_lt id₂ hoid
          have hadd : (id₂ + 1).toNat = id₂.toNat + 1 := by
            change (id₂.toNat + 1) % 2 ^ 32 = id₂.toNat + 1
            omega
          simp only [Option.map_some]
          congr 1
          exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, hadd]; omega)
  have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
      (.inl (.inl (.inr (.acceptOPK k j o hdr))))).run ds₁).run (liftKst kst₂)).run =
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 || CryptoVerification.E2E.bhOpkRespPromoted
        ds₂.instMeta k j o then
        pure (((.noneResp, ds₁), liftKst kst₂), [])
      else (((kgModAcceptOpkM S P_a3 k j o hdr).run ds₁).run (liftKst kst₂)).run >>= fun (((r, d1), k1), w) =>
        pure (((r, kgModDrvMirror d1 (.acceptOPK k j o hdr) r), k1), w) := by
    change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.acceptOPK k j o hdr)).run ds₁).run (liftKst kst₂)).run = _
    unfold kgLazyDrvKeygenKiM
    simp only [st2_run_get_bind, hik_ok, hopk_prom]
    split_ifs
    · simp [StateT.run_pure]
    · simp only [StateT.run_bind, kgWriterT_run_bind, StateT.run_modify, StateT.run_pure, kgWriterT_run_pure,
        map_eq_bind_pure_comp, Function.comp_def, pure_bind, List.append_nil]
  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
      (.inl (.inl (.inr (.acceptOPK k j o hdr))))).run (σ, ds₂)).run kst₂).run =
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 || CryptoVerification.E2E.bhOpkRespPromoted
        ds₂.instMeta k j o then
        pure (((.noneResp, (σ, ds₂)), kst₂), [])
      else ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.acceptOPK k j o hdr0)).run kst₂) >>= fun (r0, kst₂') =>
        pure (((translateKeyIndRUp r0, (σ, CryptoVerification.E2E.bhDrvMirror ds₂ (.acceptOPK k j o hdr0) r0)),
          kst₂'), []) := by
    rw [rhsFusedImpl_run_a3]
    unfold wkgHandle
    simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, rhs_sim_bind_a3,
      rhs_sim_query_a3]
    have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some b)
        (.inl (.inl (.inr (.acceptOPK k j o hdr0))))).run ds₂).run kst₂).run =
        if !CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 ||
          CryptoVerification.E2E.bhOpkRespPromoted ds₂.instMeta k j o then
          pure (((.noneResp, ds₂), kst₂), [])
        else ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.acceptOPK k j o hdr0)).run kst₂) >>= fun (r0, kst₂') =>
          pure (((r0, CryptoVerification.E2E.bhDrvMirror ds₂ (.acceptOPK k j o hdr0) r0), kst₂'), []) := by
      change (((liftQueryImplStateT2 (n :=
        CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false)
        (.acceptOPK k j o hdr0)).run ds₂).run kst₂).run = _
      rw [liftQueryImplStateT2_run_a3]
      unfold CryptoVerification.E2E.bhDrvKeyInd
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp [StateT.run_pure, StateT.run_lift, StateT.run_modify]
    rw [hcli]
    split_ifs <;>
      simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append,
        translateKeyIndRUp, stepWkgMirrorNonInit]
  rw [hL, hR]
  split_ifs
  · simp only [pure_bind]
    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  · unfold kgModAcceptOpkM SignalPqxdh.pqxdhKeyIndImpl
    rw [st2_run_lift_get_bind]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hopk_chk : (hdr.opkId? == some (UInt32.ofNat (o.val + 1))) = (hdr0.opkId? == some (UInt32.ofNat o.val)) := by
      cases ho : hdr.opkId? with
      | none => simp [hdr0, shiftHdrDown, ho]
      | some id =>
        simp only [hdr0, shiftHdrDown, ho, Option.map_some]
        exact u32_sub_one_eq_ofNat_iff_a3 id o.val |>.symm
    have hhdr_chk : (hdr.spkId == UInt32.ofNat (j.val + 1) && hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
          hdr.opkId? == some (UInt32.ofNat (o.val + 1)) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) =
        (hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val &&
          hdr0.opkId? == some (UInt32.ofNat o.val) && hdr0.ikAPk.length == 32 && hdr0.ekAPk.length == 32) := by
      rw [← u32_sub_one_eq_ofNat_iff_a3 hdr.spkId j.val, ← u32_sub_one_eq_ofNat_iff_a3 hdr.pqspkId j.val, hopk_chk]
      rfl
    rw [hhdr_chk]
    by_cases h1 : (!(hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val &&
        hdr0.opkId? == some (UInt32.ofNat o.val) && hdr0.ikAPk.length == 32 && hdr0.ekAPk.length == 32)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, show (liftKst kst₂).usedRecvOPK = kst₂.usedRecvOPK from rfl]
      by_cases hused : kst₂.usedRecvOPK.contains (k.val, j.val, o.val) = true
      · simp only [hused, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
        exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
      · simp only [hused, Bool.false_eq_true, ↓reduceIte, koskSenderOk_liftKst P_a3 kst₂ hdr0.ikAPk,
          show hdr.ikAPk = hdr0.ikAPk from rfl]
        by_cases hkosk : (!SignalPqxdh.koskSenderOk P_a3 kst₂.principals kst₂.advKeys hdr0.ikAPk) = true
        · simp only [hkosk, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
          exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
        · simp only [hkosk, Bool.false_eq_true, ↓reduceIte,
            show (liftKst kst₂).principals.find? (fun (idx, _) => idx == k.val) =
              (kst₂.principals.find? (fun (idx, _) => idx == k.val)).map (fun (idx, e) => (idx, liftPrinEntry e)) from
              list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.principals]
          cases kst₂.principals.find? (fun (idx, _) => idx == k.val) with
          | none =>
            simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
            exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
          | some pk =>
              rcases pk with ⟨_, kEntry⟩
              simp only [Option.map_some, liftPrinEntry,
                show (liftKst kst₂).spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) =
                  (kst₂.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map (fun (idx, e) => (idx,
                    liftSpkEntry e)) from
                  list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.spkBundles]
              cases kst₂.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
              | none =>
                simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
              | some pb =>
                  rcases pb with ⟨_, bEntry⟩
                  simp only [Option.map_some, liftSpkEntry,
                    show (liftKst kst₂).opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) =
                      (kst₂.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))).map (fun (idx,
                        e) => (idx, liftOpkEntry e)) from
                      list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.opkEntries]
                  cases kst₂.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
                  | none =>
                    simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
                  | some po =>
                      rcases po with ⟨_, oEntry⟩
                      simp only [Option.map_some, liftOpkEntry]
                      by_cases hcons : oEntry.consumed = true
                      · simp only [hcons, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind,
                          translateKeyIndRUp]
                        exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
                      · simp only [hcons, Bool.false_eq_true, ↓reduceIte]
                        have hcm_eq : SignalPqxdh.checkAndMarkKyberBaseKeySeen
                          (liftKst kst₂).seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk =
                            ((SignalPqxdh.checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId
                              hdr0.spkId hdr0.ekAPk).1,
                             (SignalPqxdh.checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId
                               hdr0.spkId hdr0.ekAPk).2.map
                               fun (u', pq, s, ek) => (u', pq + 1, s + 1,
                                 ek)) := by rw [← hhdr_up]; exact checkAndMarkKyberBaseKeySeen_liftKst _ _ _ _ _
                        set cm :=
                          SignalPqxdh.checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId
                          hdr0.spkId hdr0.ekAPk
                        let inp0 : SignalPqxdh.AcceptKeysInput := {
                          ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                          opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
                          trustedPeer := true, replayOk := cm.1, hdr := hdr0 }
                        have hacc_eq := model_acceptKeys_clamp_shift_a3 hP inp0
                        simp only [inp0, Option.map_some] at hacc_eq
                        rw [hhdr_up] at hacc_eq
                        rw [hcm_eq, hacc_eq]
                        cases SignalPqxdh.Model.acceptKeys P_a3
                          { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := cm.1, hdr := hdr0 } with
                        | none =>
                          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                          exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
                        | some _ =>
                            rw [show P_a3.kemDecaps bEntry.pqspkSk hdr.kemCt =
                              P_a3.kemDecaps bEntry.pqspkSk hdr0.kemCt from rfl]
                            cases hdec : P_a3.kemDecaps bEntry.pqspkSk hdr0.kemCt with
                            | none =>
                              simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                              exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
                            | some ss =>
                                have hl_pure : ∀ (x : SignalPqxdh.DRKey × List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)),
                                    (liftM (pure x : ProbComp _) : StateT
                                      (SignalPqxdh.KeyIndState S) ProbComp _).run kst₂ = pure (x, kst₂) := fun x => by
                                  change (StateT.lift (pure x : ProbComp _)).run kst₂ = _
                                  rw [StateT.run_lift, pure_bind]
                                simp only [show hdr.ekAPk = hdr0.ekAPk from rfl,
                                  modelPrimsWithKeygen_x25519_clamp32_a3 hP bEntry.spkSk hdr0.ikAPk,
                                  modelPrimsWithKeygen_x25519_clamp32_a3 hP kEntry.secIKA0 hdr0.ekAPk,
                                  modelPrimsWithKeygen_x25519_clamp32_a3 hP bEntry.spkSk hdr0.ekAPk,
                                  modelPrimsWithKeygen_x25519_clamp32_a3 hP oEntry.opkSk hdr0.ekAPk,
                                  show (liftKst kst₂).roCache =
                                    kst₂.roCache from rfl, SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte]
                                rw [st2_run_lift_prob_bind, pure_bind, st2_run_lift_set_bind]
                                simp only [findHonestPrincipal_liftKst P_a3 kst₂ hdr0.ikAPk,
                                  Option.isSome_map, StateT.run_bind, StateT.run_set, bind_assoc, hl_pure, pure_bind]
                                set drKey :=
                                  P_a3.hkdfDerive96 (SignalPqxdh.buildSecrets (P_a3.x25519 bEntry.spkSk hdr0.ikAPk)
                                  (P_a3.x25519 kEntry.secIKA0 hdr0.ekAPk) (P_a3.x25519 bEntry.spkSk hdr0.ekAPk)
                                    (some (P_a3.x25519 oEntry.opkSk hdr0.ekAPk)) ss)
                                set opkEntries₂' := kst₂.opkEntries.map fun (idx, e) => if idx == (k.val, j.val,
                                  o.val) then (idx, { e with consumed := true }) else (idx, e)
                                set kst₂_mid : SignalPqxdh.KeyIndState S :=
                                  { kst₂ with opkEntries := opkEntries₂', usedRecvOPK := (k.val, j.val, o.val) :: kst₂.usedRecvOPK, seenKyberBaseKeys := cm.2, roCache := kst₂.roCache }
                                have hmid_eq : ({ liftKst kst₂ with
                                    opkEntries := (liftKst kst₂).opkEntries.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                                    usedRecvOPK := (k.val, j.val, o.val) :: kst₂.usedRecvOPK,
                                    seenKyberBaseKeys := cm.2.map fun x => (x.1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2),
                                    roCache := kst₂.roCache } : SignalPqxdh.KeyIndState S) = liftKst kst₂_mid := by
                                  unfold liftKst
                                  dsimp only [kst₂_mid, opkEntries₂']
                                  congr 1
                                  exact list_map_lift_upd (fun x : (ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry => (x.1,
                                    liftOpkEntry x.2))
                                    (fun x => x.1 == (k.val, j.val, o.val))
                                    (fun x => (x.1,
                                      { x.2 with consumed := true })) (fun _ => rfl) (fun _ => rfl) kst₂.opkEntries
                                set rEntry0 : SignalPqxdh.KeyIndRespEntry S :=
                                  { sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr0, senderHonest := (SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk).isSome, drKeyReal := drKey, drKeyRand := drKey }
                                rw [hmid_eq, show ({ sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := (SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk).isSome, drKeyReal := drKey, drKeyRand := drKey } : SignalPqxdh.KeyIndRespEntry S) = liftRespEntry rEntry0 by unfold liftRespEntry; simp [rEntry0, hhdr_up],
                                  kgWriterT_run_bind, st2_run_lift_liftStateT_a3, recordKeyIndResp_liftKst P_a3 rEntry0 kst₂_mid]
                                simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
                                refine recordKeyIndResp_bind_congr_a3 P_a3 rEntry0 kst₂_mid fun dk => ?_
                                set kst₂' : SignalPqxdh.KeyIndState S :=
                                  { kst₂_mid with respSessions := { rEntry0 with drKeyRand := dk } :: kst₂_mid.respSessions }
                                have hrel' : HopA3Rel S ℓ qStart qRem
                                  { ds₁ with consumedOpks := (k, j, o) :: ds₁.consumedOpks } (liftKst kst₂') σ
                                  { ds₂ with consumedOpks := (k, j, o) :: ds₂.consumedOpks } kst₂' :=
                                  { hRel with
                                    hkst := rfl
                                    hconsumedOpks := by simp [hRel.hconsumedOpks]
                                    hinstRel := fun idx hidx => by
                                      obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                                      exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
                                    hdata := { hRel.hdata with
                                      hopk_wf := fun o' ho' => by
                                        rcases List.mem_map.mp ho' with ⟨⟨idx, e⟩, hm, rfl⟩
                                        have hwf := hRel.hdata.hopk_wf (idx, e) hm
                                        dsimp only
                                        split_ifs <;> exact hwf
                                      hopks_mem := fun u' j' o' pk' hm => by
                                        obtain ⟨e, hf, hpk⟩ := hRel.hdata.hopks_mem u' j' o' pk' hm
                                        dsimp only [kst₂', kst₂_mid, opkEntries₂']
                                        have hfm : (kst₂.opkEntries.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).find? (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) =
                                            some ((u'.val, j'.val, o'.val), if (u'.val, j'.val, o'.val) == (k.val,
                                              j.val, o.val) then { e with consumed := true } else e) := by
                                          refine (list_find?_map_pred _ _ (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) (fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl) kst₂.opkEntries).trans ?_
                                          rw [hf]
                                          simp only [Option.map_some]
                                          split_ifs <;> rfl
                                        refine ⟨_, hfm, ?_⟩; split_ifs <;> exact hpk } }
                                cases SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk <;>
                                  simp only [Option.map_some, Option.map_none, StateT.run_pure, kgWriterT_run_pure,
                                    pure_bind, translateKeyIndRUp,
                                    kgModDrvMirror, CryptoVerification.E2E.bhDrvMirror,
                                      CryptoVerification.E2E.bhBaseMirror] <;> exact hcont _ _ _ _ _ _ [] hrel'

private theorem hopA3_ki_acceptNoOPK (hP : CryptoWellFormedPrimitivesδ P_a3)
    (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk) (hdr : SignalPqxdh.HandshakeHdr)
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr (.acceptNoOPK k j rIdx hdr))))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
      (.acceptNoOPK k j rIdx hdr))))).run (σ, ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  set hdr0 := shiftHdrDown hdr; have hhdr_up : shiftHdrUp hdr0 = hdr := shiftHdrUp_down_a3 hdr
  have hik_ok : CryptoVerification.E2E.bhDrvAcceptIkOk ds₁.toModelDriverBase hdr =
    CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 := by
    unfold CryptoVerification.E2E.bhDrvAcceptIkOk
    rw [hRel.hprins]
    rfl
  have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b)
      (.inl (.inl (.inr (.acceptNoOPK k j rIdx hdr))))).run ds₁).run (liftKst kst₂)).run =
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 then pure (((.noneResp, ds₁),
        liftKst kst₂), [])
      else (((kgModAcceptNoOpkM S P_a3 k j rIdx hdr).run ds₁).run (liftKst kst₂)).run := by
    change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.acceptNoOPK k j rIdx hdr)).run ds₁).run (liftKst kst₂)).run = _
    unfold kgLazyDrvKeygenKiM
    simp only [st2_run_get_bind, hik_ok]
    split_ifs
    · simp [StateT.run_pure]
    · simp only [StateT.run_bind, kgWriterT_run_bind, StateT.run_modify, StateT.run_pure, kgWriterT_run_pure,
        map_eq_bind_pure_comp, Function.comp_def, pure_bind, List.append_nil]
      conv => lhs; arg 2; intro x; change (pure x : ProbComp _);
      exact bind_pure _
  have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
      (.inl (.inl (.inr (.acceptNoOPK k j rIdx hdr))))).run (σ, ds₂)).run kst₂).run =
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 then pure (((.noneResp, (σ, ds₂)),
        kst₂), [])
      else ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.acceptNoOPK k j rIdx hdr0)).run kst₂) >>= fun (r0, kst₂') =>
        pure (((translateKeyIndRUp r0, (σ, ds₂)), kst₂'), []) := by
    rw [rhsFusedImpl_run_a3]
    unfold wkgHandle
    simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, rhs_sim_bind_a3,
      rhs_sim_query_a3]
    have hcli : (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some b)
        (.inl (.inl (.inr (.acceptNoOPK k j rIdx hdr0))))).run ds₂).run kst₂).run =
        if !CryptoVerification.E2E.bhDrvAcceptIkOk ds₂.toModelDriverBase hdr0 then pure (((.noneResp, ds₂), kst₂), [])
        else ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.acceptNoOPK k j rIdx hdr0)).run kst₂) >>= fun (r0,
          kst₂') => pure (((r0, ds₂), kst₂'), []) := by
      change (((liftQueryImplStateT2 (n :=
        CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false)
        (.acceptNoOPK k j rIdx hdr0)).run ds₂).run kst₂).run = _
      rw [liftQueryImplStateT2_run_a3]
      unfold CryptoVerification.E2E.bhDrvKeyInd
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp [StateT.run_pure, StateT.run_lift, StateT.run_modify]
      rfl
    rw [hcli]
    split_ifs <;>
      simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append,
        translateKeyIndRUp, stepWkgMirrorNonInit]
  rw [hL, hR]
  split_ifs
  · simp only [pure_bind]
    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  · unfold kgModAcceptNoOpkM SignalPqxdh.pqxdhKeyIndImpl
    rw [st2_run_lift_get_bind]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hhdr_chk : (hdr.spkId == UInt32.ofNat (j.val + 1) && hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
          hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) =
        (hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val &&
          hdr0.opkId? == none && hdr0.ikAPk.length == 32 && hdr0.ekAPk.length == 32) := by
      rw [← u32_sub_one_eq_ofNat_iff_a3 hdr.spkId j.val, ← u32_sub_one_eq_ofNat_iff_a3 hdr.pqspkId j.val,
        show (hdr.opkId? == none) = (hdr0.opkId? == none) by cases h : hdr.opkId? <;> simp [hdr0, shiftHdrDown, h]]; rfl
    rw [hhdr_chk]
    by_cases h1 : (!(hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val &&
        hdr0.opkId? == none && hdr0.ikAPk.length == 32 && hdr0.ekAPk.length == 32)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, show (liftKst kst₂).usedRecvNoOPK = kst₂.usedRecvNoOPK from rfl]
      by_cases hused : kst₂.usedRecvNoOPK.contains (k.val, j.val, rIdx.val) = true
      · simp only [hused, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
        exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
      · simp only [hused, Bool.false_eq_true, ↓reduceIte, koskSenderOk_liftKst P_a3 kst₂ hdr0.ikAPk,
          show hdr.ikAPk = hdr0.ikAPk from rfl]
        by_cases hkosk : (!SignalPqxdh.koskSenderOk P_a3 kst₂.principals kst₂.advKeys hdr0.ikAPk) = true
        · simp only [hkosk, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
          exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
        · simp only [hkosk, Bool.false_eq_true, ↓reduceIte,
            show (liftKst kst₂).principals.find? (fun (idx, _) => idx == k.val) =
              (kst₂.principals.find? (fun (idx, _) => idx == k.val)).map (fun (idx, e) => (idx, liftPrinEntry e)) from
              list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.principals]
          cases kst₂.principals.find? (fun (idx, _) => idx == k.val) with
          | none =>
            simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
            exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
          | some pk =>
              rcases pk with ⟨_, kEntry⟩
              simp only [Option.map_some, liftPrinEntry,
                show (liftKst kst₂).spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) =
                  (kst₂.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map (fun (idx, e) => (idx,
                    liftSpkEntry e)) from
                  list_find?_map_pred _ _ _ (fun _ => rfl) kst₂.spkBundles]
              cases kst₂.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
              | none =>
                simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
              | some pb =>
                  rcases pb with ⟨_, bEntry⟩
                  simp only [Option.map_some, liftSpkEntry]
                  have hcm_eq : SignalPqxdh.checkAndMarkKyberBaseKeySeen
                    (liftKst kst₂).seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk =
                      ((SignalPqxdh.checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId
                        hdr0.spkId hdr0.ekAPk).1,
                       (SignalPqxdh.checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId
                         hdr0.spkId hdr0.ekAPk).2.map
                         fun (u', pq, s, ek) => (u', pq + 1, s + 1,
                           ek)) := by rw [← hhdr_up]; exact checkAndMarkKyberBaseKeySeen_liftKst _ _ _ _ _
                  set cm :=
                    SignalPqxdh.checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId hdr0.spkId
                    hdr0.ekAPk
                  let inp0 : SignalPqxdh.AcceptKeysInput := {
                    ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
                    opkBSk? := none, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := cm.1, hdr := hdr0 }
                  have hacc_eq := model_acceptKeys_clamp_shift_a3 hP inp0
                  simp only [inp0, Option.map_none] at hacc_eq
                  rw [hhdr_up] at hacc_eq
                  rw [hcm_eq, hacc_eq]
                  cases SignalPqxdh.Model.acceptKeys P_a3
                    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := cm.1, hdr := hdr0 } with
                  | none =>
                    simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                    exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
                  | some _ =>
                      rw [show P_a3.kemDecaps bEntry.pqspkSk hdr.kemCt =
                        P_a3.kemDecaps bEntry.pqspkSk hdr0.kemCt from rfl]
                      cases hdec : P_a3.kemDecaps bEntry.pqspkSk hdr0.kemCt with
                      | none =>
                        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
                        exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
                      | some ss =>
                          have hl_pure : ∀ (x : SignalPqxdh.DRKey × List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)),
                              (liftM (pure x : ProbComp _) : StateT (SignalPqxdh.KeyIndState S) ProbComp _).run kst₂ =
                                pure (x, kst₂) := fun x => by
                            change (StateT.lift (pure x : ProbComp _)).run kst₂ = _
                            rw [StateT.run_lift, pure_bind]
                          simp only [show hdr.ekAPk = hdr0.ekAPk from rfl,
                            modelPrimsWithKeygen_x25519_clamp32_a3 hP bEntry.spkSk hdr0.ikAPk,
                            modelPrimsWithKeygen_x25519_clamp32_a3 hP kEntry.secIKA0 hdr0.ekAPk,
                            modelPrimsWithKeygen_x25519_clamp32_a3 hP bEntry.spkSk hdr0.ekAPk,
                            show (liftKst kst₂).roCache =
                              kst₂.roCache from rfl, SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte]
                          rw [st2_run_lift_prob_bind, pure_bind, st2_run_lift_set_bind]
                          simp only [findHonestPrincipal_liftKst P_a3 kst₂ hdr0.ikAPk,
                            Option.isSome_map, StateT.run_bind, StateT.run_set, bind_assoc, hl_pure, pure_bind]
                          set drKey := P_a3.hkdfDerive96 (SignalPqxdh.buildSecrets (P_a3.x25519 bEntry.spkSk hdr0.ikAPk)
                            (P_a3.x25519 kEntry.secIKA0 hdr0.ekAPk) (P_a3.x25519 bEntry.spkSk hdr0.ekAPk) none ss)
                          set kst₂_mid : SignalPqxdh.KeyIndState S :=
                            { kst₂ with usedRecvNoOPK := (k.val, j.val, rIdx.val) :: kst₂.usedRecvNoOPK, seenKyberBaseKeys := cm.2, roCache := kst₂.roCache }
                          set rEntry0 : SignalPqxdh.KeyIndRespEntry S :=
                            { sid := .recvNoOPK k j rIdx, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr0, senderHonest := (SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk).isSome, drKeyReal := drKey, drKeyRand := drKey }
                          rw [show ({ liftKst kst₂ with usedRecvNoOPK := (k.val, j.val, rIdx.val) :: kst₂.usedRecvNoOPK, seenKyberBaseKeys := cm.2.map fun x => (x.1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2), roCache := kst₂.roCache } : SignalPqxdh.KeyIndState S) = liftKst kst₂_mid from rfl,
                            show ({ sid := .recvNoOPK k j rIdx, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := (SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk).isSome, drKeyReal := drKey, drKeyRand := drKey } : SignalPqxdh.KeyIndRespEntry S) = liftRespEntry rEntry0 by unfold liftRespEntry; simp [rEntry0, hhdr_up],
                            kgWriterT_run_bind, st2_run_lift_liftStateT_a3, recordKeyIndResp_liftKst P_a3 rEntry0 kst₂_mid]
                          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
                          refine recordKeyIndResp_bind_congr_a3 P_a3 rEntry0 kst₂_mid fun dk => ?_
                          set kst₂' : SignalPqxdh.KeyIndState S :=
                            { kst₂_mid with respSessions := { rEntry0 with drKeyRand := dk } :: kst₂_mid.respSessions }
                          have hrel' : HopA3Rel S ℓ qStart qRem ds₁ (liftKst kst₂') σ ds₂ kst₂' :=
                            { hRel with
                              hkst := rfl
                              hinstRel := fun idx hidx => by
                                obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                                exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
                              hdata := { hRel.hdata with hprin_wf := hRel.hdata.hprin_wf } }
                          cases SignalPqxdh.findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk <;>
                            simp only [Option.map_some, Option.map_none, StateT.run_pure, kgWriterT_run_pure,
                              pure_bind, translateKeyIndRUp] <;> exact hcont _ _ _ _ _ _ [] hrel'

private theorem hopA3_ki_step (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (kq : SignalPqxdh.KeyIndQuery S)
    (cont₁ : SignalPqxdh.KeyIndResponse → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) →
      ProbComp β)
    (cont₂ : SignalPqxdh.KeyIndResponse → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S →
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart qRem ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inl (.inr kq)))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr kq)))).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  cases kq with
  | initPrin u => exact hopA3_ki_initPrin run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP u cont₁ cont₂ hcont
  | genSPK u j =>
    exact hopA3_ki_genSPK run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hSetup hP u j cont₁ cont₂ hcont
  | genOPK u j o => exact hopA3_ki_genOPK run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP u j o cont₁ cont₂ hcont
  | initiateOPK u i bnd =>
    exact hopA3_ki_initiate_core run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP (.sendOPK u i) u bnd
      (.initiateOPK u i bnd) (Or.inl ⟨i, rfl, rfl⟩) cont₁ cont₂ hcont
  | initiateNoOPK u i bnd =>
    exact hopA3_ki_initiate_core run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP (.sendNoOPK u i) u bnd
      (.initiateNoOPK u i bnd) (Or.inr ⟨i, rfl, rfl⟩) cont₁ cont₂ hcont
  | acceptOPK k j o hdr =>
    exact hopA3_ki_acceptOPK run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP k j o hdr cont₁ cont₂ hcont
  | acceptNoOPK k j rIdx hdr =>
    exact hopA3_ki_acceptNoOPK run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP k j rIdx hdr cont₁ cont₂ hcont
  | testSession sid =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
        some b) (.inl (.inl (.inr (.testSession sid))))).run ds₁).run (liftKst kst₂)).run = pure (((.noneResp,
        ds₁), liftKst kst₂), []) := by
        change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.testSession sid)).run ds₁).run (liftKst kst₂)).run = _
        simp [kgLazyDrvKeygenKiM, StateT.run_pure]
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
        (.testSession sid))))).run (σ, ds₂)).run kst₂).run = pure (((.noneResp, (σ, ds₂)), kst₂), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle
        simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.testSession sid))))).run ds₂).run kst₂).run = pure (((.noneResp, ds₂),
          kst₂), []) by
          change (((liftQueryImplStateT2 (n := CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.testSession sid)).run ds₂).run kst₂).run = _; rw [liftQueryImplStateT2_run_a3]; simp [CryptoVerification.E2E.bhDrvKeyInd, StateT.run_pure]]
        simp only [StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
          stepWkgMirrorNonInit, translateKeyIndRUp]
      rw [hL, hR]
      simp only [pure_bind]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  | revealDhSecrets =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
        some b) (.inl (.inl (.inr .revealDhSecrets)))).run ds₁).run (liftKst kst₂)).run = pure (((.noneResp,
        ds₁), liftKst kst₂), []) := by
        change (((kgLazyDrvKeygenKiM S ℓ P_a3 .revealDhSecrets).run ds₁).run (liftKst kst₂)).run = _
        simp [kgLazyDrvKeygenKiM, StateT.run_pure]
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl
        (.inr .revealDhSecrets)))).run (σ, ds₂)).run kst₂).run = pure (((.noneResp, (σ, ds₂)), kst₂), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle
        simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr .revealDhSecrets)))).run ds₂).run kst₂).run = pure (((.noneResp, ds₂), kst₂), []) by
          change (((liftQueryImplStateT2 (n := CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) .revealDhSecrets).run ds₂).run kst₂).run = _; rw [liftQueryImplStateT2_run_a3]; simp [CryptoVerification.E2E.bhDrvKeyInd, StateT.run_pure]]
        simp only [StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
          stepWkgMirrorNonInit, translateKeyIndRUp]
      rw [hL, hR]
      simp only [pure_bind]
      exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  | roQuery secrets =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
        some b) (.inl (.inl (.inr (.roQuery secrets))))).run ds₁).run (liftKst kst₂)).run =
        pure (((.drKeyResp (P_a3.hkdfDerive96 secrets), ds₁), liftKst kst₂), []) := by
        change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.roQuery secrets)).run ds₁).run (liftKst kst₂)).run = _
        unfold kgLazyDrvKeygenKiM
        simp only [st2_run_lift_get_bind, st2_run_lift_prob_bind, SignalPqxdh.evalHkdfOrRo, st2_run_lift_set_bind,
          StateT.run_pure, kgWriterT_run_pure]
        rfl
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
        (.roQuery secrets))))).run (σ, ds₂)).run kst₂).run = pure (((.drKeyResp (P_a3.hkdfDerive96 secrets),
        (σ, ds₂)), kst₂), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle
        simp only [StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.roQuery secrets))))).run ds₂).run kst₂).run =
          pure (((.drKeyResp (P_a3.hkdfDerive96 secrets), ds₂), kst₂), []) by
          change (((liftQueryImplStateT2 (n :=
            CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.roQuery secrets)).run ds₂).run kst₂).run = _
          rw [liftQueryImplStateT2_run_a3]
          unfold CryptoVerification.E2E.bhDrvKeyInd SignalPqxdh.pqxdhKeyIndImpl
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, SignalPqxdh.evalHkdfOrRo, StateT.run_set, StateT.run_pure, pure_bind]; rfl]
        simp only [rhs_sim_pure_a3, pure_bind, List.nil_append]
      rw [hL, hR]
      simp only [pure_bind]
      exact hcont _ ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
  | corruptIK u =>
      have hno := bhNoOpkRespPromoted_eq_a3 hRel u
      by_cases hc : CryptoVerification.E2E.bhNoOpkRespPromoted ds₂.instMeta u = true
      · have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.corruptIK u))))).run ds₁).run (liftKst kst₂)).run = pure (((.noneResp,
          ds₁), liftKst kst₂), []) := by
          change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.corruptIK u)).run ds₁).run (liftKst kst₂)).run = _
          unfold kgLazyDrvKeygenKiM
          simp only [st2_run_get_bind, hno, hc, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure]
        have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
          (.corruptIK u))))).run (σ, ds₂)).run kst₂).run = pure (((.noneResp, (σ, ds₂)), kst₂), []) := by
          rw [rhsFusedImpl_run_a3]
          unfold wkgHandle
          simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
          rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
            some b) (.inl (.inl (.inr (.corruptIK u))))).run ds₂).run kst₂).run = pure (((.noneResp, ds₂), kst₂), []) by
            change (((liftQueryImplStateT2 (n :=
              CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.corruptIK u)).run ds₂).run kst₂).run = _
            rw [liftQueryImplStateT2_run_a3]; unfold CryptoVerification.E2E.bhDrvKeyInd; simp only [StateT.run_bind, StateT.run_get, hc, ↓reduceIte, StateT.run_pure, pure_bind]]
          simp only [StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, pure_bind, List.nil_append,
            stepWkgMirrorNonInit, translateKeyIndRUp]
        rw [hL, hR]
        simp only [pure_bind]
        exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
      · have hcf : CryptoVerification.E2E.bhNoOpkRespPromoted ds₂.instMeta u = false := Bool.eq_false_iff.mpr hc
        have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.corruptIK u))))).run ds₁).run (liftKst kst₂)).run =
            ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.corruptIK u)).run kst₂) >>= fun (r0, st₂') =>
              pure (((translateKeyIndRUp r0, kgModDrvMirror ds₁ (.corruptIK u) (translateKeyIndRUp r0)),
                liftKst st₂'), []) := by
          change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.corruptIK u)).run ds₁).run (liftKst kst₂)).run = _
          unfold kgLazyDrvKeygenKiM
          simp only [st2_run_get_bind, hno, hcf, Bool.false_eq_true, ↓reduceIte, st2_run_lift_liftStateT_bind,
            pqxdhKeyIndImpl_corruptIK_liftKst, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
              st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
        have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
          (.corruptIK u))))).run (σ, ds₂)).run kst₂).run =
            ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.corruptIK u)).run kst₂) >>= fun (r0, st₂') =>
              pure (((translateKeyIndRUp r0, (σ, CryptoVerification.E2E.bhDrvMirror ds₂ (.corruptIK u) r0)),
                st₂'), []) := by
          rw [rhsFusedImpl_run_a3]
          unfold wkgHandle
          simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
          rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
            some b) (.inl (.inl (.inr (.corruptIK u))))).run ds₂).run kst₂).run =
              ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.corruptIK u)).run kst₂) >>= fun (r0, st₂') =>
                pure (((r0, CryptoVerification.E2E.bhDrvMirror ds₂ (.corruptIK u) r0), st₂'), []) by
            change (((liftQueryImplStateT2 (n :=
              CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.corruptIK u)).run ds₂).run kst₂).run = _
            rw [liftQueryImplStateT2_run_a3]
            unfold CryptoVerification.E2E.bhDrvKeyInd
            simp only [StateT.run_bind, StateT.run_get, hcf, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]]
          simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append,
            stepWkgMirrorNonInit]
        rw [hL, hR]
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases kst₂.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp only [StateT.run_pure, pure_bind, translateKeyIndRUp]
          exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
        | some _ =>
            simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, translateKeyIndRUp]
            set prins' := kst₂.principals.map fun (idx, e) => if idx == u.val then (idx,
              { e with corrupted := true }) else (idx, e)
            have hfind_c : ∀ k, prins'.find? (fun (idx, _) => idx == k) = (kst₂.principals.find? (fun (idx,
              _) => idx == k)).map fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx,
              e) :=
              fun k => list_find?_map_pred _ _ _ (fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl) kst₂.principals
            refine hcont _ _ _ _ _ _ [] { hRel with
              hkst := rfl, hcorrPrins := by
                dsimp only [kgModDrvMirror, CryptoVerification.E2E.bhDrvMirror]
                rw [hRel.hcorrPrins],
              hinstRel := fun idx hidx => by
                obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩,
              hdata := { hRel.hdata with
                hprin_wf := fun p hp => by
                  rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hm, rfl⟩
                  have hwf := hRel.hdata.hprin_wf (idx, e) hm
                  dsimp only
                  split_ifs <;> exact hwf,
                hprins_any := fun u' => by
                  dsimp only [prins', CryptoVerification.E2E.bhDrvMirror, CryptoVerification.E2E.bhBaseMirror]
                  rw [List.any_map, hRel.hdata.hprins_any u']
                  congr 1
                  funext ⟨_, _⟩
                  dsimp only [Function.comp_apply]
                  split_ifs <;> rfl,
                hprins_mem := fun u' pk' hm => by
                  obtain ⟨e, hf, hpk⟩ := hRel.hdata.hprins_mem u' pk' hm
                  dsimp only
                  rw [hfind_c, hf]
                  simp only [Option.map_some]
                  split_ifs <;> exact ⟨_, rfl, hpk⟩,
                hspk_wf := fun b' hb' => by
                  obtain ⟨h1, h2, h3, h4, h5, h6, pe, hf, hv1, hv2⟩ := hRel.hdata.hspk_wf b' hb'
                  dsimp only
                  rw [hfind_c, hf]
                  simp only [Option.map_some]
                  split_ifs <;> exact ⟨h1, h2, h3, h4, h5, h6, _, rfl, hv1, hv2⟩,
                hsends_wf := fun x hx => by obtain ⟨ui, ti, h1, h2, ⟨pe, hf, hik⟩, hrest⟩ := hRel.hdata.hsends_wf x hx; refine ⟨ui, ti, h1, h2, ?_, hrest⟩; dsimp only; rw [hfind_c, hf]; simp only [Option.map_some]; split_ifs <;> exact ⟨_, rfl, hik⟩ } }
  | revealSpkSk u j =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
        some b) (.inl (.inl (.inr (.revealSpkSk u j))))).run ds₁).run (liftKst kst₂)).run =
          ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u j)).run kst₂) >>= fun (r0, st₂') =>
            pure (((translateKeyIndRUp r0, kgModDrvMirror ds₁ (.revealSpkSk u j) (translateKeyIndRUp r0)),
              liftKst st₂'), []) := by
        change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.revealSpkSk u j)).run ds₁).run (liftKst kst₂)).run = _
        unfold kgLazyDrvKeygenKiM
        simp only [st2_run_lift_liftStateT_bind, pqxdhKeyIndImpl_revealSpkSk_liftKst, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
        (.revealSpkSk u j))))).run (σ, ds₂)).run kst₂).run =
          ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u j)).run kst₂) >>= fun (r0, st₂') =>
            pure (((translateKeyIndRUp r0, (σ, CryptoVerification.E2E.bhDrvMirror ds₂ (.revealSpkSk u j) r0)),
              st₂'), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle
        simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.revealSpkSk u j))))).run ds₂).run kst₂).run =
            ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u j)).run kst₂) >>= fun (r0, st₂') =>
              pure (((r0, CryptoVerification.E2E.bhDrvMirror ds₂ (.revealSpkSk u j) r0), st₂'), []) by
          change (((liftQueryImplStateT2 (n :=
            CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.revealSpkSk u j)).run ds₂).run kst₂).run = _
          rw [liftQueryImplStateT2_run_a3]
          unfold CryptoVerification.E2E.bhDrvKeyInd
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]]
        simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append,
          stepWkgMirrorNonInit]
      rw [hL, hR]
      unfold SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
      | none =>
        simp only [StateT.run_pure, pure_bind, translateKeyIndRUp]
        exact hcont .noneResp ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
      | some _ =>
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, translateKeyIndRUp]
          refine hcont _ _ _ _ _ _ [] { hRel with
            hkst := rfl, hrevSpks := by
              dsimp only [kgModDrvMirror, CryptoVerification.E2E.bhDrvMirror]
              rw [hRel.hrevSpks],
            hinstRel := fun idx hidx => by
              obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
              exact ⟨wm, hwm, instRel_of_spkBundles_reveal_a3 rfl hI⟩,
            hdata := { hRel.hdata with
              hspk_wf := fun b' hb' => by
                rcases List.mem_map.mp hb' with ⟨⟨idx, e⟩, hm, rfl⟩
                have hwf := hRel.hdata.hspk_wf (idx, e) hm
                dsimp only
                split_ifs <;> exact hwf,
              hbundles_mem := fun u' j' sB pB hm => by
                obtain ⟨e, hf, h1, h2⟩ := hRel.hdata.hbundles_mem u' j' sB pB hm
                dsimp only
                rw [list_find?_map_pred (fun x => if (x.1 == (u.val, j.val)) = true then (x.1, { x.2 with revealed := true }) else (x.1, x.2))
                  (fun x => x.1 == (u'.val, j'.val)) (fun x => x.1 == (u'.val, j'.val)) (fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl) kst₂.spkBundles, hf]
                simp only [Option.map_some]; split_ifs <;> exact ⟨_, rfl, h1, h2⟩ } }
  | revealSessionKey sid =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
        some b) (.inl (.inl (.inr (.revealSessionKey sid))))).run ds₁).run (liftKst kst₂)).run =
          ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSessionKey sid)).run kst₂) >>= fun (r0, st₂') =>
            pure (((translateKeyIndRUp r0, ds₁), liftKst st₂'), []) := by
        change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.revealSessionKey sid)).run ds₁).run (liftKst kst₂)).run = _
        unfold kgLazyDrvKeygenKiM
        simp only [st2_run_lift_liftStateT_bind, pqxdhKeyIndImpl_revealSessionKey_liftKst, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
        rfl
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
        (.revealSessionKey sid))))).run (σ, ds₂)).run kst₂).run =
          ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSessionKey sid)).run kst₂) >>= fun (r0, st₂') =>
            pure (((translateKeyIndRUp r0, (σ, ds₂)), st₂'), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle
        simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.revealSessionKey sid))))).run ds₂).run kst₂).run =
            ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSessionKey sid)).run kst₂) >>= fun (r0,
              st₂') => pure (((r0, ds₂), st₂'), []) by
          change (((liftQueryImplStateT2 (n :=
            CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.revealSessionKey
            sid)).run ds₂).run kst₂).run = _
          rw [liftQueryImplStateT2_run_a3]
          unfold CryptoVerification.E2E.bhDrvKeyInd
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]; rfl]
        simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append]
        rfl
      rw [hL, hR]
      unfold SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases kst₂.sessions.find? (fun e => e.sid == sid) with
      | some e =>
          dsimp only
          split_ifs
          · simp only [StateT.run_pure, pure_bind]
            exact hcont _ ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            refine hcont _ _ _ _ _ _ [] { hRel with
              hkst := rfl
              hinstRel := fun idx hidx => by
                obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
              hdata := { hRel.hdata with
                htapes_sess := fun x hx => by
                  dsimp only; rw [List.any_map, ← hRel.hdata.htapes_sess x hx]; congr 1; funext s; dsimp only [Function.comp_apply]; split_ifs <;> rfl } }
      | none =>
          cases kst₂.respSessions.find? (fun e => e.sid == sid) with
          | none =>
            simp only [StateT.run_pure, pure_bind]
            exact hcont _ ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
          | some r =>
              dsimp only
              split_ifs
              · simp only [StateT.run_pure, pure_bind]
                exact hcont _ ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
              · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                exact hcont _ _ _ _ _ _ [] { hRel with
                  hkst := rfl
                  hinstRel := fun idx hidx => by
                    obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                    exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
                  hdata := { hRel.hdata with hprin_wf := hRel.hdata.hprin_wf } }
  | registerKey sk =>
      have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
        some b) (.inl (.inl (.inr (.registerKey sk))))).run ds₁).run (liftKst kst₂)).run =
          ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.registerKey sk)).run kst₂) >>= fun (r0,
            st₂') => pure (((translateKeyIndRUp r0, ds₁), liftKst st₂'), []) := by
        change (((kgLazyDrvKeygenKiM S ℓ P_a3 (.registerKey sk)).run ds₁).run (liftKst kst₂)).run = _
        unfold kgLazyDrvKeygenKiM
        simp only [st2_run_lift_liftStateT_bind, pqxdhKeyIndImpl_registerKey_liftKst, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
        rfl
      have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inr
        (.registerKey sk))))).run (σ, ds₂)).run kst₂).run =
          ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.registerKey sk)).run kst₂) >>= fun (r0,
            st₂') => pure (((translateKeyIndRUp r0, (σ, ds₂)), st₂'), []) := by
        rw [rhsFusedImpl_run_a3]
        unfold wkgHandle
        simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3]
        rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inr (.registerKey sk))))).run ds₂).run kst₂).run =
            ((SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.registerKey sk)).run kst₂) >>= fun (r0,
              st₂') => pure (((r0, ds₂), st₂'), []) by
          change (((liftQueryImplStateT2 (n :=
            CoinLogM) (CryptoVerification.E2E.bhDrvKeyInd S ℓ P_a3 false) (.registerKey sk)).run ds₂).run kst₂).run = _
          rw [liftQueryImplStateT2_run_a3]
          unfold CryptoVerification.E2E.bhDrvKeyInd
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]; rfl]
        simp only [bind_assoc, pure_bind, StateT.run_modify, StateT.run_pure, rhs_sim_pure_a3, List.nil_append]
        rfl
      rw [hL, hR]
      unfold SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases SignalPqxdh.registerAdvKey P_a3 kst₂.advKeys sk with
      | none =>
        simp only [StateT.run_pure, pure_bind]
        exact hcont _ ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel
      | some _ =>
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          exact hcont _ _ _ _ _ _ [] { hRel with
            hkst := rfl
            hinstRel := fun idx hidx => by
              obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
              exact ⟨wm, hwm, instRel_of_respSpk_eq_a3 hI rfl⟩
            hdata := { hRel.hdata with hprin_wf := hRel.hdata.hprin_wf } }

end KiSteps

/-! ### 4.5b (Part 2) `startDR` step (`hopA3_start_step`) -/

private theorem hopA3Rel_dec_qRem {S : Setup} {ℓ qStart qRem : ℕ}
    {ds₁ : KgModDriverState S ℓ} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S ℓ} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) :
    HopA3Rel S ℓ qStart (qRem - 1) ds₁ kst₁ σ ds₂ kst₂ :=
  { hRel with hqStart_le := by have := hRel.hqStart_le; omega }

private theorem keygenBaseOpkOk_iff_bhBaseOpkOk_a3 {S : Setup} (hSetup : SetupMatchesKeygen S)
    (ds : CryptoVerification.E2E.ModelDriverBase S) (u : Fin S.N_id) (j : Fin S.N_recv)
      (bnd : SignalPqxdh.PreKeyBundleInput) :
    CryptoVerification.E2E.keygenBaseOpkOk ds u j (shiftBundleUp bnd) =
      CryptoVerification.E2E.bhBaseOpkOk ds u j bnd := by
  unfold CryptoVerification.E2E.keygenBaseOpkOk CryptoVerification.E2E.bhBaseOpkOk shiftBundleUp
  cases bnd.opkB? with
  | none => rfl
  | some p =>
      rcases p with ⟨opkId, opkPk⟩
      simp only [Option.map_some]
      congr 1
      funext ⟨⟨u', j', o⟩, pk⟩
      dsimp only
      have ho_lt : o.val < 100 := lt_of_lt_of_le o.isLt hSetup.2.2
      have hpair : (UInt32.ofNat (o.val + 1) == opkId + 1 && o.val + 1 == (opkId + 1).toNat) =
          (UInt32.ofNat o.val == opkId && o.val == opkId.toNat) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨h1, _⟩
          have h2 : UInt32.ofNat o.val = opkId := by
            have := u32_add_one_eq_iff_a3 (UInt32.ofNat o.val) opkId
            rw [← u32_ofNat_add_one_a3, h1, beq_self_eq_true] at this
            exact beq_iff_eq.mp this.symm
          exact ⟨h2, by rw [← h2]; change o.val = o.val % 2 ^ 32; omega⟩
        · rintro ⟨h1, _⟩
          have h1' : UInt32.ofNat (o.val + 1) = opkId + 1 := by rw [u32_ofNat_add_one_a3, h1]
          exact ⟨h1', by rw [← h1']; change o.val + 1 = (o.val + 1) % 2 ^ 32; omega⟩
      by_cases h1 : (u' == u && j' == j) = true
      · have hu' := ((Bool.and_eq_true _ _).mp h1).1
        have hj' := ((Bool.and_eq_true _ _).mp h1).2
        simp only [hu', hj', Bool.true_and]
        by_cases hp : (pk == opkPk) = true <;> simp only [hp, Bool.and_true, Bool.and_false, hpair]
      · simp [Bool.eq_false_iff.mpr h1]

private theorem list_find?_pair_eq_of_nodup_a3 {S : Setup}
    (l : List (Fin S.N_id × SignalPqxdh.Bytes × BitVec 32)) (hnd : (l.map Prod.fst).Nodup)
    (u : Fin S.N_id) (pk : SignalPqxdh.Bytes) (r : BitVec 32) (hmem : (u, pk, r) ∈ l) :
    l.find? (fun (u', _, _) => u' == u) = some (u, pk, r) ∧
    l.find? (fun (u', pk', _) => u' == u && pk' == pk) = some (u, pk, r) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨u', pk', r'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with h1 | htl
      · cases h1
        simp
      · have hne : (u' == u) = false := by
          by_contra h
          have heq : u' = u := beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h)
          subst heq
          exact hnd.1 (List.mem_map.mpr ⟨(u', pk, r), htl, rfl⟩)
        simpa [List.find?_cons, hne] using ih hnd.2 htl

private theorem kgModDrvGuard_eq_bhDrvGuard_a3 {S : Setup} {ℓ qStart qRem : ℕ}
    (hSetup : SetupMatchesKeygen S) {ds₁ : KgModDriverState S ℓ} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S ℓ} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) (sid : SignalPqxdh.SessionId S) :
    kgModDrvGuard ds₁ sid = (CryptoVerification.E2E.bhDrvGuard ds₂ sid).map
      fun (hdr, bnd, (u, j)) => (shiftHdrUp hdr, shiftBundleUp bnd, (u, j)) := by
  have hsid_any : ds₁.insts.any (fun bi => bi.sid == sid) = ds₂.bhInsts.any (fun bi => bi.sid == sid) :=
    list_any_iff_of_len hRel.hinsts_len fun j hj => by
      obtain ⟨_, _, hI⟩ := hRel.hinstRel j (by have := hRel.hinsts_len; omega)
      simp [hI.hsid]
  unfold kgModDrvGuard CryptoVerification.E2E.bhDrvGuard
  rw [hsid_any]
  by_cases h1 : ds₂.bhInsts.any (fun bi => bi.sid == sid) = true
  · simp [h1]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hRel.hsends,
    list_find?_map_pred (fun (s, b, h) => (s, shiftBundleUp b, shiftHdrUp h)) (fun (s, _, _) => s == sid) (fun (s,
      _, _) => s == sid) (fun _ => rfl) ds₂.sends]
  cases ds₂.sends.find? (fun (s, _, _) => s == sid) with
  | none => rfl
  | some sb =>
      rcases sb with ⟨s, bnd, hdr⟩
      simp only [Option.map_some]
      have hek_any : ds₁.insts.any (fun bi => bi.hdr.ekAPk == (shiftHdrUp hdr).ekAPk) =
        ds₂.bhInsts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) :=
        list_any_iff_of_len hRel.hinsts_len fun j hj => by
          obtain ⟨_, _, hI⟩ := hRel.hinstRel j (by have := hRel.hinsts_len; omega)
          simp [hI.hhdr, shiftHdrUp]
      rw [hek_any]
      by_cases h2 : ds₂.bhInsts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) = true
      · simp [h2]
      simp only [h2, Bool.false_eq_true, ↓reduceIte, hRel.hbundles]
      rw [show (fun x : (Fin S.N_id × Fin S.N_recv) × (SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
            x.2.1 == (shiftBundleUp bnd).spkB && x.2.2 == (shiftBundleUp bnd).pqspkB &&
            (shiftHdrUp hdr).spkId == UInt32.ofNat (x.1.2.val + 1) && (shiftHdrUp hdr).pqspkId ==
              UInt32.ofNat (x.1.2.val + 1)) =
          (fun x : (Fin S.N_id × Fin S.N_recv) × (SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
            x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB && hdr.spkId == UInt32.ofNat x.1.2.val && hdr.pqspkId ==
              UInt32.ofNat x.1.2.val) by
        funext ⟨⟨_, _⟩, ⟨_, _⟩⟩; dsimp only [shiftBundleUp, shiftHdrUp]; rw [u32_ofNat_add_one_a3, u32_add_one_eq_iff_a3, u32_add_one_eq_iff_a3]]
      cases ds₂.bundles.find? (fun x => x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB && hdr.spkId ==
        UInt32.ofNat x.1.2.val && hdr.pqspkId == UInt32.ofNat x.1.2.val) with
      | none => rfl
      | some ub =>
          rcases ub with ⟨⟨u, j⟩, _⟩
          have hopk : CryptoVerification.E2E.keygenBaseOpkOk ds₁.toModelDriverBase u j (shiftBundleUp bnd) =
            CryptoVerification.E2E.bhBaseOpkOk ds₂.toModelDriverBase u j bnd := by
            rw [keygenBaseOpkOk_iff_bhBaseOpkOk_a3 hSetup]
            unfold CryptoVerification.E2E.bhBaseOpkOk
            rw [hRel.hopks]
          dsimp only
          rw [show ds₁.prins.any (fun x => x.1 == u && x.2 == (shiftBundleUp bnd).ikB) = ds₂.prins.any (fun x => x.1 == u && x.2 == bnd.ikB) by rw [hRel.hprins]; rfl,
            hopk, show (shiftBundleUp bnd).opkB?.isSome = bnd.opkB?.isSome by unfold shiftBundleUp; cases bnd.opkB? <;> rfl, hRel.hcorrPrins]
          cases hopk_ok : CryptoVerification.E2E.bhBaseOpkOk ds₂.toModelDriverBase u j bnd with
          | false => simp
          | true =>
              have havail : CryptoVerification.E2E.keygenOpkAvailable ds₁.instMeta ds₁.consumedOpks u j
                (shiftBundleUp bnd) =
                  CryptoVerification.E2E.bhOpkAvailable ds₂.instMeta ds₂.consumedOpks u j bnd := by
                unfold CryptoVerification.E2E.keygenOpkAvailable CryptoVerification.E2E.bhOpkAvailable
                cases hbo : bnd.opkB? with
                | none => simp [shiftBundleUp, hbo]
                | some p =>
                    rcases p with ⟨opkId, opkPk⟩
                    simp only [shiftBundleUp, hbo, Option.map_some]
                    unfold CryptoVerification.E2E.bhBaseOpkOk at hopk_ok
                    rw [hbo] at hopk_ok
                    obtain ⟨⟨⟨_, _, o⟩, _⟩, _, hp_opk⟩ := List.any_eq_true.mp hopk_ok
                    simp only [Bool.and_eq_true, beq_iff_eq] at hp_opk
                    have ho_lt : o.val < 100 := lt_of_lt_of_le o.isLt hSetup.2.2
                    have hadd1 : (opkId + 1).toNat = opkId.toNat + 1 := by
                      change (opkId.toNat + 1) % 2 ^ 32 = opkId.toNat + 1
                      omega
                    have hmeta_any : ds₁.instMeta.any (fun im => im.respPrin == some u && im.respSpkIdx ==
                      some j && im.instOpkId? == some (opkId + 1)) =
                        ds₂.instMeta.any (fun im => im.respPrin == some u && im.respSpkIdx ==
                          some j && im.instOpkId? == some opkId) :=
                      list_any_iff_of_len (hRel.hmeta1_len.trans hRel.hmeta2_len.symm) fun idx hidx => by
                        have hidx' : idx < ds₂.bhInsts.length := by
                          have := hRel.hmeta1_len
                          have := hRel.hmeta2_len
                          omega
                        obtain ⟨_, _, hI⟩ := hRel.hinstRel idx hidx'
                        rw [hI.hrespPrin, hI.hrespSpkIdx, hI.hopkId_im]
                        cases (ds₂.instMeta[idx]'(by have := hRel.hmeta2_len; omega)).instOpkId? with
                        | none => simp
                        | some id₂ =>
                          simp only [Option.map_some]
                          congr 1
                          exact Bool.eq_iff_iff.mpr
                            (by simp only [beq_iff_eq, Option.some.injEq]; exact ⟨fun h => beq_iff_eq.mp ((u32_add_one_eq_iff_a3 id₂ opkId).symm.trans (beq_iff_eq.mpr h)), fun h => congrArg (· + 1) h⟩)
                    rw [hmeta_any, hRel.hconsumedOpks]
                    congr 1
                    congr 1
                    congr 1
                    funext ⟨_, _, _⟩
                    dsimp only
                    rw [hadd1]
                    exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)
              rw [havail]
              split_ifs <;> rfl

private theorem fitU8VecStrict_of_len_a3 {n : ℕ} {bs : SignalPqxdh.Bytes} (h : bs.length = n) :
    CryptoVerification.E2E.fitU8VecStrict n bs = some (u8Vec n bs) := by
  unfold CryptoVerification.E2E.fitU8VecStrict u8Vec CryptoVerification.E2E.fitVec CryptoVerification.E2E.ofU8
  have hlen : (bs.map UInt8.toBitVec).length = n := by simp [h]
  simp only [hlen, ↓reduceDIte]
  exact congrArg some (Subtype.ext (List.take_left' hlen).symm)

private theorem cliPqSig64_eq_u8Vec_a3 {bs : SignalPqxdh.Bytes} (h : bs.length = 64) :
    CryptoVerification.E2E.cliPqSig64 bs = u8Vec 64 bs := by
  unfold CryptoVerification.E2E.cliPqSig64
  rw [fitU8VecStrict_of_len_a3 h]
  rfl

private theorem hopA3_start_step {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt β : Type}
    (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (ds₁ : KgModDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) (hqPos : 0 < qRem) (sid : SignalPqxdh.SessionId S)
    (cont₁ : Option ℕ → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (cont₂ : Option ℕ → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' σ' ds₂' kst₂' w, HopA3Rel S ℓ qStart (qRem - 1) ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ r ds₁' kst₁' w = cont₂ r (σ', ds₂') kst₂' w) :
    ((((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b) (.inl (.inr (.startDR sid)))).run ds₁).run kst₁).run >>=
      fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
    ((((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inr (.startDR sid)))).run (σ,
      ds₂)).run kst₂).run >>=
      fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) := by
  have hkst := hRel.hkst
  subst hkst
  have hRel_dec := hopA3Rel_dec_qRem hRel
  have hR_wrap : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inr (.startDR sid)))).run (σ,
    ds₂)).run kst₂).run =
      (((CryptoVerification.E2E.cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ =>
        some b) sid).run ds₂).run kst₂) >>=
        fun ((optIdx, ds₂'), kst₂') =>
          let σ' := match optIdx with
            | none => σ | some idx => match guardPromoteWkg σ sid with
              | none => σ | some im => { σ with insts := fun j => if j = idx then some im else σ.insts j }
          pure (((optIdx, (σ', ds₂')), kst₂'), []) := by
    rw [rhsFusedImpl_run_a3]
    unfold wkgHandle
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, rhs_sim_bind_a3, rhs_sim_query_a3]
    rw [show (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
      some b) (.inl (.inr (.startDR sid)))).run ds₂).run kst₂).run =
        (((CryptoVerification.E2E.cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ =>
          some b) sid).run ds₂).run kst₂) >>= fun x => pure (x, []) by
      change (((liftQueryImplStateT2 (n :=
        CoinLogM) (CryptoVerification.E2E.cliDrvCtl S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ =>
        some b)) (.startDR sid)).run ds₂).run kst₂).run = _
      rw [liftQueryImplStateT2_run_a3]; rfl]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext ⟨⟨optIdx, ds₂'⟩, kst₂'⟩
    cases optIdx with
    | none => simp [StateT.run_pure]
    | some _ =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases guardPromoteWkg σ sid <;> simp [StateT.run_set, StateT.run_pure]
  rw [show (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
    some b) (.inl (.inr (.startDR sid)))).run ds₁).run (liftKst kst₂)).run =
      (((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ =>
        some b) sid).run ds₁).run (liftKst kst₂)).run from rfl, hR_wrap]
  unfold kgModDrvKeygenStartM CryptoVerification.E2E.cliDrvStart
  have hst_ds_get : ∀ {α : Type} (f : ModelDriverState S ℓ → CryptoVerification.E2E.BHDrvM S ℓ α),
      (((get >>= f).run ds₂).run kst₂) = ((f ds₂).run ds₂).run kst₂ := fun _ => by
        simp [StateT.run_bind, StateT.run_get]
  rw [st2_run_get_bind, hst_ds_get, kgModDrvGuard_eq_bhDrvGuard_a3 hSetup hRel sid]
  cases hg : CryptoVerification.E2E.bhDrvGuard ds₂ sid with
  | none =>
    simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact hcont none ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel_dec
  | some g =>
      rcases g with ⟨hdr, bnd, ⟨u_resp, j_resp⟩⟩
      have hj0 : j_resp.val = 0 := by
        have := j_resp.isLt
        have := hSetup.2.1
        omega
      have hguard_props : ds₂.sends.find? (fun (s, _, _) => s == sid) = some (sid, bnd, hdr) ∧
          ds₂.bundles.find? (fun ((_, j), (spkB,
            pqspkB)) => spkB == bnd.spkB && pqspkB == bnd.pqspkB && hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId ==
            UInt32.ofNat j.val) = some ((u_resp, j_resp), (bnd.spkB, bnd.pqspkB)) ∧
          ds₂.prins.any (fun (u'', pk) => u'' == u_resp && pk == bnd.ikB) = true ∧
          CryptoVerification.E2E.bhBaseOpkOk ds₂.toModelDriverBase u_resp j_resp bnd = true := by
        unfold CryptoVerification.E2E.bhDrvGuard at hg
        by_cases h1 : ds₂.bhInsts.any (fun bi => bi.sid == sid) = true
        · simp [h1] at hg
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hg
        cases hs : ds₂.sends.find? (fun (s, _, _) => s == sid) with
        | none =>
          rw [hs] at hg
          cases hg
        | some sb =>
            rcases sb with ⟨s', bnd', hdr'⟩
            rw [hs] at hg
            by_cases h2 : ds₂.bhInsts.any (fun bi => bi.hdr.ekAPk == hdr'.ekAPk) = true
            · simp [h2] at hg
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hg
            cases hb : ds₂.bundles.find? (fun ((_, j), (spkB,
              pqspkB)) => spkB == bnd'.spkB && pqspkB == bnd'.pqspkB && hdr'.spkId ==
              UInt32.ofNat j.val && hdr'.pqspkId == UInt32.ofNat j.val) with
            | none =>
              rw [hb] at hg
              cases hg
            | some ub =>
                rcases ub with ⟨⟨u', j'⟩, ⟨sB, pB⟩⟩
                rw [hb] at hg
                dsimp only at hg
                split_ifs at hg with h3
                simp only [Option.some.injEq, Prod.mk.injEq] at hg
                rcases hg with ⟨rfl, rfl, rfl, rfl⟩
                have hs_eq : s' = sid := by simpa using List.find?_some hs
                subst hs_eq
                have hb_pred := List.find?_some hb
                simp only [Bool.and_eq_true, beq_iff_eq] at hb_pred h3
                rcases hb_pred with ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩
                exact ⟨rfl, hb, h3.1.1.1, h3.1.1.2⟩
      obtain ⟨hsend_find, hbund_find, hprin_resp_any, hopk_ok⟩ := hguard_props
      have hbund_pred := List.find?_some hbund_find
      simp only [Bool.and_eq_true, beq_iff_eq] at hbund_pred
      have hhdr_spk0 : hdr.spkId = 0 := by
        rw [hbund_pred.1.2, hj0]
        rfl
      have hhdr_pq0 : hdr.pqspkId = 0 := by
        rw [hbund_pred.2, hj0]
        rfl
      obtain ⟨u_init, t_init, htape_find, hinit_prin, ⟨initPE0, hinitPE_find, hhdr_ik⟩, hhdr_ek, hhdr_spk_eq,
        hhdr_pq_eq, hhdr_opk_eq, hhdr_ct, hsig0_spk, hsig0_kpk⟩ :=
        hRel.hdata.hsends_wf (sid, bnd, hdr) (List.mem_of_find?_eq_some hsend_find)
      have hprin_resp_mem : (u_resp, bnd.ikB) ∈ ds₂.prins := by
        obtain ⟨⟨u', pk'⟩, hm, hp⟩ := List.any_eq_true.mp hprin_resp_any
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact hm
      obtain ⟨respPE0, hrespPE_find, hrespPE_ik⟩ := hRel.hdata.hprins_mem u_resp bnd.ikB hprin_resp_mem
      obtain ⟨respSpk0, hrespSpk_find, hrespSpk_pk,
        hrespSpk_pq⟩ := hRel.hdata.hbundles_mem u_resp j_resp bnd.spkB bnd.pqspkB (List.mem_of_find?_eq_some hbund_find)
      have hσ_nd : (σ.prins.map Prod.fst).Nodup := by
        rw [show σ.prins.map Prod.fst = ds₂.prins.map Prod.fst by rw [← hRel.hprins_σ, List.map_map]; rfl]
        exact hRel.hdata.hprins_nodup
      have hinit_any_σ : σ.prins.any (fun (u', _, _) => u' == u_init) = true := by
        have h1 : kst₂.principals.any (fun (idx, _) => idx == u_init.val) = true := List.any_eq_true.mpr ⟨(u_init.val,
          initPE0), List.mem_of_find?_eq_some hinitPE_find, beq_self_eq_true _⟩
        rw [← hRel.hdata.hprins_any u_init, ← hRel.hprins_σ, List.any_map] at h1
        exact h1
      obtain ⟨⟨uA', pkA', regIdA⟩, hmemA_σ, huA_eq⟩ := List.any_eq_true.mp hinit_any_σ
      have huA : uA' = u_init := beq_iff_eq.mp huA_eq
      subst uA'
      have hfindA_σ := (list_find?_pair_eq_of_nodup_a3 σ.prins hσ_nd u_init pkA' regIdA hmemA_σ).1
      have hregIdA_find : ds₁.prinRegIds.find? (fun (u', _) => u' == u_init) = some (u_init, regIdA) := by
        rw [hRel.hregIds]
        exact (list_find?_map_pred _ _ (fun (u', _, _) => u' == u_init) (fun ⟨_, _,
          _⟩ => rfl) σ.prins).trans (by rw [hfindA_σ]; rfl)
      have ⟨regIdB, hmemB_σ⟩ : ∃ regIdB, (u_resp, bnd.ikB, regIdB) ∈ σ.prins := by
        rw [← hRel.hprins_σ] at hprin_resp_mem
        rcases List.mem_map.mp hprin_resp_mem with ⟨⟨_, _, r⟩, hm, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨r, hm⟩
      obtain ⟨hfindB_σ, hfindB_pair_σ⟩ := list_find?_pair_eq_of_nodup_a3 σ.prins hσ_nd u_resp bnd.ikB regIdB hmemB_σ
      have hregIdB_find : ds₁.prinRegIds.find? (fun (u', _) => u' == u_resp) = some (u_resp, regIdB) := by
        rw [hRel.hregIds]
        exact (list_find?_map_pred _ _ (fun (u', _, _) => u' == u_resp) (fun ⟨_, _,
          _⟩ => rfl) σ.prins).trans (by rw [hfindB_σ]; rfl)
      have hguard_wkg : guardPromoteWkg σ sid =
        some { randRegIdA := regIdA, randRegIdB := regIdB, bobRemoteRegId := regIdA, hdr1 := shiftHdrUp hdr, origRegIdA := CryptoVerification.E2E.bhInitRegId sid, hdr0 := hdr, bobAcc := false, aliceAcked := false } := by
        unfold guardPromoteWkg
        rw [hRel.hsends_σ, hsend_find]
        dsimp only [Bind.bind, Option.bind]
        rw [hRel.hbundles_σ, hbund_find]
        dsimp only [Bind.bind, Option.bind]
        rw [hfindB_pair_σ, hRel.hopks_σ]
        dsimp only [Bind.bind, Option.bind]
        cases hopkB : bnd.opkB? with
        | none =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinit_prin, hfindA_σ, Option.map_some,
            Option.getD_some]
        | some _ =>
          unfold CryptoVerification.E2E.bhBaseOpkOk at hopk_ok
          rw [hopkB] at hopk_ok
          simp only [hopk_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinit_prin, hfindA_σ, Option.map_some,
            Option.getD_some]
      have hl_prob : ∀ {α : Type} (c : ProbComp α) (st : SignalPqxdh.KeyIndState S),
        (liftM c : StateT (SignalPqxdh.KeyIndState S) ProbComp α).run st = c >>= fun a => pure (a, st) := fun c st => by
        change (StateT.lift c).run st = _
        rw [StateT.run_lift]
      have hst_get : ∀ {α : Type} (f : SignalPqxdh.KeyIndState S → CryptoVerification.E2E.BHDrvM S ℓ α),
        (((StateT.lift get >>= f).run ds₂).run kst₂) = ((f kst₂).run ds₂).run kst₂ := fun _ => by
        simp [StateT.run_bind, StateT.run_lift, StateT.run_get]
      have hst_prob : ∀ {α β : Type} (c : ProbComp α) (f : α → CryptoVerification.E2E.BHDrvM S ℓ β),
        (((StateT.lift (liftM c) >>= f).run ds₂).run kst₂) = c >>= fun a => ((f a).run ds₂).run kst₂ := fun _ _ => by
        simp [StateT.run_bind, StateT.run_lift, hl_prob]
      simp only [Option.map_some]
      rw [st2_run_lift_get_bind, st2_run_lift_prob_bind, pqxdhKeyIndImpl_testSession_liftKst, hst_get, hst_prob]
      cases hsf : kst₂.sessions.find? (fun e => e.sid == sid) with
      | none =>
          exfalso
          obtain ⟨e, hm, he⟩ := List.any_eq_true.mp (hRel.hdata.htapes_sess _ (List.mem_of_find?_eq_some htape_find))
          exact absurd (List.find?_eq_none.mp hsf e hm) (by simp [he])
      | some e =>
          set st1 : SignalPqxdh.KeyIndState S :=
            { kst₂ with sessions := kst₂.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) }
          have hts_run : (SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₂ =
              if !SignalPqxdh.isKeyIndSessionTestable kst₂ sid then pure (.noneResp,
                kst₂) else pure (.drKeyResp (if kst₂.secb then e.drKeyReal else e.drKeyRand), st1) := by
            unfold SignalPqxdh.pqxdhKeyIndImpl
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            by_cases ht : (!SignalPqxdh.isKeyIndSessionTestable kst₂ sid) = true <;> simp [ht, hsf,
              StateT.run_pure, StateT.run_set, st1]
          rw [hts_run]
          by_cases htestable : (!SignalPqxdh.isKeyIndSessionTestable kst₂ sid) = true
          · simp only [htestable, ↓reduceIte, map_pure, pure_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont none ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel_dec
          · simp only [htestable, Bool.false_eq_true, ↓reduceIte]
            rw [map_pure, bind_assoc, bind_assoc, bind_assoc, pure_bind, pure_bind]
            dsimp only [translateKeyIndRUp]
            have hst1_tapes : ∀ x ∈ ds₂.initTapes, st1.sessions.any (fun e => e.sid == x.1) = true := fun x hx => by
              dsimp only [st1]
              rw [List.any_map, ← hRel.hdata.htapes_sess x hx]
              congr 1
              funext s
              dsimp only [Function.comp_apply]
              split_ifs <;> rfl
            set spks' := st1.spkBundles.map fun (idx, e) => if idx == (u_resp.val, j_resp.val) then (idx,
              { e with revealed := true }) else (idx, e)
            set st2 : SignalPqxdh.KeyIndState S := { st1 with spkBundles := spks' }
            have hrev_run : (SignalPqxdh.pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run st1 =
              pure (.spkSkResp respSpk0.spkSk, st2) := by
              unfold SignalPqxdh.pqxdhKeyIndImpl
              simp only [StateT.run_bind, StateT.run_get, pure_bind, show st1.spkBundles = kst₂.spkBundles from rfl,
                hrespSpk_find, StateT.run_set, StateT.run_pure]
              rfl
            have hst2_spk_find : st2.spkBundles.find? (fun (idx, _) => idx == (u_resp.val,
              j_resp.val)) = some ((u_resp.val, j_resp.val), { respSpk0 with revealed := true }) := by
              dsimp only [st2, spks']
              exact (list_find?_map_pred _ _ (fun (idx, _) => idx == (u_resp.val,
                j_resp.val)) (fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl) st1.spkBundles).trans
                (by rw [show st1.spkBundles = kst₂.spkBundles from rfl, hrespSpk_find]; simp)
            have hst2_spk_find_lift : (liftKst st2).spkBundles.find? (fun (idx, _) => idx == (u_resp.val,
              j_resp.val)) = some ((u_resp.val, j_resp.val), liftSpkEntry { respSpk0 with revealed := true }) := by
              unfold liftKst
              dsimp only
              exact (list_find?_map_pred _ _ (fun (idx, _) => idx == (u_resp.val, j_resp.val)) (fun ⟨_,
                _⟩ => rfl) st2.spkBundles).trans (by rw [hst2_spk_find]; rfl)
            have hst2_init_find_lift : (liftKst st2).principals.find? (fun (idx,
              _) => idx == u_init.val) = some (u_init.val, liftPrinEntry initPE0) := by
              unfold liftKst
              dsimp only
              exact (list_find?_map_pred _ _ (fun (idx, _) => idx == u_init.val) (fun ⟨_,
                _⟩ => rfl) st2.principals).trans
                (by rw [show st2.principals = kst₂.principals from rfl, hinitPE_find]; rfl)
            have hst2_resp_find_lift : (liftKst st2).principals.find? (fun (idx,
              _) => idx == u_resp.val) = some (u_resp.val, liftPrinEntry respPE0) := by
              unfold liftKst
              dsimp only
              exact (list_find?_map_pred _ _ (fun (idx, _) => idx == u_resp.val) (fun ⟨_,
                _⟩ => rfl) st2.principals).trans
                (by rw [show st2.principals = kst₂.principals from rfl, hrespPE_find]; rfl)
            have htape1_find : ds₁.initTapes.find? (fun (s, _, _, _) => s == sid) = some (sid, u_init,
              shiftBundleUp bnd, t_init) := by
              rw [hRel.hinitTapes]
              exact (list_find?_map_pred _ _ (fun (s, _, _, _) => s == sid) (fun ⟨_, _, _,
                _⟩ => rfl) ds₂.initTapes).trans (by rw [htape_find]; rfl)
            have hinitPE_wf := hRel.hdata.hprin_wf (u_init.val, initPE0) (List.mem_of_find?_eq_some hinitPE_find)
            have hrespPE_wf := hRel.hdata.hprin_wf (u_resp.val, respPE0) (List.mem_of_find?_eq_some hrespPE_find)
            have hrespSpk_wf := hRel.hdata.hspk_wf ((u_resp.val, j_resp.val),
              respSpk0) (List.mem_of_find?_eq_some hrespSpk_find)
            obtain ⟨pe_resp, hpe_find, hpe_sig1, hpe_sig2⟩ := hrespSpk_wf.2.2.2.2.2.2
            dsimp only at hpe_find hpe_sig1 hpe_sig2
            rw [hrespPE_find] at hpe_find
            have hpe_eq : pe_resp = respPE0 := (Prod.mk.inj (Option.some.inj hpe_find)).2.symm
            subst pe_resp
            have hsig1_spk : P_a3.sigVerify bnd.ikB (SignalPqxdh.encodeEC bnd.spkB)
              (CryptoVerification.E2E.vecU8 (u8Vec 64 respSpk0.spkSig)) = true := by
              rw [CryptoVerification.E2E.vecU8_u8Vec_of_len hrespSpk_wf.2.2.2.2.1, ← hrespPE_ik, ← hrespSpk_pk]
              exact hpe_sig1
            have hsig1_kpk : P_a3.sigVerify bnd.ikB (SignalPqxdh.encodeKEM bnd.pqspkB)
              (CryptoVerification.E2E.vecU8 (u8Vec 64 respSpk0.pqspkSig)) = true := by
              rw [CryptoVerification.E2E.vecU8_u8Vec_of_len hrespSpk_wf.2.2.2.2.2.1, ← hrespPE_ik, ← hrespSpk_pq]
              exact hpe_sig2
            have hidB_len : bnd.ikB.length = 32 := by
              rw [← hrespPE_ik, hrespPE_wf.2.1]
              exact hP.x25519Base_len _
            have hspkB_len : bnd.spkB.length = 32 := by
              rw [← hrespSpk_pk, hrespSpk_wf.2.1]
              exact hP.x25519Base_len _
            have hpqB_len : bnd.pqspkB.length = 1568 := by
              rw [← hrespSpk_pq]
              exact hrespSpk_wf.2.2.1
            have hsig0_spk_len := sigVerify_len64_a3 hP hsig0_spk
            have hsig0_kpk_len := sigVerify_len64_a3 hP hsig0_kpk
            have hopk_resolved : ∃ (opkL : Option (UInt32 × SignalPqxdh.OpkEntry)) (opkR : Option (ℕ ×
              SignalPqxdh.Bytes)),
                ((hdr.opkId? = none ∧ opkL = none ∧ opkR = none) ∨
                 (∃ (opkId0 : UInt32) (o_nat : ℕ) (oe : SignalPqxdh.OpkEntry),
                   hdr.opkId? = some opkId0 ∧ (opkId0 + 1).toNat = o_nat + 1 ∧ o_nat = opkId0.toNat ∧ o_nat < 100 ∧
                    (liftKst st2).opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val,
                      (opkId0 + 1).toNat - 1)) = some ((u_resp.val, j_resp.val, o_nat), liftOpkEntry oe) ∧
                    st2.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val,
                      opkId0.toNat)) = some ((u_resp.val, j_resp.val, o_nat), oe) ∧
                    opkL = some (opkId0 + 1, liftOpkEntry oe) ∧ opkR = some (opkId0.toNat, oe.opkSk))) ∧
                opkL.map (fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk)) = (bnd.opkB?.map fun (id,
                  pk) => ((id + 1).toBitVec, u8Vec 32 pk)) ∧
                (∀ id pk, bnd.opkB? = some (id, pk) → pk.length = 32) ∧
                (∀ id, bnd.opkB?.map Prod.fst = some id → id.toNat < 100) ∧
                (∃ opkV : Option (BitVec 32 × List.Vector (BitVec 8) 32),
                  (match opkR with | none => some none | some (o, sk) => do let skV ← CryptoVerification.E2E.fitU8VecStrict 32 sk; pure (some (BitVec.ofNat 32 o, skV))) = some opkV ∧
                  hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = opkV.map Prod.fst ∧
                  (∀ i sk, opkV = some (i, sk) → i.toNat < 100) ∧
                  (match opkL with | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))] | none => []) =
                  (match opkV with | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (CryptoGames.Ratchet.clampScalar sk))] | none => [])) := by
              cases hopkB : bnd.opkB? with
              | none =>
                  have hoid : hdr.opkId? = none := by
                    rw [hhdr_opk_eq, hopkB]
                    rfl
                  exact ⟨none, none, Or.inl ⟨hoid, rfl, rfl⟩, rfl, (fun _ _ h => by cases h), (fun _ h => by cases h),
                    none, rfl, (by simp [hoid]), (fun _ _ h => by cases h), rfl⟩
              | some p =>
                  rcases p with ⟨opkId0, opkPk0⟩
                  have hoid : hdr.opkId? = some opkId0 := by
                    rw [hhdr_opk_eq, hopkB]
                    rfl
                  unfold CryptoVerification.E2E.bhBaseOpkOk at hopk_ok
                  rw [hopkB] at hopk_ok
                  obtain ⟨⟨⟨u', j', o⟩, pk'⟩, hm_opk, hp_opk⟩ := List.any_eq_true.mp hopk_ok
                  simp only [Bool.and_eq_true, beq_iff_eq] at hp_opk
                  rcases hp_opk with ⟨⟨⟨⟨hu', hj'⟩, hoid_eq⟩, honat_eq⟩, hpk'⟩
                  subst u' j' pk'
                  have ho_lt : o.val < 100 := lt_of_lt_of_le o.isLt hSetup.2.2
                  obtain ⟨oe, hoe_find, hoe_pk⟩ := hRel.hdata.hopks_mem u_resp j_resp o opkPk0 hm_opk
                  have hoe_wf := hRel.hdata.hopk_wf ((u_resp.val, j_resp.val, o.val),
                    oe) (List.mem_of_find?_eq_some hoe_find)
                  have hadd1_nat : (opkId0 + 1).toNat = o.val + 1 := by
                    rw [← hoid_eq, ← u32_ofNat_add_one_a3]
                    change (o.val + 1) % 2 ^ 32 = o.val + 1
                    omega
                  have hfind_R : st2.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val,
                    opkId0.toNat)) = some ((u_resp.val, j_resp.val, o.val), oe) := by
                    rw [show st2.opkEntries = kst₂.opkEntries from rfl, ← honat_eq]
                    exact hoe_find
                  have hfind_L : (liftKst st2).opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val,
                    (opkId0 + 1).toNat - 1)) = some ((u_resp.val, j_resp.val, o.val), liftOpkEntry oe) := by
                    rw [hadd1_nat, Nat.add_sub_cancel]
                    unfold liftKst
                    dsimp only
                    exact (list_find?_map_pred _ _ (fun (idx, _) => idx == (u_resp.val, j_resp.val,
                      o.val)) (fun ⟨_,
                      _⟩ => rfl) st2.opkEntries).trans
                      (by rw [show st2.opkEntries = kst₂.opkEntries from rfl, hoe_find]; rfl)
                  refine ⟨some (opkId0 + 1, liftOpkEntry oe), some (opkId0.toNat, oe.opkSk),
                    Or.inr ⟨opkId0, o.val, oe, hoid, hadd1_nat, honat_eq, ho_lt, hfind_L, hfind_R, rfl, rfl⟩,
                    by simp [liftOpkEntry, hoe_pk], fun _ _ h => by
                      cases h
                      rw [← hoe_pk, hoe_wf.2]
                      exact hP.x25519Base_len _,
                    fun _ h => by
                      simp only [Option.map_some, Option.some.injEq] at h
                      subst h
                      omega,
                    some (BitVec.ofNat 32 opkId0.toNat, u8Vec 32 oe.opkSk),
                    by dsimp only at hoe_wf ⊢; rw [fitU8VecStrict_of_len_a3 hoe_wf.1]; rfl, by simp [hoid],
                    fun i sk h => by
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      rw [BitVec.toNat_ofNat, ← honat_eq]
                      omega,
                    by simp only [liftOpkEntry, u8Vec_clampScalar25519_32_a3 oe.opkSk hoe_wf.1]; congr 2; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← honat_eq]; change (opkId0 + 1).toNat = _; rw [hadd1_nat]; omega⟩
            obtain ⟨opkL, opkR, hopk_branch, hopkL_map, hopk_len, hopkId_bnd_lt, opkV, hopkV_eq, hopk_match,
              hopk_lt, hopk_oneTime⟩ := hopk_resolved
            let st2' : SignalPqxdh.KeyIndState S := match hdr.opkId? with
              | none =>
                st2 | some opkId => { st2 with opkEntries := st2.opkEntries.map fun (idx, (e : SignalPqxdh.OpkEntry)) => if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true }) else (idx, e) }
            have hst2'_pr : st2'.principals = kst₂.principals := by
              dsimp only [st2']
              cases hdr.opkId? <;> rfl
            have hst2'_spk : st2'.spkBundles = st2.spkBundles := by
              dsimp only [st2']
              cases hdr.opkId? <;> rfl
            rw [st2_run_lift_prob_bind, pqxdhKeyIndImpl_revealSpkSk_liftKst, hst_prob, hrev_run, map_pure,
              pure_bind, pure_bind]
            dsimp only [translateKeyIndRUp]
            rw [st2_run_lift_prob_bind, hst_prob, bind_assoc, bind_assoc]
            congr 1
            funext t_dr
            rw [htape1_find, htape_find]
            dsimp only
            rw [hst2_init_find_lift, hst2_resp_find_lift, hst2_spk_find_lift, hregIdA_find, hregIdB_find,
              show st2.principals = kst₂.principals from rfl, hinitPE_find, hrespPE_find, hst2_spk_find]
            dsimp only
            suffices hpost_opk :
                ((((do
                    let stA_min : PqParty := { party := .A, me := ⟨u8Vec 32 (clampScalar25519_32 initPE0.secIKA0), regIdA⟩, peerId := some ⟨⟨u8Vec 32 respPE0.ikAPk⟩⟩, session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
                    let b_copy : PreKeyBundleFields := { idPub := u8Vec 32 respPE0.ikAPk, regId := regIdB, spkId := 1#32, spkPub := u8Vec 32 respSpk0.spkPk, spkSig := u8Vec 64 respSpk0.spkSig, kpkId := 1#32, kpkPub := u8Vec 1568 respSpk0.pqspkPk, kpkSig := u8Vec 64 respSpk0.pqspkSig, opk := opkL.map fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk) }
                    let some stA0 := kgModInit X_a3 realPEParams stA_min b_copy (appendInitiateTape t_init
                      t_dr) | return none
                    let stB_min : PqParty := { party := .B, me := ⟨u8Vec 32 (clampScalar25519_32 respPE0.secIKA0), regIdB⟩, peerId := some ⟨⟨u8Vec 32 initPE0.ikAPk⟩⟩, session := none, signed := [(1#32, ⟨u8Vec 32 (clampScalar25519_32 respSpk0.spkSk), u8Vec 64 respSpk0.spkSig, 0#64⟩)], oneTime := match (generalizing := false) opkL with | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))] | none => [], kyberOneTime := [], kyberLastResort := [(1#32, ⟨u8Vec 1568 respSpk0.pqspkPk, u8Vec 3168 respSpk0.pqspkSk, u8Vec 64 respSpk0.pqspkSig, 0#64⟩, [])] }
                    let stB0 : KgModPartyState := { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }, pq := stB_min }
                    let scheme := smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ regIdA (shiftHdrUp hdr) stA0 stB0)
                    let gsDir := (some b).map (fun b => scheme.initState () b)
                    let bi : KgModInst S ℓ := { sid := sid, hdr := shiftHdrUp hdr, idBBytes := (shiftBundleUp bnd).ikB, respSlot := (u_resp, j_resp), regIdA := regIdA, regIdB := regIdB, gs := gsDir }
                    let im0 : ModelDriverInstanceMeta S := { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := (shiftBundleUp bnd).opkB?.map Prod.fst }
                    StateT.lift (set (liftKst st2'))
                    set { ds₁ with insts := ds₁.insts ++ [bi], instMeta := ds₁.instMeta ++ [im0] }
                    return some ds₁.insts.length : KgModDrvM S ℓ (Option ℕ)).run ds₁).run (liftKst kst₂)).run >>=
                  fun (((r, ds₁'), kst₁'), w) => cont₁ r ds₁' kst₁' w) =
                (((((do
                    let some meA := CryptoVerification.E2E.mkMeEStrict u_init.val initPE0.secIKA0 | return none
                    let some meB := CryptoVerification.E2E.mkMeEStrict u_resp.val respPE0.secIKA0 | return none
                    let some keysB := CryptoVerification.E2E.mkKeysEStrict j_resp.val { respSpk0 with revealed := true } opkR | return none
                    let some bundleE := CryptoVerification.E2E.mkBundleEStrict u_resp.val bnd | return none
                    let dA : PqParty := { party := .A, me := meA, peerId := some (CryptoVerification.E2E.bhIdKeyOf bnd.ikB), session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
                    let some stA0 := CryptoVerification.E2E.cliPqInit run₀ realPEParams dA bundleE (appendInitiateTape
                      t_init t_dr) | return none
                    let stB0 : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                    let bi0 : ModelDriverInstance S ℓ := { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp), meA := meA, meB := meB, keysB := keysB, stA0 := stA0, stB0 := stB0, gs := none }
                    let scheme := CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi0 (CryptoVerification.E2E.cliPqSigsOf st2 bi0) stA0 stB0
                    let gsDir := (some b).map (fun b => CryptoGames.SM.initState scheme.sendPart () b)
                    let bi : ModelDriverInstance S ℓ := { bi0 with gs := gsDir }
                    let im0 : ModelDriverInstanceMeta S := { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                    StateT.lift (set st2')
                    set { ds₂ with bhInsts := ds₂.bhInsts ++ [bi], instMeta := ds₂.instMeta ++ [im0] }
                    return some ds₂.bhInsts.length : CryptoVerification.E2E.BHDrvM S ℓ (Option ℕ)).run ds₂).run kst₂) >>=
                  fun ((optIdx, ds₂'), kst₂') =>
                    let σ' :=
                      match optIdx with | none => σ | some idx => match guardPromoteWkg σ sid with | none => σ | some im => { σ with insts := fun j => if j = idx then some im else σ.insts j }
                    pure (((optIdx, (σ', ds₂')), kst₂'), [])) >>=
                  fun (((r, s₂'), kst₂'), w) => cont₂ r s₂' kst₂' w) by
              rcases hopk_branch with ⟨hoid, rfl,
                rfl⟩ | ⟨opkId0, o_nat, oe, hoid, hadd1_nat, honat_eq, ho_lt, hfl, hfr, rfl, rfl⟩
              · simp only [shiftHdrUp, hoid, Option.map_none, Option.map_some, st2', liftPrinEntry, liftSpkEntry,
                  bind_assoc, pure_bind] at hpost_opk ⊢
                exact hpost_opk
              · have hnz : ((opkId0 + 1).toNat == 0) = false :=
                  beq_eq_false_iff_ne.mpr (by rw [hadd1_nat]; exact Nat.succ_ne_zero o_nat)
                have hsub : (opkId0 + 1).toNat - 1 = opkId0.toNat := by omega
                have hst2'_lift :
                  ({ liftKst st2 with opkEntries := (liftKst st2).opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
                    if idx == (u_resp.val, j_resp.val, (opkId0 + 1).toNat - 1) then (idx,
                      { e with consumed := true }) else (idx, e)) } : SignalPqxdh.KeyIndState S) = liftKst st2' := by
                  unfold liftKst
                  dsimp only [st2']
                  rw [hoid, hsub]
                  dsimp only
                  congr 1
                  exact list_map_lift_upd (fun x : (ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry => (x.1, liftOpkEntry x.2))
                    (fun x => x.1 == (u_resp.val, j_resp.val, opkId0.toNat))
                    (fun x => (x.1, { x.2 with consumed := true })) (fun _ => rfl) (fun _ => rfl) st2.opkEntries
                simp only [shiftHdrUp, hoid, Option.map_some, hnz, Bool.false_eq_true, ↓reduceIte, hfl, hfr,
                  liftOpkEntry, liftPrinEntry, liftSpkEntry] at hpost_opk ⊢
                cases oe.consumed with
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure,
                    pure_bind]
                  exact hcont none ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel_dec
                | false =>
                    simp only [Bool.not_false, ↓reduceIte, pure_bind, bind_assoc] at hpost_opk ⊢
                    rw [hst2'_lift]
                    simp only [st2', hoid, Option.map_some] at hpost_opk ⊢
                    exact hpost_opk
            have hmeA : CryptoVerification.E2E.mkMeEStrict u_init.val initPE0.secIKA0 =
              some { regId := BitVec.ofNat 32 u_init.val, idPriv := u8Vec 32 initPE0.secIKA0 } := by
              unfold CryptoVerification.E2E.mkMeEStrict
              rw [fitU8VecStrict_of_len_a3 hinitPE_wf.1]
              rfl
            have hmeB : CryptoVerification.E2E.mkMeEStrict u_resp.val respPE0.secIKA0 =
              some { regId := BitVec.ofNat 32 u_resp.val, idPriv := u8Vec 32 respPE0.secIKA0 } := by
              unfold CryptoVerification.E2E.mkMeEStrict
              rw [fitU8VecStrict_of_len_a3 hrespPE_wf.1]
              rfl
            have hkeysB : CryptoVerification.E2E.mkKeysEStrict j_resp.val { respSpk0 with revealed := true } opkR =
                some { spkId := BitVec.ofNat 32 j_resp.val, spkPriv := u8Vec 32 respSpk0.spkSk, opk := opkV, kpkId := BitVec.ofNat 32 j_resp.val, kpkPub := u8Vec 1568 respSpk0.pqspkPk, kpkSec := u8Vec 3168 respSpk0.pqspkSk } := by
              unfold CryptoVerification.E2E.mkKeysEStrict
              rw [fitU8VecStrict_of_len_a3 hrespSpk_wf.1, fitU8VecStrict_of_len_a3 hrespSpk_wf.2.2.1,
                fitU8VecStrict_of_len_a3 hrespSpk_wf.2.2.2.1]
              dsimp only [Bind.bind, Option.bind]
              cases hopkR_c : opkR with
              | none =>
                simp only [hopkR_c, Option.some.injEq] at hopkV_eq
                subst hopkV_eq
                rfl
              | some p =>
                rcases p with ⟨o, sk⟩
                simp only [hopkR_c] at hopkV_eq
                cases hf : CryptoVerification.E2E.fitU8VecStrict 32 sk with
                | none => simp [hf, Bind.bind, Option.bind] at hopkV_eq
                | some v =>
                  simp only [hf, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq] at hopkV_eq ⊢
                  subst hopkV_eq
                  rfl
            have hbundleE : CryptoVerification.E2E.mkBundleEStrict u_resp.val bnd =
                some {
                  regId := BitVec.ofNat 32 u_resp.val
                  opk := bnd.opkB?.map (fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk))
                  spkId := BitVec.ofNat 32 bnd.spkId.toNat, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig
                  kpkId := BitVec.ofNat 32 bnd.pqspkId.toNat, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig, idPub := u8Vec 32 bnd.ikB } := by
              unfold CryptoVerification.E2E.mkBundleEStrict
              rw [fitU8VecStrict_of_len_a3 hspkB_len, fitU8VecStrict_of_len_a3 hsig0_spk_len,
                fitU8VecStrict_of_len_a3 hpqB_len, fitU8VecStrict_of_len_a3 hsig0_kpk_len,
                fitU8VecStrict_of_len_a3 hidB_len]
              cases hopkB : bnd.opkB? with
              | none => rfl
              | some p =>
                rcases p with ⟨id, pk⟩
                dsimp only [Bind.bind, Option.bind]
                rw [fitU8VecStrict_of_len_a3 (hopk_len id pk hopkB)]
                rfl
            rw [hmeA, hmeB, hkeysB, hbundleE]
            dsimp only
            rw [hrespPE_ik, hrespSpk_pk, hrespSpk_pq, hopkL_map]
            set meA₀ : CryptoVerification.E2E.LocalIdentity :=
              { regId := BitVec.ofNat 32 u_init.val, idPriv := u8Vec 32 initPE0.secIKA0 }
            set meB₀ : CryptoVerification.E2E.LocalIdentity :=
              { regId := BitVec.ofNat 32 u_resp.val, idPriv := u8Vec 32 respPE0.secIKA0 }
            set keysB₀ : CryptoVerification.E2E.ResponderPreKeySecrets :=
              { spkId := BitVec.ofNat 32 j_resp.val, spkPriv := u8Vec 32 respSpk0.spkSk, opk := opkV, kpkId := BitVec.ofNat 32 j_resp.val, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSec := u8Vec 3168 respSpk0.pqspkSk }
            set b₀ : PreKeyBundleFields :=
              { regId := BitVec.ofNat 32 u_resp.val, opk := bnd.opkB?.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk), spkId := BitVec.ofNat 32 bnd.spkId.toNat, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig, kpkId := BitVec.ofNat 32 bnd.pqspkId.toNat, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig, idPub := u8Vec 32 bnd.ikB }
            set dA : PqParty :=
              { party := .A, me := meA₀, peerId := some (CryptoVerification.E2E.bhIdKeyOf bnd.ikB), session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
            have htrust_dA : dA.trusts ⟨⟨b₀.idPub⟩⟩ = true := by
              simp [dA, b₀, PqParty.trusts, CryptoVerification.E2E.bhIdKeyOf]
            rw [CryptoVerification.E2E.cliPqInit_eq_initiateState_map hSpec dA
              (wfPq_cliPqDirA_a3 realPEParams meA₀ bnd.ikB) rfl rfl b₀ htrust_dA (appendInitiateTape t_init t_dr)]
            have hinit_eq :=
              initiateState_keygen_equiv_a3 hP initPE0.secIKA0 hinitPE_wf.1 regIdA (BitVec.ofNat 32 u_init.val) regIdB
              (BitVec.ofNat 32 u_resp.val)
              bnd.ikB bnd.spkB bnd.pqspkB hidB_len hspkB_len hpqB_len (u8Vec 64 respSpk0.spkSig)
                (u8Vec 64 respSpk0.pqspkSig)
              (u8Vec 64 bnd.spkSig) (u8Vec 64 bnd.pqspkSig) hsig1_spk hsig1_kpk
              (by rw [CryptoVerification.E2E.vecU8_u8Vec_of_len hsig0_spk_len]; exact hsig0_spk)
              (by rw [CryptoVerification.E2E.vecU8_u8Vec_of_len hsig0_kpk_len]; exact hsig0_kpk)
              bnd.opkB? hopk_len t_init t_dr hdr
                (by rw [hhdr_ik, hinitPE_wf.2.1]) hhdr_ek hhdr_spk0 hhdr_pq0 hhdr_opk_eq hhdr_ct
            have hb₀_eq : b₀ =
              { regId := BitVec.ofNat 32 u_resp.val, opk := bnd.opkB?.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk), spkId := 0#32, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig, kpkId := 0#32, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig, idPub := u8Vec 32 bnd.ikB } := by
              dsimp only [b₀]
              rw [show BitVec.ofNat 32 bnd.spkId.toNat = 0#32 by rw [← hhdr_spk_eq, hhdr_spk0]; rfl, show BitVec.ofNat 32 bnd.pqspkId.toNat = 0#32 by rw [← hhdr_pq_eq, hhdr_pq0]; rfl]
            rw [hb₀_eq]
            unfold kgModInit pqInitModel
            set stA_min : PqParty :=
              { party := .A, me := ⟨u8Vec 32 (clampScalar25519_32 initPE0.secIKA0), regIdA⟩, peerId := some ⟨⟨u8Vec 32 bnd.ikB⟩⟩, session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
            simp only [show stA_min.trusts ⟨⟨u8Vec 32 bnd.ikB⟩⟩ =
              true by simp [stA_min, PqParty.trusts], Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rcases hinit_eq with ⟨hn1,
              hn0⟩ | ⟨xA₀, gA, hs1, hs0, hg_p, hg_pend, hg_ver, hg_lid, hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩
            · rw [hn1, hn0]
              simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont none ds₁ (liftKst kst₂) σ ds₂ kst₂ [] hRel_dec
            · rw [hs1, hs0]
              obtain ⟨_, _, _, hg_ep⟩ := CryptoVerification.SignalSession.initiateState_aligned_and_epochs hs0
              simp only [Option.map_some, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                kgWriterT_run_pure, pure_bind, hRel.hinsts_len, hguard_wkg]
              set stA0₁ : KgModPartyState :=
                { bin := { party := .A, bytes := encodeRecordUnderExtras (fun _ => keygenExtrasA regIdA regIdB (shiftHdrUp hdr)) gA, epochs := { epoch := 0, chains := [(⟨u8Vec 32 bnd.spkB⟩, 0)] } }, pq := { stA_min with peerId := some ⟨⟨u8Vec 32 bnd.ikB⟩⟩, session := some (keygenExtrasA regIdA regIdB (shiftHdrUp hdr), gA) } }
              set stB0₂ : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
              set stB0₁ : KgModPartyState :=
                { bin := stB0₂, pq := { party := .B, me := ⟨u8Vec 32 (clampScalar25519_32 respPE0.secIKA0), regIdB⟩, peerId := some ⟨⟨u8Vec 32 initPE0.ikAPk⟩⟩, session := none, signed := [(1#32, ⟨u8Vec 32 (clampScalar25519_32 respSpk0.spkSk), u8Vec 64 respSpk0.spkSig, 0#64⟩)], oneTime := match (generalizing := false) opkL with | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))] | none => [], kyberOneTime := [], kyberLastResort := [(1#32, ⟨u8Vec 1568 bnd.pqspkB, u8Vec 3168 respSpk0.pqspkSk, u8Vec 64 respSpk0.pqspkSig, 0#64⟩, [])] } }
              set stA0₂ : BinState := CryptoVerification.E2E.binStateOfUnderExtras (fun _ => xA₀) gA
              set gs₁_init :=
                (smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ regIdA (shiftHdrUp hdr) stA0₁ stB0₁)).initState
                () b
              set bi₁_new : KgModInst S ℓ :=
                { sid := sid, hdr := shiftHdrUp hdr, idBBytes := (shiftBundleUp bnd).ikB, respSlot := (u_resp, j_resp), regIdA := regIdA, regIdB := regIdB, gs := some gs₁_init }
              set im₁_new : ModelDriverInstanceMeta S :=
                { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := (shiftBundleUp bnd).opkB?.map Prod.fst }
              set bi0₂ : ModelDriverInstance S ℓ :=
                { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp), meA := meA₀, meB := meB₀, keysB := keysB₀, stA0 := stA0₂, stB0 := stB0₂, gs := none }
              set gs₂_init :=
                CryptoGames.SM.initState
                (CryptoVerification.E2E.cliPqScheme run₀ realPEParams ℓ bi0₂
                (CryptoVerification.E2E.cliPqSigsOf st2 bi0₂) stA0₂ stB0₂).sendPart () b
              set bi₂_new : ModelDriverInstance S ℓ := { bi0₂ with gs := some gs₂_init }
              set im₂_new : ModelDriverInstanceMeta S :=
                { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
              set wm_new : WkgInstMeta :=
                { randRegIdA := regIdA, randRegIdB := regIdB, bobRemoteRegId := regIdA, hdr1 := shiftHdrUp hdr, origRegIdA := CryptoVerification.E2E.bhInitRegId sid, hdr0 := hdr, bobAcc := false, aliceAcked := false }
              have hwf_A : PqxdhPartyInSpecDomain realPEParams
                { CryptoVerification.E2E.cliPqDirA bi₂_new with session := some (xA₀, gA) } :=
                (wfPq_step_r3 (wfPq_cliPqDirA_a3 realPEParams meA₀ bnd.ikB)
                  (CryptoVerification.E2E.pqStep_of_initiateState_eq_some dA rfl rfl b₀ htrust_dA
                    (appendInitiateTape t_init t_dr) xA₀ gA (by rw [hb₀_eq]; exact hs0)).1
                  (by simp [dA, CryptoVerification.SignalSession.lastResortUses])).1
              have hsigs_new : CryptoVerification.E2E.cliPqSigsOf st2' bi₂_new = (u8Vec 64 respSpk0.spkSig,
                u8Vec 64 respSpk0.pqspkSig) := by
                unfold CryptoVerification.E2E.cliPqSigsOf
                dsimp only [bi₂_new, bi0₂]
                rw [hst2'_spk, hst2_spk_find]
                simp only [cliPqSig64_eq_u8Vec_a3 hrespSpk_wf.2.2.2.2.1, cliPqSig64_eq_u8Vec_a3 hrespSpk_wf.2.2.2.2.2.1]
              have hinst_new : InstRel st2' bi₁_new im₁_new bi₂_new im₂_new wm_new := {
                hsid := rfl, hhdr := rfl, hidB := rfl, hrespSlot := rfl, hregA := rfl, hregB := rfl,
                horigRegA := by
                  dsimp only [wm_new, bi₂_new, bi0₂, meA₀]
                  unfold CryptoVerification.E2E.bhInitRegId
                  rw [hinit_prin],
                hhdr0 := rfl, hhdr1 := rfl, hrespPrin := rfl, hrespSpkIdx := rfl, hbobAcc_im := rfl, hikACorr := rfl,
                hopkId_im := by
                  dsimp only [im₁_new, im₂_new, shiftBundleUp]
                  cases bnd.opkB? <;> rfl,
                hopkId_lt := hopkId_bnd_lt, hspk0 := hhdr_spk0, hpq0 := hhdr_pq0,
                hkeysSpk0 := by
                  simp [bi₂_new, bi0₂, keysB₀, hj0], hkeysKpk0 := by simp [bi₂_new, bi0₂, keysB₀, hj0],
                hopkMatch := hopk_match, hopkLt := hopk_lt,
                hrespSpkSome := by
                  dsimp only [bi₂_new, bi0₂]
                  rw [hst2'_spk, hst2_spk_find]
                  rfl,
                hgs := ⟨gs₁_init, gs₂_init, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, {
                  hepoch := rfl, hidx := rfl, htL := rfl, htrans := List.Forall₂.nil, hchall := rfl, hcomp := rfl,
                  hmaxAcc := rfl, hb := rfl, hwin := rfl, hleaks := rfl, hcorrs := rfl,
                  hA := ⟨rfl, hg_p, by dsimp only [gs₁_init, gs₂_init, stA0₁, stA0₂, CryptoVerification.E2E.binStateOfUnderExtras]; rw [hg_ep]; rfl,
                    ⟨xA₀, gA, rfl, rfl, rfl, rfl, rfl, hwf_A, hg_p, hg_pend, hg_ver, hg_lid, hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩⟩,
                  hB := ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl,
                    by dsimp only [gs₁_init, stB0₁, bi₂_new, bi0₂, meB₀]; rw [u8Vec_clampScalar25519_32_a3 respPE0.secIKA0 hrespPE_wf.1]; rfl,
                    by dsimp only [gs₁_init, stB0₁, bi₂_new, bi0₂]; dsimp only at hhdr_ik; rw [hhdr_ik]; rfl, rfl,
                    by dsimp only [gs₁_init, stB0₁, bi₂_new, bi0₂, keysB₀]; rw [hsigs_new, u8Vec_clampScalar25519_32_a3 respSpk0.spkSk hrespSpk_wf.1]; rfl,
                    by dsimp only [gs₁_init, stB0₁, bi₂_new, bi0₂, keysB₀]; exact hopk_oneTime, rfl,
                    by dsimp only [gs₁_init, stB0₁, bi₂_new, bi0₂, keysB₀]; rw [hsigs_new]; rfl⟩⟩,
                  hepochB0 := fun _ => rfl }⟩⟩ }
              refine hcont (some ds₂.bhInsts.length) _ _ _ _ _ [] { hRel with
                hkst := rfl, hinsts_len := by
                  simp [hRel.hinsts_len], hmeta1_len := by
                    simp [hRel.hmeta1_len], hmeta2_len := by simp [hRel.hmeta2_len],
                hqStart_le := by
                  simp only [List.length_append, List.length_singleton]
                  have := hRel.hqStart_le
                  omega,
                hσ_none := fun j hj => by
                  simp only [List.length_append, List.length_singleton] at hj
                  simp [show j ≠ ds₂.bhInsts.length by omega, hRel.hσ_none j (by omega)],
                hinstRel := fun idx hidx => by
                  simp only [List.length_append, List.length_singleton] at hidx
                  by_cases hlt : idx < ds₂.bhInsts.length
                  · obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hlt
                    refine ⟨wm, by simp [show idx ≠ ds₂.bhInsts.length by omega, hwm], ?_⟩
                    simp only [List.getElem_append_left (by rw [hRel.hinsts_len]; exact hlt), List.getElem_append_left (by rw [hRel.hmeta1_len]; exact hlt),
                      List.getElem_append_left hlt, List.getElem_append_left (by rw [hRel.hmeta2_len]; exact hlt)]
                    exact instRel_of_spkBundles_reveal_a3 (kst₂ := kst₂) (u := u_resp) (j := j_resp) hst2'_spk hI
                  · have heq : idx = ds₂.bhInsts.length := by omega
                    subst heq
                    refine ⟨wm_new, by simp, ?_⟩
                    simp only [show (ds₁.insts ++ [bi₁_new])[ds₂.bhInsts.length]'(by simp [hRel.hinsts_len]) = bi₁_new by simp [hRel.hinsts_len],
                      show (ds₁.instMeta ++ [im₁_new])[ds₂.bhInsts.length]'(by simp [hRel.hmeta1_len]) = im₁_new by simp [hRel.hmeta1_len],
                      show (ds₂.bhInsts ++ [bi₂_new])[ds₂.bhInsts.length]'(by simp) = bi₂_new by simp,
                      show (ds₂.instMeta ++ [im₂_new])[ds₂.bhInsts.length]'(by simp [hRel.hmeta2_len]) = im₂_new by simp [hRel.hmeta2_len]]
                    exact hinst_new,
                hdata := { hRel.hdata with
                  hprin_wf := by
                    rw [hst2'_pr]
                    exact hRel.hdata.hprin_wf,
                  hprins_any := fun u' => by
                    rw [hst2'_pr]
                    exact hRel.hdata.hprins_any u',
                  hprins_mem := fun u' pk' hm => by
                    rw [hst2'_pr]
                    exact hRel.hdata.hprins_mem u' pk' hm,
                  hspk_wf := fun b' hb' => by
                    rw [hst2'_spk] at hb'
                    dsimp only [st2, spks'] at hb'
                    rw [show st1.spkBundles = kst₂.spkBundles from rfl] at hb'
                    rcases List.mem_map.mp hb' with ⟨⟨idx, e⟩, hm, rfl⟩
                    have hwf := hRel.hdata.hspk_wf (idx, e) hm
                    rw [hst2'_pr]
                    dsimp only
                    split_ifs <;> exact hwf,
                  hbundles_mem := fun u' j' sB pB hm => by
                    obtain ⟨e, hf, h1, h2⟩ := hRel.hdata.hbundles_mem u' j' sB pB hm
                    rw [hst2'_spk]
                    dsimp only [st2, spks']
                    have hfm : (st1.spkBundles.map (fun (idx, e) => if idx == (u_resp.val, j_resp.val) then (idx, { e with revealed := true }) else (idx, e))).find? (fun (idx, _) => idx == (u'.val, j'.val)) =
                        some ((u'.val, j'.val), if (u'.val, j'.val) == (u_resp.val, j_resp.val) then { e with revealed := true } else e) := by
                      refine (list_find?_map_pred _ _ (fun (idx, _) => idx == (u'.val, j'.val)) (fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl) st1.spkBundles).trans ?_
                      rw [show st1.spkBundles = kst₂.spkBundles from rfl, hf]
                      simp only [Option.map_some]
                      split_ifs <;> rfl
                    refine ⟨_, hfm, ?_, ?_⟩ <;> (split_ifs <;> assumption),
                  hopk_wf := fun o' ho' => by
                    dsimp only [st2'] at ho'
                    cases hoid : hdr.opkId? with
                    | none =>
                      rw [hoid] at ho'
                      exact hRel.hdata.hopk_wf o' ho'
                    | some opkId =>
                        rw [hoid] at ho'
                        dsimp only at ho'
                        rcases List.mem_map.mp ho' with ⟨⟨idx, e⟩, hm, rfl⟩
                        have hwf := hRel.hdata.hopk_wf (idx, e) hm
                        dsimp only
                        split_ifs <;> exact hwf,
                  hopks_mem := fun u' j' o' pk' hm => by
                    obtain ⟨e, hf, hpk⟩ := hRel.hdata.hopks_mem u' j' o' pk' hm
                    dsimp only [st2']
                    cases hdr.opkId? with
                    | none => exact ⟨e, hf, hpk⟩
                    | some opkId =>
                        dsimp only
                        have hfm : (st2.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) => if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true }) else (idx, e))).find? (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) =
                            some ((u'.val, j'.val, o'.val), if (u'.val, j'.val, o'.val) == (u_resp.val, j_resp.val, opkId.toNat) then { e with consumed := true } else e) := by
                          refine (list_find?_map_pred _ _ (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) (fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl) st2.opkEntries).trans ?_
                          rw [show st2.opkEntries = kst₂.opkEntries from rfl, hf]
                          simp only [Option.map_some]
                          split_ifs <;> rfl
                        refine ⟨_, hfm, ?_⟩
                        split_ifs <;> exact hpk,
                  htapes_sess := by
                    rw [show st2'.sessions = st2.sessions by dsimp only [st2']; cases hdr.opkId? <;> rfl]
                    exact hst1_tapes,
                  hsends_wf := fun x hx => by rw [hst2'_pr]; exact hRel.hdata.hsends_wf x hx } }

/-! ### 4.6 Driver induction (`simulateQ_hopA3_cps`), `hopA3`, and composed `hopA_keygen_to_projCoinLogged` -/

private theorem hopA3Rel_empty (S : Setup) (ℓ qStart : ℕ) :
    HopA3Rel S ℓ qStart qStart {} (SignalPqxdh.KeyIndState.empty S true) {} {} (SignalPqxdh.KeyIndState.empty S true) :=
  { hkst := rfl, hprins := rfl, hprins_σ := rfl, hregIds := rfl, hbundles := rfl, hbundles_σ := rfl,
    hopks := rfl, hopks_σ := rfl, hsends := rfl, hsends_σ := rfl, hinitTapes := rfl, hcorrPrins := rfl,
    hrevSpks := rfl, hconsumedOpks := rfl, hinsts_len := rfl, hmeta1_len := rfl, hmeta2_len := rfl,
    hqStart_le := by simp, hσ_none := fun _ _ => rfl, hinstRel := fun _ h => by simp at h,
    hdata := {
      hprin_wf := fun _ h => by simp [SignalPqxdh.KeyIndState.empty] at h, hprins_any := fun _ => rfl,
      hprins_nodup := List.nodup_nil, hprins_mem := fun _ _ h => by simp at h,
      hspk_wf := fun _ h => by
        simp [SignalPqxdh.KeyIndState.empty] at h, hbundles_mem := fun _ _ _ _ h => by simp at h,
      hopk_wf := fun _ h => by
        simp [SignalPqxdh.KeyIndState.empty] at h, hopks_mem := fun _ _ _ _ h => by simp at h,
      htapes_sess := fun _ h => by simp at h, hsends_wf := fun _ h => by simp at h } }

private theorem hopA3Rel_someInstanceWon_eq {S : Setup} {ℓ qStart qRem : ℕ}
    {ds₁ : KgModDriverState S ℓ} {kst₁ : SignalPqxdh.KeyIndState S}
    {σ : WkgState S} {ds₂ : ModelDriverState S ℓ} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) (b : Bool) :
    kgModDriverSomeInstanceWon ds₁ b = CryptoVerification.E2E.driverSomeInstanceWon ds₂ b :=
  list_any_iff_of_len hRel.hinsts_len fun j hj => by
    obtain ⟨_, _, hI⟩ := hRel.hinstRel j (by have := hRel.hinsts_len; omega)
    obtain ⟨gs₁, gs₂, hgs1, hgs2, hb, hwin, _⟩ := hI.hgs
    simp [hgs1, hgs2, hb, hwin]

private theorem simulateQ_rhs_fuse_raw {S : Setup} {ℓ qStart : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (oa : OracleComp (CliSpec S ℓ) α) (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S) :
    (((simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
        ((simulateQ (wkgHandle S ℓ qStart) oa).run σ)).run ds₂).run kst₂).run =
    (((simulateQ (rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b) oa).run (σ, ds₂)).run kst₂).run >>=
      fun (((a, (σ', ds₂')), kst₂'), w) => pure ((((a, σ'), ds₂'), kst₂'), w) := by
  induction oa using OracleComp.inductionOn generalizing σ ds₂ kst₂ with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q cont ih =>
      rw [simulateQ_query_bind, simulateQ_query_bind]
      dsimp only [liftM, monadLift, MonadLift.monadLift, OracleSpec.query]
      simp only [OracleQuery.input_mk, OracleQuery.cont_mk, id_eq]
      rw [StateT.run_bind, StateT.run_bind, rhs_sim_bind_a3, StateT.run_bind, kgWriterT_run_bind, rhsFusedImpl_run_a3]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      congr 1
      funext ⟨⟨⟨⟨r, σ₁⟩, ds₁⟩, kst₁⟩, w₁⟩
      rw [ih r σ₁ ds₁ kst₁]
      simp only [bind_assoc, pure_bind]

private theorem simulateQ_rhs_fuse {S : Setup} {ℓ qStart : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (oa : OracleComp (CliSpec S ℓ) α) (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S) :
    (((simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
        (Prod.fst <$> (simulateQ (wkgHandle S ℓ qStart) oa).run σ)).run ds₂).run kst₂).run =
    (((simulateQ (rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b) oa).run (σ, ds₂)).run kst₂).run >>=
      fun (((a, (_, ds₂')), kst₂'), w) => pure (((a, ds₂'), kst₂'), w) := by
  rw [map_eq_bind_pure_comp, rhs_sim_bind_a3, simulateQ_rhs_fuse_raw]
  simp only [Function.comp_def, bind_assoc, pure_bind, rhs_sim_pure_a3, List.append_nil]

private theorem simulateQ_hopA3_cps {S : Setup} {ℓ qep qStart : ℕ} {Pt α β : Type}
    (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3) (hℓ : ℓ < 10 ^ 6)
    (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (oa : OracleComp (CliSpec S ℓ) α) (qRem : ℕ)
    (hBound : oa.IsQueryBoundP (fun q => q matches .inl (.inr _)) qRem)
    (ds₁ : KgModDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    (cont₁ : α → KgModDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (cont₂ : α → WkgState S × ModelDriverState S ℓ → SignalPqxdh.KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ a ds₁' kst₁' σ' ds₂' kst₂' w qRem', HopA3Rel S ℓ qStart qRem' ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ a ds₁' kst₁' w = cont₂ a (σ', ds₂') kst₂' w) :
    ((((simulateQ (kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b)) oa).run ds₁).run kst₁).run >>=
      fun (((a, ds₁'), kst₁'), w) => cont₁ a ds₁' kst₁' w) =
    ((((simulateQ (rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b) oa).run (σ, ds₂)).run kst₂).run >>=
      fun (((a, s₂'), kst₂'), w) => cont₂ a s₂' kst₂' w) := by
  induction oa using OracleComp.inductionOn generalizing qRem ds₁ kst₁ σ ds₂ kst₂ cont₁ cont₂ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact hcont a ds₁ kst₁ σ ds₂ kst₂ [] qRem hRel
  | query_bind q cont ih =>
      rw [isQueryBoundP_query_bind_iff] at hBound
      rw [simulateQ_query_bind, simulateQ_query_bind]
      dsimp only [liftM, monadLift, MonadLift.monadLift, OracleSpec.query]
      simp only [OracleQuery.input_mk, OracleQuery.cont_mk, id_eq, StateT.run_bind, kgWriterT_run_bind,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rcases q with ((n | kq) | cq) | ⟨i, sq⟩
      · have hL : (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
          some b) (.inl (.inl (.inl n)))).run ds₁).run kst₁).run =
            (QueryImpl.ofLift unifSpec ProbComp n) >>= fun r => pure (((r, ds₁), kst₁), []) := by
          change (((StateT.lift (liftM
            (QueryImpl.ofLift unifSpec ProbComp n)) : KgModDrvM S ℓ _).run ds₁).run kst₁).run = _
          rw [st2_run_lift_prob, map_eq_bind_pure_comp]
          rfl
        have hR : (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b (.inl (.inl (.inl n)))).run (σ,
          ds₂)).run kst₂).run =
            (QueryImpl.ofLift unifSpec ProbComp n) >>= fun r => pure (((r, (σ, ds₂)), kst₂), []) := by
          rw [rhsFusedImpl_run_a3]
          unfold wkgHandle
          simp only [StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3, rhs_sim_pure_a3, bind_assoc, pure_bind,
            List.append_nil]
          change (((StateT.lift (liftM
            (QueryImpl.ofLift unifSpec ProbComp n)) : BHDrvMCoinLogged S ℓ _).run ds₂).run kst₂).run >>= _ = _
          rw [st2_run_lift_prob, map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
        rw [hL, hR, bind_assoc, bind_assoc]
        congr 1
        funext r
        simp only [pure_bind, List.nil_append]
        exact ih r qRem (by simpa using hBound.2 r) ds₁ kst₁ σ ds₂ kst₂ hRel cont₁ cont₂ hcont
      · exact hopA3_ki_step run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel hSetup hP kq
          (fun r d1 k1 w₁ => (((simulateQ (kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
            some b)) (cont r)).run d1).run k1).run >>= fun (((a, d1'), k1'), w₂) => cont₁ a d1' k1' (w₁ ++ w₂))
          (fun r s2 k2 w₁ =>
            (((simulateQ (rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b)
            (cont r)).run s2).run k2).run >>= fun (((a, s2'), k2'), w₂) => cont₂ a s2' k2' (w₁ ++ w₂))
          fun r d1 k1 σ' d2 k2 w₁ hRel' => ih r qRem (by simpa using hBound.2 r) d1 k1 σ' d2 k2 hRel'
            (fun a d1' k1' w₂ => cont₁ a d1' k1' (w₁ ++ w₂)) (fun a s2' k2' w₂ => cont₂ a s2' k2' (w₁ ++ w₂))
            (fun a d1' k1' σ'' d2' k2' w₂ qRem' hRel'' => hcont a d1' k1' σ'' d2' k2' (w₁ ++ w₂) qRem' hRel'')
      · cases cq with
        | startDR sid =>
            exact hopA3_start_step hSetup hP run₀ hSpec decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel
              (hBound.1.resolve_left (by simp)) sid
              (fun r d1 k1 w₁ => (((simulateQ (kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
                some b)) (cont r)).run d1).run k1).run >>= fun (((a, d1'), k1'), w₂) => cont₁ a d1' k1' (w₁ ++ w₂))
              (fun r s2 k2 w₁ =>
                (((simulateQ (rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b)
                (cont r)).run s2).run k2).run >>= fun (((a, s2'), k2'), w₂) => cont₂ a s2' k2' (w₁ ++ w₂))
              fun r d1 k1 σ' d2 k2 w₁ hRel' => ih r (qRem - 1) (by simpa using hBound.2 r) d1 k1 σ' d2 k2 hRel'
                (fun a d1' k1' w₂ => cont₁ a d1' k1' (w₁ ++ w₂)) (fun a s2' k2' w₂ => cont₂ a s2' k2' (w₁ ++ w₂))
                (fun a d1' k1' σ'' d2' k2' w₂ qRem' hRel'' => hcont a d1' k1' σ'' d2' k2' (w₁ ++ w₂) qRem' hRel'')
      · exact hopA3_sm_step hℓ run₀ hSpec decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i sq
          (fun r d1 k1 w₁ => (((simulateQ (kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
            some b)) (cont r)).run d1).run k1).run >>= fun (((a, d1'), k1'), w₂) => cont₁ a d1' k1' (w₁ ++ w₂))
          (fun r s2 k2 w₁ =>
            (((simulateQ (rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b)
            (cont r)).run s2).run k2).run >>= fun (((a, s2'), k2'), w₂) => cont₂ a s2' k2' (w₁ ++ w₂))
          fun r d1 k1 σ' d2 k2 w₁ hRel' => ih r qRem (by simpa using hBound.2 r) d1 k1 σ' d2 k2 hRel'
            (fun a d1' k1' w₂ => cont₁ a d1' k1' (w₁ ++ w₂)) (fun a s2' k2' w₂ => cont₂ a s2' k2' (w₁ ++ w₂))
            (fun a d1' k1' σ'' d2' k2' w₂ qRem' hRel'' => hcont a d1' k1' σ'' d2' k2' (w₁ ++ w₂) qRem' hRel'')

private theorem hopA3_lazyModelCoinLogged_eq_projCoinLogged {Pt : Type}
    (S : Setup) (ℓ qep qStart : ℕ) (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512))
    (hStart : A.run.IsQueryBoundP (fun q => q matches .inl (.inr _)) qStart) :
    keygenLazyModelExpCoinLogged S ℓ qep decT encT A =
      cliPqExpProjCoinLogged S run₀ X_a3 realPEParams ℓ qep decT encT (wkgAdv S ℓ qStart A) := by
  unfold keygenLazyModelExpCoinLogged cliPqExpProjCoinLogged
  simp only [kgWriterT_run_bind, kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, List.nil_append,
    show CryptoVerification.E2E.modelPrims X_a3 realPEParams = P_a3 from rfl]
  congr 1
  funext b
  unfold wkgAdv
  rw [simulateQ_rhs_fuse P_a3 run₀ realPEParams qep decT encT b A.run {} {} (SignalPqxdh.KeyIndState.empty S true),
    bind_assoc]
  exact simulateQ_hopA3_cps hSetup hP hℓ run₀ hSpec decT encT b A.run qStart hStart
    {} (SignalPqxdh.KeyIndState.empty S true) {} {} (SignalPqxdh.KeyIndState.empty S true) (hopA3Rel_empty S ℓ qStart)
    (fun b' ds₁' kst₁' w =>
      (if !allTestedSessionsFresh P_a3 kst₁' then (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool) else pure (b' ==
      b || kgModDriverSomeInstanceWon ds₁' b)).run >>= fun x => pure (x.1, w ++ x.2))
    (fun b' s₂' kst₂' w =>
      (if !allTestedSessionsFresh P_a3 kst₂' then (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool) else pure (b' ==
      b || CryptoVerification.E2E.driverSomeInstanceWon s₂'.2 b)).run >>= fun x => pure (x.1, w ++ x.2))
    fun b' ds₁' kst₁' σ' ds₂' kst₂' w _ hRel' => by
      dsimp only
      rw [hRel'.hkst, allTestedSessionsFresh_liftKst, hopA3Rel_someInstanceWon_eq hRel' b]

private theorem isQueryBoundP_iff_a3 {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] (hp : ∀ q, p₁ q ↔ p₂ q)
    (oa : OracleComp spec α) (n : ℕ) (h : oa.IsQueryBoundP p₁ n) : oa.IsQueryBoundP p₂ n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [isQueryBoundP_pure]
  | query_bind q cont ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp (fun hnp h2 => hnp ((hp q).mpr h2)) id, fun u => ?_⟩
      rw [← show (if p₁ q then n - 1 else n) = (if p₂ q then n - 1 else n) by by_cases h1 : p₁ q <;> simp [h1, (hp q).mp, mt (hp q).mpr]]
      exact ih u _ (h.2 u)

public section

/-- Hop A: directory-opaque `cliPqxdhExpFlaggedWithKeygen` under `A` has the exact same
`(Bool, 64-byte send tapes)` distribution as `cliPqExpProjCoinLogged` under `wkgAdv S ℓ qStart A`. -/
theorem hopA_keygen_to_projCoinLogged (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    (Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        cliPqExpProjCoinLogged S run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles)
          realPEParams ℓ qep x25519DecT x25519EncT (wkgAdv S ℓ qStart A)) := by
  have hStart : A.run.IsQueryBoundP (fun q => q matches .inl (.inr _)) qStart :=
    isQueryBoundP_iff_a3 (fun q => by rcases q with ((_ | _) | _) | _ <;> simp) A.run qStart hA.2.1
  rw [← hopA3_lazyModelCoinLogged_eq_projCoinLogged S ℓ qep qStart hSetup hP hℓ run₀ hSpec
    x25519DecT x25519EncT A hStart]
  exact hopA012_flagged_sendTapes_eq_lazyModelCoinLogged S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir
    x25519DecT x25519EncT A

end

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3
