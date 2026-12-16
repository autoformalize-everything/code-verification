/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import LibsignalBinary.UntrustedSpecs.SignalSession.RecordInj
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Keygen.SlotCommon
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.CodecInj
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.ByteSpecs
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendEvalBridge
import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPure
import Symbolic.Proofs.Swarm.CREF.SendWire.StateInv
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.SHARED.SpqrBytesOblig
import Symbolic.Proofs.Swarm.TRREF.GrowthSend
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet

/-!
# Shared Direct-`ExplainsKeygen` `send` Slot (`SlotSend`)

Proves `send_step_explained` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr`: SPQR send/draw-size bridge via
`SendCoinsBridge`, inner `SignalMessage` and pending `PreKeySignalMessage`
concretization, `Step.messageEncrypt` trace/`stepView`/`ModelRunWFN`/ghost
framing, and `StepInvKg` preservation.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.Keygen.SlotSend

open scoped DY.Libsignal.Composed
open CryptoGames.CBC (AesKey Block blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey OutgoingTripleRatchet PublicKey
  SenderChain SessionState ShaCompress SignalMessage aesCbcEncrypt
  computeMac macLength serializeContent
)
open CryptoGames.LibsignalSessionApi (PendingKyberPreKey PendingPreKey)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (chainHmac chainKeySeed clampScalar)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  RecordExtras encodeRecordUnderExtras firstMessageBody pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.E2E.Record (bytesField lenField)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1 (
  decodeState encaps1 generate sendAfterStates spqrDeps spqrHkdfWith spqrV1 toSpqrModel
)
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoVerification.SignalSession (
  Address Inputs Outcome PqParty filesOf realCrypto realPEParams realPqxdhPrims sessionFile
)
open LibsignalBinary.UntrustedSpecs.SignalSession (encodeVarint_append_inj)
open DY (ExecTrace Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics Step VisEntry clamp concretizeAll concretizeRandom concretizeTrWire
  ecKey encDraws encSendEntry gamma gamma' kyberKey pendingPreKey pubBytes randTerm runSteps
  sessionHasDecrypted spqrKeyBytes stepView trWireBytes_canonical
)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen (
  BundlePreKeyIdsKg BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg
  ExplainsKeygen GhostWFKeygen KeygenBoot KeygenSetup KeygenSetupWF
  MatchesEventsKeygen OutputsMatchKeygen ReadCollisionKeygen
  RealPrimsMatchKg RunMatchesKeygen activeBobBaseKeyKg inputKindKg keygenIkSec
  keygenRegId nextBobBaseKeyKg realCliHooksKg realOpaqueSem realSpqrInitKg
  runEventOfKg runTraceN runWrappedKg scrubDir sentBodyKg setupRandomsAtN
  setupTraceN
)
open DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg (after)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (preKeyWire)
open DY.Libsignal.Refinement (
  EncodingVariation FieldItem HonestWF WireFields aesCbcEncryptSymbol
  encodeField encodeWith lastWithTag paddedVarint sha256CompressFunction
  trWireBytes tryFrom_encodeWith
)
open DY.Libsignal.Rust (RecordRec)
open DY.Libsignal.TripleRatchet (
  TREvent TRState isCurrentSnapshot kdfCk parseTrSignalMsg trHonestWireMsg
  trMsgKeys u32Max
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet.TREvent (SkippedKeyStored)
open DY.PersistentLocalState (getLocalState)
open DY.TrWire (canonicalVariation)
open LibsignalBinary.UntrustedSpecs.Cli (
  PqxdhPartyInSpecDomainFor ValidAddressPair ValidCliAddress addrOfParty
  encodeDirFor parseUuidBytes_length pqSendModelFor pqxdhSessionParamsFor
  serializeAddress serializeAddresses
)
open Swarm.Phase0WholeFunctionBridge (sessionToSessionRec)
open Symbolic.Proofs.DyWP.GhostFrame (
  GammaAgreeLt gammaAgreeLt_of_stampsLt_addr_sigma lt_of_stampsLt_randTerm
  matchesEventsAtKeygen_congr_of_stampsLt readCollisionKeygen_congr_of_gammaAgree
)
open Symbolic.Proofs.DyWP.StepWP (
  encodeRecordX_eq_recordBytesPending_of_wfPqFor pqxdhPartyInSpecDomainFor_update_session
  recInv_extract_stateRel recordCanon_triple_of_wfPqFor sessionFile_ne_baseKeysFile
)
open Symbolic.Proofs.Keygen.BootBridge (toByteVec_toList_of_len)
open Symbolic.Proofs.Keygen.SlotCommon (
  RcNodupLtKg aliceBaseKey_and_kyberNone_of_rb_kg drawsMatch_singleton_randTerm_eq_kg
  fieldWF_bytes_zero fieldWF_varint_zero gamma_randTerm_zero isCurrentSnapshot_unique_of_role_kg
  lastSent_encTr le_append_of_le lt_length_of_mem_setupRandomsAtN
  modelRunWFN_snoc_stateLoad_of_current_kg preCond_of_stepIn_kg
  stepInvAtKg_of_single_snapshot_step step_messageEncrypt_ok_inv
)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor StepInvAtKg StepInvKg finalInitIdsKg runSteps_append
  runSteps_le stepIn_next stepIn_ok stepIn_preCond_of stepsWF_append_iff
)
open Symbolic.Proofs.Swarm.UA.PendingPreKey (
  handshakeSessionValid_reachable pendingPreKey_eq_ppkOf
)
open Symbolic.Swarm.CREF.Cli (
  clamp_toList_eq_clampScalar hmacFnOf_interpOfParams interpOfParams
  mlkemOf_interpOfParams pqSession reachPqInvPure_of_wfPqFor
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
  sessionToRecordRecPending sha256CompressFunction_interpOfParams
)
open Symbolic.Swarm.CREF.Cli.Slots (
  pqSendModelFor_eq_some_some send_take_trSendDrawSize_spqrModelOf
  statesDrawSize trSendDrawSize trSendDrawSizeOf trSendDrawSizeOf_cases
  trSendDrawSizeOf_le_64
)
open Symbolic.Swarm.CREF.CliPure.SndPure (
  preKeySignalMessage_serialized_eq_preKeyWire serializeContent_some_addr_eq
)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (
  SpqrInitA2BKdf gamma_computeMac_tr gamma_kdfCk_fst_tr gamma_kdfCk_snd_tr
  gamma_spqrIdx_one gamma_spqrInit gamma_spqrSendKey gamma_spqrSendMsg
  gamma_spqrSendState gamma_symEnc_tr gamma_trMsgKeys_eq_generateKeys
  mut_exec_bind serializeContent_eq_append_bytesField5
  serializeContent_tr_eq_encodeWith
)
open Symbolic.Swarm.CREF.Grow (SpqrOooBounded)
open Symbolic.Swarm.CREF.SendWire (
  at?_append_eq_some at?_append_non_entry at?_append_of_lt
  at?_encTr_of_lt at?_eq_none_of_not_lt encMac encMsg encSt encTr
  encTr_length encWire exposures_encTr gamma_randTerm_ne_zero
  getLocalState_fst_encTr_new isFreshSendWire isFreshSendWire_encWire
  newRandoms_encTr setSendAddr updateFreshAt
)
open Symbolic.Swarm.CREF.TR (
  StateRel TRKeyShape eraseSkipped eraseUnmodelled gamma_spqrChainKey
  length_hmacWith normPending recordBytes_injective sessionOf
)
open Symbolic.Swarm.CREF.TR.FreshSigma (
  StampsLt at?_eq_some_of_getLocalState_some memoStampsLt_of_mem
)
open Symbolic.Swarm.CREF.TR.Pure (slots_NonEmptyV1Q slots_RecordCanonical_Q)
open Symbolic.Swarm.CREF.TR.RecvRep (gamma_concat)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrInitB spqrSendB_fresh_first_of_some)
open Symbolic.Swarm.TRREF (spqr_send_growth)
open Symbolic.Swarm.TRREF.SpqrSemOf (
  hmacFnOf hmacFnOfSha mlkemOf saltToBytes spqrDepsWithMac
  spqrDepsWithMac_hmacFnOfSha spqrModelOf spqrSendB spqrV1WithMac
  spqrV1WithMac_hmacFnOfSha
)

/-! ## 1. Closed `realOpaqueSem` ↔ `realPEParams` SPQR Send & Draw-Size Bridge -/

private noncomputable def realSpqrModel : SpqrModel :=
  spqrV1 realCrypto.F realPqxdhPrims.K

private noncomputable def realSendDrawSize (st : HwBytes) : Nat :=
  trSendDrawSize realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st

private noncomputable def realSendCoins (pq r_coins : HwBytes) : HwBytes :=
  r_coins.take (realSendDrawSize pq)

section SpqrBridge
variable {interp : ExternInterpretation}

private theorem realSpqr_interpOfParams (hmatch : RealPrimsMatchKg interp) :
    let i := interpOfParams interp realPEParams
    trSendDrawSizeOf i = realSendDrawSize ∧ spqrModelOf i = realSpqrModel := by
  intro i
  have hF : sha256CompressFunction i = realCrypto.F :=
    (sha256CompressFunction_interpOfParams interp realPEParams).trans hmatch.1.symm
  have hK : mlkemOf i = realPqxdhPrims.K := mlkemOf_interpOfParams interp realPEParams
  have hH : hmacFnOf i = hmacFnOfSha realCrypto.F :=
    hmacFnOf_interpOfParams interp realPEParams
  exact ⟨funext fun st => by unfold trSendDrawSizeOf realSendDrawSize; rw [hF, hK, hH],
    by unfold spqrModelOf realSpqrModel; rw [hF, hK, hH, spqrV1WithMac_hmacFnOfSha]⟩

private theorem realSendDrawSize_cases (hmatch : RealPrimsMatchKg interp) (st : HwBytes) :
    realSendDrawSize st = 0 ∨ realSendDrawSize st = 32 ∨ realSendDrawSize st = 64 := by
  rw [← (realSpqr_interpOfParams hmatch).1]
  exact trSendDrawSizeOf_cases (interpOfParams interp realPEParams) st

private theorem realSendDrawSize_le_64 (hmatch : RealPrimsMatchKg interp) (st : HwBytes) :
    realSendDrawSize st ≤ 64 := by
  rw [← (realSpqr_interpOfParams hmatch).1]
  exact trSendDrawSizeOf_le_64 (interpOfParams interp realPEParams) st

private theorem realSpqr_send_take_drawSize (hmatch : RealPrimsMatchKg interp) (st tape : HwBytes)
    (hlen : realSendDrawSize st ≤ tape.length) :
    realSpqrModel.send st (tape.take (realSendDrawSize st)) = realSpqrModel.send st tape := by
  obtain ⟨hd, hm⟩ := realSpqr_interpOfParams hmatch
  rw [← hd] at hlen ⊢; rw [← hm]
  exact (send_take_trSendDrawSize_spqrModelOf _ st tape hlen).1

private theorem realSpqr_send_take_of_ge_drawSize (hmatch : RealPrimsMatchKg interp)
    (pq tape : HwBytes) {n : Nat} (hd : realSendDrawSize pq ≤ n) (hn : n ≤ tape.length) :
    realSpqrModel.send pq (tape.take n) = realSpqrModel.send pq tape := by
  have h1 := realSpqr_send_take_drawSize hmatch pq (tape.take n) (by rw [List.length_take]; omega)
  have h2 := realSpqr_send_take_drawSize hmatch pq tape (Nat.le_trans hd hn)
  rw [List.take_take, Nat.min_eq_left hd] at h1; exact h1.symm.trans h2

end SpqrBridge

private theorem realSpqr_send_growth (pq rest pq' : HwBytes) (salt : Salt) (msgPq : HwBytes)
    (hb : SpqrOooBounded pq) (hlen : pq.length < 2 ^ 32)
    (h : realSpqrModel.send pq rest = some (pq', salt, msgPq)) :
    SpqrOooBounded pq' ∧ pq'.length ≤ pq.length + 2 ^ 17 := by
  have h' : (spqrV1WithMac realCrypto.F realPqxdhPrims.K
      (hmacFnOfSha realCrypto.F)).send pq rest = some (pq', salt, msgPq) := by
    rw [spqrV1WithMac_hmacFnOfSha]; exact h
  obtain ⟨k, hB⟩ : ∃ k, spqrSendB realCrypto.F realPqxdhPrims.K
      (hmacFnOfSha realCrypto.F) pq rest = some (pq', k, msgPq) := by
    cases salt with
    | none => exact ⟨[], by simp only [spqrSendB, h']⟩
    | some v => exact ⟨v.toList, by simp only [spqrSendB, h']⟩
  have hg := spqr_send_growth realCrypto.F realPqxdhPrims.K
    (hmacFnOfSha realCrypto.F) pq rest pq' k msgPq hb hlen hB
  exact ⟨hg.1, le_trans hg.2 (Nat.add_le_add_left (by decide : (2 : Nat) ^ 14 ≤ 2 ^ 17) _)⟩

private theorem gamma_spqrSend_realOpaqueSem (interp : ExternInterpretation) (g : Ghost)
    (stSpqr coinsTerm : DY.Bytes) {newPqState pqMsgBytes : HwBytes} {salt? : Salt}
    (hinit : SpqrInitA2BKdf stSpqr)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g stSpqr)
      (gamma interp (realOpaqueSem interp) g coinsTerm) =
      some (newPqState, salt?, pqMsgBytes)) :
    let S := realOpaqueSem interp
    gamma interp S g (DY.Spqr.spqrSend stSpqr coinsTerm).1 = newPqState ∧
    gamma interp S g (DY.Spqr.spqrSend stSpqr coinsTerm).2.1 =
      spqrKeyBytes (saltToBytes salt?) ∧
    gamma interp S g (DY.Spqr.spqrSend stSpqr coinsTerm).2.2 = pqMsgBytes := by
  dsimp only; set S := realOpaqueSem interp
  refine ⟨(gamma_spqrSendState interp S g stSpqr coinsTerm).trans
      (by change (match realSpqrModel.send _ _ with | some (st', _, _) => st' | none => []) = _; rw [hsend]),
    ?_, (gamma_spqrSendMsg interp S g stSpqr coinsTerm).trans
      (by change (match realSpqrModel.send _ _ with | some (_, _, msg) => msg | none => []) = _; rw [hsend])⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF stSpqr
  unfold DY.Spqr.spqrSend; dsimp only; split
  · next authKey params hx =>
    obtain ⟨rfl, _, _, hauth⟩ := hinit authKey params hx
    have hk : (gamma interp S g authKey).length = 32 := by
      rw [hauth, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_kdfExtract_tr]
      exact length_hmacWith _ _ _
    have hp : gamma interp S g DY.Libsignal.TripleRatchet.spqrA2B = [0#8] :=
      Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b interp S g
    rw [hx] at hpv; dsimp only at hpv
    let H := Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha realCrypto.F
    have hdeps := Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha realCrypto.F realPqxdhPrims.K
    have hinit_eq : spqrInitB realCrypto.F realPqxdhPrims.K H (gamma interp S g authKey) [0#8] =
        gamma interp S g stSpqr := by
      rw [← hp, ← hpv]
      change spqrInitB _ _ _ _ _ = gamma interp S g (DY.Spqr.spqrInit authKey DY.Libsignal.TripleRatchet.spqrA2B)
      rw [gamma_spqrInit]; change spqrInitB _ _ _ _ _ = realSpqrInitKg _ _
      unfold realSpqrInitKg spqrInitB; rw [hdeps]; rfl
    have hsendB : Symbolic.Swarm.SHARED.SpqrBytes.spqrSendB realCrypto.F realPqxdhPrims.K H
        (spqrInitB realCrypto.F realPqxdhPrims.K H (gamma interp S g authKey) [0#8])
        (gamma interp S g coinsTerm) = some (newPqState, saltToBytes salt?, pqMsgBytes) := by
      rw [hinit_eq]; unfold Symbolic.Swarm.SHARED.SpqrBytes.spqrSendB
      rw [show (Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac realCrypto.F realPqxdhPrims.K H).send =
          realSpqrModel.send by
        unfold Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac realSpqrModel
          CryptoVerification.LibsignalSpqrV1.spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
        rw [hdeps], hsend]
      cases salt? <;> rfl
    have hkey := (spqrSendB_fresh_first_of_some realCrypto.F realPqxdhPrims.K H
      (gamma interp S g authKey) (gamma interp S g coinsTerm)
      newPqState (saltToBytes salt?) pqMsgBytes hk hsendB).1
    rw [gamma_spqrChainKey, gamma_spqrIdx_one, hp]
    exact congrArg spqrKeyBytes hkey.symm
  · rw [gamma_spqrSendKey]; apply congrArg spqrKeyBytes
    change (match realSpqrModel.send _ _ with | some (_, some v, _) => v.toList | _ => []) = _
    rw [hsend]; cases salt? <;> rfl

private theorem realCrypto_aesCbcEncrypt_eq (interp : ExternInterpretation)
    (hmatch : RealPrimsMatchKg interp) (key : BitVec 256) (iv : BitVec 128) (pt : HwBytes) :
    aesCbcEncrypt realCrypto.E key iv pt =
      (interp aesCbcEncryptSymbol [pt, keyToBytes32 key, blockToBytesLE iv]).getD [] := by
  have henc := hmatch.2.1 pt (keyToBytes32 key) (blockToBytesLE iv)
    (by simp [CryptoGames.HMAC.keyToBytes32]) (by simp [CryptoGames.CBC.blockToBytesLE])
  dsimp only [realCliHooksKg] at henc
  have hiv_rt : bytesToBlock (blockToBytesLE iv) = iv := ByteSpecs.bytesToBlock_blockToBytesLE iv
  rw [LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet.bytesToKey32_keyToBytes32, hiv_rt] at henc
  rw [henc]; rfl

/-! ## 2. Address-Parametric `sendGhostCore` & Inner-Message Wire Bridge -/

private def sendGhostCore (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes) : Ghost :=
  setSendAddr
    { g with σ := updateFreshAt (updateFreshAt g.σ ts 32 pt) (ts + 1) coins.length coins }
    ts addrBytes

private theorem sendGhostCore_addr_encWire (g : Ghost) (st : TRState) (coinsLen ts : Nat)
    (pt coins addrBytes : HwBytes) :
    (sendGhostCore g ts pt coins addrBytes).addr (encWire st coinsLen ts) = addrBytes := by
  simp [sendGhostCore, setSendAddr, isFreshSendWire_encWire]

private theorem gamma_sendGhostCore_pt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes) :
    gamma interp S (sendGhostCore g ts pt coins addrBytes) (randTerm ts 32) = pt := by
  rw [gamma_randTerm_ne_zero _ _ _ ts 32 (by decide)]
  simp [sendGhostCore, setSendAddr, updateFreshAt]

private theorem gamma_sendGhostCore_coins_all (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins addrBytes : HwBytes) :
    gamma interp S (sendGhostCore g ts pt coins addrBytes)
      (randTerm (ts + 1) coins.length) = coins := by
  by_cases h : coins.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h
    exact gamma_randTerm_zero interp S _ (ts + 1)
  · rw [gamma_randTerm_ne_zero _ _ _ (ts + 1) coins.length h]
    simp [sendGhostCore, setSendAddr, updateFreshAt]

private theorem parseUuidPairs_eq_cli : ∀ l : List Char,
    LibsignalBinary.UntrustedSpecs.Cli.parseUuidPairs l =
      DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes.pairs
        (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) l
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    unfold LibsignalBinary.UntrustedSpecs.Cli.parseUuidPairs
      LibsignalBinary.UntrustedSpecs.Cli.lowerHexVal
      DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes.pairs
    rw [parseUuidPairs_eq_cli rest]

private theorem serializeAddresses_eq_cli (a b : Address) :
    serializeAddresses a b = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses a b := by
  unfold serializeAddresses DY.Libsignal.Composed.Refinement.Cli.serializeAddresses
    serializeAddress DY.Libsignal.Composed.Refinement.Cli.serializeAddress
    LibsignalBinary.UntrustedSpecs.Cli.parseUuidBytes
    DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes
  rw [parseUuidPairs_eq_cli, parseUuidPairs_eq_cli]

private theorem serializeAddresses_length_for {aA aB : Address} (hpair : ValidAddressPair aA aB) :
    (serializeAddresses aA aB).length = 36 := by
  unfold serializeAddresses serializeAddress
  simp [parseUuidBytes_length hpair.1.1, parseUuidBytes_length hpair.2.1.1]

private theorem encodeBytesField6_of_length_36 {addr : HwBytes} (hlen : addr.length = 36) :
    encodeBytesField 6 (some addr) =
      (if addr = [] then [] else encodeField 6 0 0 (.bytes addr)) := by
  have hne : addr ≠ [] := by rintro rfl; cases hlen
  simp only [hne, ↓reduceIte]; unfold encodeBytesField encodeField; dsimp only; rw [hlen]
  rw [show encodeKey 6 .lengthDelimited = paddedVarint (6 * 8 + 2) 0 by rw [paddedVarint]; decide,
    show encodeVarint (BitVec.ofNat 64 36) = paddedVarint 36 0 by rw [paddedVarint]; decide]

private theorem serializeContent_pendingFor_eq_trWireBytes (rk : PublicKey)
    (counter previousCounter : BitVec 32) (ctext pqMsgBytes addr : HwBytes)
    (haddr : addr.length = 36) (hct : ctext.length < 2 ^ 64) (hpq : pqMsgBytes.length < 2 ^ 64) :
    serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext pqMsgBytes (some addr) =
      trWireBytes addr canonicalVariation
        ⟨4, rk.bytes.toList, counter.toNat, previousCounter.toNat, ctext⟩ pqMsgBytes := by
  rw [serializeContent_some_addr_eq,
    serializeContent_tr_eq_encodeWith rk counter previousCounter ctext pqMsgBytes hct hpq,
    encodeBytesField6_of_length_36 haddr, trWireBytes_canonical]

private theorem ctext_and_pq_length_lt_of_inner_lt_for (F : ShaCompress) (macKey : BitVec 256)
    (rk : PublicKey) (counter previousCounter : BitVec 32) (ctext pqMsgBytes : HwBytes)
    (localId remote : IdentityKey) (addr : Option HwBytes)
    (hmsg : (SignalMessage.new F protoSignalCodec 4#8 macKey addr
      rk counter previousCounter ctext localId remote pqMsgBytes).serialized.length < 2 ^ 64) :
    ctext.length < 2 ^ 64 ∧ pqMsgBytes.length < 2 ^ 64 := by
  dsimp only [SignalMessage.new] at hmsg
  have h1 : ctext.length ≤ (serializeContent protoSignalCodec 4#8 rk counter
      previousCounter ctext [] none).length := by
    dsimp [serializeContent, protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode,
      encodeBytesField]
    simp only [List.length_append]; omega
  have h2 : pqMsgBytes.length ≤ (bytesField 5 pqMsgBytes).length := by
    unfold bytesField lenField; split_ifs with h <;> simp [h]; omega
  cases addr with
  | none => rw [List.length_append, serializeContent_eq_append_bytesField5, List.length_append] at hmsg; omega
  | some _ =>
    rw [List.length_append, serializeContent_some_addr_eq, List.length_append,
      serializeContent_eq_append_bytesField5, List.length_append] at hmsg; omega

private def honestExtras_kg (addr pq : HwBytes) : List FieldItem :=
  (if pq = [] then [] else [.extra 5 (.bytes pq) 0 0]) ++
    (if addr = [] then [] else [.extra 6 (.bytes addr) 0 0])

private def honestVar_kg (addr pq : HwBytes) : EncodingVariation :=
  ⟨4, [], 0, 0, [.known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0] ++
    honestExtras_kg addr pq⟩

private theorem trWireBytes_honestVar_kg (addr pq : HwBytes) (f : WireFields) :
    trWireBytes addr canonicalVariation f pq = encodeWith (honestVar_kg addr pq) f := by
  rw [trWireBytes_canonical]
  by_cases hpq : pq = [] <;> by_cases ha : addr = [] <;>
    simp [encodeWith, honestVar_kg, honestExtras_kg, canonicalVariation,
      DY.TrWire.FieldItem.encode, DY.Libsignal.Refinement.knownValue?, hpq, ha]

private theorem honestWF_honestVar_kg (addr pq : HwBytes) (f : WireFields) (hv : f.version = 4)
    (hrk : f.ratchetKey.length = 32) (hc : f.counter < 2 ^ 32) (hpc : f.previousCounter < 2 ^ 32)
    (hct : f.ciphertext.length < 2 ^ 64) (hpq : pq.length < 2 ^ 64) (ha : addr.length < 2 ^ 64) :
    HonestWF (honestVar_kg addr pq) f where
  version := by omega
  ratchetKey := hrk
  counter := hc
  previousCounter := hpc
  items := by
    intro it hit
    have hk : ∀ it ∈ honestExtras_kg addr pq,
        it = .extra 5 (.bytes pq) 0 0 ∨ it = .extra 6 (.bytes addr) 0 0 := by
      intro it h; unfold honestExtras_kg at h; split at h <;> split at h <;> simp_all
    simp only [honestVar_kg, List.cons_append, List.mem_cons, List.nil_append] at hit
    rcases hit with rfl | rfl | rfl | rfl | hit
    · exact ⟨_, rfl, fieldWF_bytes_zero (by omega) (by simp [honestVar_kg, hrk])⟩
    · exact ⟨_, rfl, fieldWF_varint_zero (by omega) (by dsimp [honestVar_kg]; omega)⟩
    · exact ⟨_, rfl, fieldWF_varint_zero (by omega) (by dsimp [honestVar_kg]; omega)⟩
    · exact ⟨_, rfl, fieldWF_bytes_zero (by omega) hct⟩
    · rcases hk it hit with rfl | rfl
      · exact fieldWF_bytes_zero (by omega) hpq
      · exact fieldWF_bytes_zero (by omega) ha
  lastRatchetKey := ⟨0, 0, by by_cases pq = [] <;> by_cases addr = [] <;>
    simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, *]⟩
  lastCounter := ⟨0, 0, by by_cases pq = [] <;> by_cases addr = [] <;>
    simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, *]⟩
  lastPreviousCounter := .inl ⟨0, 0, by by_cases pq = [] <;> by_cases addr = [] <;>
    simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, *]⟩
  lastCiphertext := ⟨0, 0, by by_cases pq = [] <;> by_cases addr = [] <;>
    simp [lastWithTag, honestVar_kg, honestExtras_kg, DY.TrWire.FieldItem.tag, *]⟩

/-! ## 3. `Step.messageEncrypt` Trace, `stepView`, `ModelRunWFN`, & Ghost Framing -/

private theorem step_messageEncrypt_ok {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ u32Max) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).ok tr = true := by
  refine (stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stateIdx, coinsLen, tr.length + 2) tr).trans ?_
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make]
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  have hkey : ((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
      (⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :
        DY.Network.ExecEntryT)).at? (tr.length + 2) : Option DY.Network.ExecEntryT) =
      some ⟨(DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :=
    at?_append_eq_some _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  simp only [DY.Trace.append_eq_1, randTerm] at hkey
  rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hst,
    Symbolic.Swarm.CREF.SendWire.getLocalState_run_eq_self]
  dsimp only
  simp [_root_.guard, hns,
    Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd,
    DY.Libsignal.TripleRatchet.logMessageKeyAndStore, DY.Traceful.run_pure,
    DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1, DY.Network.receiveMessage_eq_1,
    DY.ProtocolEvent.logEvent_eq_1, DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.getEntry_eq_1,
    DY.Traceful.run_mk, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hkey]

private theorem stepView_messageEncrypt_eq {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState} {wrap : Bool} {sendEntry : VisEntry}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ u32Max)
    (hsend : encSendEntry tr (encTr tr me stateIdx coinsLen st) stateIdx wrap = [sendEntry]) :
    stepView (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr wrap =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
        ((if coinsLen = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) coinsLen], .single, none⟩]) ++ [sendEntry]) := by
  have hnext : (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).next tr =
      encTr tr me stateIdx coinsLen st := by
    trans ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)).run tr).2.val
    · exact stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        (me, stateIdx, coinsLen, tr.length + 2) tr
    · rw [← Symbolic.Swarm.CREF.SendWire.run_bind_pure_val]
      exact Symbolic.Swarm.CREF.SendWire.encrypt_next_of_some hst hns
  unfold stepView
  rw [hnext, step_messageEncrypt_ok hst hns]
  dsimp only; rw [exposures_encTr, hsend, newRandoms_encTr]
  simp only [↓reduceIte, List.append_nil]
  by_cases hc : coinsLen = 0
  · subst hc; rfl
  · simp [encDraws, hc, DY.Libsignal.Composed.Refinement.rngEntry]

private theorem parseTrSignalMsg_encMsg_wire (st : TRState) (coinsLen ts : Nat)
    {pm : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (h : parseTrSignalMsg (encMsg st coinsLen ts) = some pm) :
    pm.wire = encWire st coinsLen ts := by
  unfold parseTrSignalMsg encMsg at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  rcases h with ⟨⟨wire, mac⟩, hsplit, _, _, rfl⟩
  have hlen : (DY.Concat.concat (encWire st coinsLen ts) (encMac st coinsLen ts)).length =
      (encWire st coinsLen ts).length + DY.Trunc.trunc8Length := by
    unfold encMac
    rw [DY.Concat.length_concat,
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.length_computeMac_tr]
  rw [hlen, Nat.add_sub_cancel, DY.Concat.split_concat] at hsplit
  exact (Prod.mk.inj (Option.some.inj hsplit)).1.symm

/-! ## 4. SPQR Draw-Size Lower Bound, `pqSendModelFor`, & `encTr` Coupling -/

private theorem realSpqrModel_send_eq_none_of_lt_drawSize (pq tape : HwBytes)
    (hlt : tape.length < realSendDrawSize pq) :
    realSpqrModel.send pq tape = none := by
  let F := realCrypto.F; let K := realPqxdhPrims.K; let D := spqrDepsWithMac F K (hmacFnOfSha F)
  have hdeps : D = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  change tape.length < trSendDrawSize F K (hmacFnOfSha F) pq at hlt; unfold trSendDrawSize at hlt
  have hnone : (toSpqrModel D (spqrHkdfWith F)).send pq tape = none := by
    unfold toSpqrModel CryptoVerification.LibsignalSpqrV1.send; dsimp only
    rcases hdec : decodeState D pq with _ | pb; · rfl
    rw [hdec] at hlt; dsimp only at hlt ⊢
    rcases hin : pb.inner with _ | v1; · simp [hin] at hlt
    rw [hin] at hlt; dsimp only at hlt ⊢
    rcases hfr : D.statesFromPb v1 with _ | st0; · rfl
    rw [hfr] at hlt; dsimp only [D, spqrDepsWithMac] at hlt ⊢
    have hbv : ∀ n, tape.length < n →
        CryptoVerification.LibsignalSpqrV1.bytesToVector? n (tape.take n) = none := fun n hn =>
      dite_eq_right (by rw [List.length_take]; omega)
    cases st0 with
    | keysUnsampled s =>
      simp only [statesDrawSize] at hlt
      have hgen : generate K tape = .error (.rngExhausted 64 tape.length) := by
        unfold generate; simp [CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE, hbv 64 hlt]
      simp [CryptoVerification.LibsignalSpqrV1.States.send,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header, hgen]; rfl
    | headerReceived s =>
      simp only [statesDrawSize] at hlt
      have henc : encaps1 K s.uc.hdr tape = .error (.rngExhausted 32 tape.length) := by
        unfold encaps1; simp [CryptoVerification.LibsignalSpqrV1.SHARED_SECRET_SIZE, hbv 32 hlt]
      simp [CryptoVerification.LibsignalSpqrV1.States.send,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1, henc]; rfl
    | _ => simp [statesDrawSize] at hlt
  rwa [hdeps] at hnone

private theorem realSpqrModel_send_msg_ne_nil_of_draw_pos {pq r_coins pq' pm : HwBytes}
    {salt : Salt} (hpos : 0 < realSendDrawSize pq)
    (hsend : realSpqrModel.send pq r_coins = some (pq', salt, pm)) : pm ≠ [] := by
  let F := realCrypto.F; let K := realPqxdhPrims.K; let D := spqrDepsWithMac F K (hmacFnOfSha F)
  have hdeps : D = spqrDeps F K := spqrDepsWithMac_hmacFnOfSha F K
  change 0 < trSendDrawSize F K (hmacFnOfSha F) pq at hpos; unfold trSendDrawSize at hpos
  have hsendD : (toSpqrModel D (spqrHkdfWith F)).send pq r_coins = some (pq', salt, pm) := hdeps ▸ hsend
  unfold toSpqrModel at hsendD; dsimp only at hsendD
  rcases htop : (CryptoVerification.LibsignalSpqrV1.send D (spqrHkdfWith F) pq r_coins).1 with _ | out <;>
    simp only [htop] at hsendD; · cases hsendD
  rcases hsalt : CryptoVerification.LibsignalSpqrV1.messageKeyToSalt? out.key with _ | s <;>
    simp only [hsalt] at hsendD; · cases hsendD
  rcases Prod.mk.inj (Option.some.inj hsendD) with ⟨_, hr⟩; rcases Prod.mk.inj hr with ⟨_, rfl⟩
  unfold CryptoVerification.LibsignalSpqrV1.send at htop
  rcases hdec : decodeState D pq with _ | pb; · simp [D, hdec] at hpos
  rcases hin : pb.inner with _ | v1; · simp [D, hdec, hin] at hpos
  rcases hfr : D.statesFromPb v1 with _ | st0; · simp [D, hdec, hin, hfr] at hpos
  simp only [hdec, hin, hfr] at htop
  rcases hst : (D.8 st0 r_coins).1 with _ | ⟨msg, key, st1⟩ <;> simp only [hst] at htop; · cases htop
  unfold sendAfterStates at htop; simp only [bind, Except.bind, pure, Except.pure] at htop
  repeat (any_goals (split at htop <;> try (cases htop; done)))
  all_goals (injection htop with h; subst h; simp_all)

private theorem aesCbcEncrypt_length_eq_kg (E : AesKey → Block → Block)
    (k₁ k₂ : AesKey) (iv₁ iv₂ : Block) (pt : HwBytes) :
    (aesCbcEncrypt E k₁ iv₁ pt).length = (aesCbcEncrypt E k₂ iv₂ pt).length := by
  have hblk : ∀ l : List (BitVec 128), (l.flatMap blockToBytesLE).length = 16 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b t ih =>
      have hb : (blockToBytesLE b).length = 16 := by simp [blockToBytesLE]
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, hb]; omega
  unfold aesCbcEncrypt; rw [hblk, hblk, List.Vector.toList_length, List.Vector.toList_length]

private theorem pq_not_nil_vs_nil_absurd_kg {p₁ p₂ pq₁ a₁ a₂ mac₁ mac₂ : HwBytes}
    (heq : p₁ ++ (encodeField 5 0 0 (.bytes pq₁) ++ a₁ ++ mac₁) = p₂ ++ (a₂ ++ mac₂))
    (hlen_p : p₁.length = p₂.length) (hmac₁ : mac₁.length = 8) (hmac₂ : mac₂.length = 8)
    (hpq₁ : pq₁ ≠ []) (ha₂ : a₂ = [] ∨ ∃ b₂, a₂ = encodeField 6 0 0 (.bytes b₂)) : False := by
  have hd := congrArg (List.drop p₁.length) heq
  rw [List.drop_left' rfl, List.drop_left' hlen_p.symm] at hd
  have h42 : paddedVarint 42 0 = [42#8] := by rw [paddedVarint]; decide
  rcases ha₂ with rfl | ⟨b₂, rfl⟩
  · have hlhs := congrArg List.length hd
    have hvn := List.length_pos_of_ne_nil (DY.Libsignal.Refinement.paddedVarint_ne_nil pq₁.length 0)
    have hpq_pos := List.length_pos_of_ne_nil hpq₁
    simp only [encodeField, h42, List.nil_append, List.length_append, List.length_cons,
      List.length_nil, hmac₁, hmac₂] at hlhs; omega
  · have h50 : paddedVarint 50 0 = [50#8] := by rw [paddedVarint]; decide
    have hh := congrArg List.head? hd
    simp only [encodeField, h42, h50, List.cons_append, List.head?_cons] at hh
    exact absurd hh (by decide)

private theorem realSendDrawSize_le_of_encMsg_eq {interp : ExternInterpretation} {g : Ghost}
    {st : TRState} {cLen ts : Nat} {pt coins fullCoins newPq pqMsg : HwBytes} {salt? : Salt}
    {sc : SenderChain} {localId remote : IdentityKey} {previousCounter : BitVec 32}
    {addrs : Option HwBytes} (hmatch : RealPrimsMatchKg interp)
    (hrk : sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st.dhs))
    (hidx : sc.chainKey.index = st.ns.toBitVec) (hpctr : previousCounter = st.pn.toBitVec)
    (hpt_gam : gamma interp (realOpaqueSem interp) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (realOpaqueSem interp) g (randTerm (ts + 1) cLen) = coins)
    (hcoins_len : coins.length = cLen)
    (hsend : realSpqrModel.send (gamma interp (realOpaqueSem interp) g st.spqr) fullCoins =
      some (newPq, salt?, pqMsg))
    (haddr_len : ∀ a, addrs = some a → a.length = 36)
    (hinner_eq :
      let mk := (sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?
      let ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
      let innerMsg := SignalMessage.new realCrypto.F protoSignalCodec 4#8 mk.macKey addrs
        sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote pqMsg
      innerMsg.serialized.length < 2 ^ 64 ∧
      gamma interp (realOpaqueSem interp) g (encMsg st cLen ts) = innerMsg.serialized) :
    realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr) ≤ cLen := by
  by_contra hlt_not
  have hlt_coins : coins.length < realSendDrawSize (gamma interp (realOpaqueSem interp) g st.spqr) := by
    omega
  have hpq_ne : pqMsg ≠ [] := realSpqrModel_send_msg_ne_nil_of_draw_pos (by omega) hsend
  set S := realOpaqueSem interp
  set coinsTerm := randTerm (ts + 1) cLen
  set pqTerm := (DY.Spqr.spqrSend st.spqr coinsTerm).2.2
  set keys := trMsgKeys (DY.Spqr.spqrSend st.spqr coinsTerm).2.1 (kdfCk st.cks).2
  set ctTerm := DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)
  set wireTerm := encWire st cLen ts
  set macTerm := encMac st cLen ts
  have hpq_gam : gamma interp S g pqTerm = [] := by
    dsimp only [pqTerm]; unfold DY.Spqr.spqrSend; split <;>
    · rw [gamma_spqrSendMsg]
      change (match realSpqrModel.send _ _ with | some (_, _, msg) => msg | none => []) = []
      rw [hcoins_gam, realSpqrModel_send_eq_none_of_lt_drawSize _ coins hlt_coins]
  have hlen_ck : (gamma interp S g keys.cipherKey).length = 32 := by
    dsimp only [keys, trMsgKeys]
    rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock1_tr]; exact length_hmacWith _ _ _
  have hlen_iv : ((gamma interp S g keys.iv).take 16).length = 16 := by
    have : (gamma interp S g keys.iv).length = 32 := by
      dsimp only [keys, trMsgKeys]
      rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock3_tr]; exact length_hmacWith _ _ _
    rw [List.length_take]; omega
  have hct_mod : gamma interp S g ctTerm =
      aesCbcEncrypt realCrypto.E (bytesToKey32 (gamma interp S g keys.cipherKey))
        (bytesToBlock ((gamma interp S g keys.iv).take 16)) pt := by
    dsimp only [ctTerm]
    have hiv_eq : blockToBytesLE (bytesToBlock ((gamma interp S g keys.iv).take 16)) =
        (gamma interp S g keys.iv).take 16 := ByteSpecs.blockToBytesLE_bytesToBlock _ hlen_iv
    rw [gamma_symEnc_tr, hpt_gam, realCrypto_aesCbcEncrypt_eq interp hmatch,
      LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet.keyToBytes32_bytesToKey32 hlen_ck, hiv_eq]
  let a_mod : HwBytes :=
    if g.addr wireTerm = [] then [] else encodeField 6 0 0 (.bytes (g.addr wireTerm))
  have hmod_eq : gamma interp S g (encMsg st cLen ts) = encodeWith canonicalVariation
      ⟨4, gamma interp S g (DY.DiffieHellman.dhPk st.dhs), st.ns.toNat, st.pn.toNat,
        gamma interp S g ctTerm⟩ ++ (a_mod ++ gamma interp S g macTerm) := by
    have hw : gamma interp S g wireTerm = encodeWith canonicalVariation
        ⟨4, gamma interp S g (DY.DiffieHellman.dhPk st.dhs), st.ns.toNat, st.pn.toNat,
          gamma interp S g ctTerm⟩ ++ a_mod := by
      dsimp only [a_mod, wireTerm, encWire, trHonestWireMsg]
      rw [DY.Libsignal.Composed.Refinement.gamma_trWireMsg, trWireBytes_canonical, hpq_gam]
      simp only [↓reduceIte, List.append_nil]; rfl
    change gamma interp S g (DY.Concat.concat wireTerm macTerm) = _
    rw [gamma_concat, hw, List.append_assoc]
  have hmac_mod : (gamma interp S g macTerm).length = 8 := by
    change (gamma interp S g (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract keys.macKey
      (DY.Concat.concat st.myIk (DY.Concat.concat st.peerIk wireTerm))))).length = 8
    rw [Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_trunc8_tr,
      Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_kdfExtract_tr,
      List.length_take, length_hmacWith]; decide
  dsimp only at hinner_eq; obtain ⟨hinner_lt, hser_eq⟩ := hinner_eq
  set mk := (sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?
  set ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt
  obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt_for realCrypto.F mk.macKey
    sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsg localId remote addrs hinner_lt
  set fReal : WireFields :=
    ⟨4, sc.ratchetKey.publicKey.bytes.toList, sc.chainKey.index.toNat, previousCounter.toNat, ctext⟩
  set fMod : WireFields :=
    ⟨4, gamma interp S g (DY.DiffieHellman.dhPk st.dhs), st.ns.toNat, st.pn.toNat,
      gamma interp S g ctTerm⟩
  have hlen_p : (encodeWith canonicalVariation fReal).length =
      (encodeWith canonicalVariation fMod).length := by
    have hct_l : ctext.length = (gamma interp S g ctTerm).length := by
      rw [hct_mod]; exact aesCbcEncrypt_length_eq_kg realCrypto.E _ _ _ _ pt
    have h1 : sc.chainKey.index.toNat = st.ns.toNat := by rw [hidx]; rfl
    have h2 : previousCounter.toNat = st.pn.toNat := by rw [hpctr]; rfl
    simp [encodeWith, canonicalVariation, DY.TrWire.FieldItem.encode,
      DY.Libsignal.Refinement.knownValue?, encodeField, hrk, h1, h2, hct_l, fReal, fMod]
  obtain ⟨a₁, hreal_eq⟩ : ∃ a₁ : HwBytes, (SignalMessage.new realCrypto.F protoSignalCodec 4#8
      mk.macKey addrs sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId
      remote pqMsg).serialized = encodeWith canonicalVariation fReal ++
        (encodeField 5 0 0 (.bytes pqMsg) ++ a₁ ++ computeMac realCrypto.F localId remote mk.macKey
          (serializeContent protoSignalCodec 4#8 sc.ratchetKey.publicKey sc.chainKey.index
            previousCounter ctext pqMsg addrs)) := by
    cases addrs with
    | none =>
      refine ⟨[], ?_⟩; change serializeContent _ _ _ _ _ _ _ none ++ _ = _
      rw [serializeContent_tr_eq_encodeWith _ _ _ _ _ hct_lt hpq_lt]; simp [fReal, hpq_ne, List.append_assoc]
    | some a =>
      have ha36 := haddr_len a rfl; have hane : a ≠ [] := by rintro rfl; cases ha36
      refine ⟨encodeField 6 0 0 (.bytes a), ?_⟩; change serializeContent _ _ _ _ _ _ _ (some a) ++ _ = _
      rw [serializeContent_pendingFor_eq_trWireBytes _ _ _ _ _ a ha36 hct_lt hpq_lt]
      simp [fReal, trWireBytes_canonical, hpq_ne, hane, List.append_assoc]
  exact pq_not_nil_vs_nil_absurd_kg (by rw [← hreal_eq, ← hser_eq, hmod_eq]) hlen_p
    (by unfold computeMac CryptoGames.HMAC.hmacSha256Trunc8; simp [CryptoGames.HMAC.hmacWith])
    hmac_mod hpq_ne (by dsimp only [a_mod]; split_ifs <;> [exact .inl rfl; exact .inr ⟨_, rfl⟩])

private theorem encTr_le_self (tr : ExecTrace) (me : Participant) (stateIdx cLen : Nat)
    (st : TRState) : tr ≤ encTr tr me stateIdx cLen st := by
  unfold encTr; dsimp only
  exact le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le
    (le_append_of_le (le_append_of_le (DY.Trace.append_le _ _) _) _) _) _) _) _

private theorem getEventAt_encTr_tr_ge_cases (tr : ExecTrace) (me : Participant)
    (stateIdx cLen : Nat) (st : TRState) {m : Nat} (hm_ge : tr.length ≤ m) {ev : TREvent}
    (hev : (encTr tr me stateIdx cLen st).getEventAt TREvent m = some ev) :
    ev = TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32) ∨
    ev = TREvent.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2
      (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cLen)).2.1 st.ns st.rIdx stateIdx := by
  unfold encTr at hev; dsimp only at hev; rw [DY.Trace.getEventAt_eq_1] at hev
  rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl] at hev
  have hlt_or : m = tr.length + 4 ∨ m = tr.length + 3 ∨ m < tr.length + 3 ∨ tr.length + 4 < m := by omega
  rcases hlt_or with rfl | rfl | hm3 | hm4
  · rw [at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])] at hev
    exact .inr (Option.some.inj hev).symm
  · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
      at?_append_eq_some _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])] at hev
    exact .inl (Option.some.inj hev).symm
  · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
      at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
    iterate 3 rw [at?_append_non_entry _ _ rfl] at hev
    rw [at?_eq_none_of_not_lt tr (by omega)] at hev; cases hev
  · rw [at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
    cases hev

private theorem eventLoggedAt_encTr_skipped_iff (tr : ExecTrace) (me : Participant)
    (stateIdx cLen : Nat) (st : TRState) {s : DY.Libsignal.TripleRatchet.SessionInfo}
    {pk seed : DY.Bytes} {n : UInt32} {rIdx src i : Nat} :
    (encTr tr me stateIdx cLen st).EventLoggedAt (SkippedKeyStored s pk n seed rIdx src) i ↔
      tr.EventLoggedAt (SkippedKeyStored s pk n seed rIdx src) i := by
  constructor
  · intro h
    by_cases hilt : i < tr.length
    · exact (Symbolic.Swarm.CREF.SendWire.eventLoggedAt_encTr_of_lt tr me stateIdx cLen st hilt).mp h
    · have hget : (encTr tr me stateIdx cLen st).getEventAt TREvent i =
          some (SkippedKeyStored s pk n seed rIdx src) := by
        rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 ..).mp h]
      rcases getEventAt_encTr_tr_ge_cases tr me stateIdx cLen st (Nat.le_of_not_lt hilt) hget with
        h1 | h1 <;> cases h1
  · intro h
    have hilt := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some
      (E := DY.ProtocolEvent.ExecEntryT TREvent) ((DY.Trace.EventLoggedAt_eq_1 ..).mp h)
    exact (Symbolic.Swarm.CREF.SendWire.eventLoggedAt_encTr_of_lt tr me stateIdx cLen st hilt).mpr h

private theorem isFreshSendWire_false_of_stampsLt_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {w : DY.Bytes}
    (h : StampsLt interp S g ts w) : isFreshSendWire ts w = false := by
  cases htrue : isFreshSendWire ts w with
  | false => rfl
  | true =>
    unfold isFreshSendWire at htrue
    rcases hx : w.view? DY.TrWire.TrWireMsg.SubF with _ | ⟨v, rk, c, pc, ct, pq, ev⟩ <;> simp only [hx] at htrue; · cases htrue
    rcases he : ct.view? DY.SymEnc.Enc.SubF with _ | ⟨k, iv, msg⟩ <;> simp only [he] at htrue; · cases htrue
    rcases hr : msg.view? DY.Random.Random with _ | r <;> simp only [hr] at htrue; · cases htrue
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htrue
    have hpv_x := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF w; rw [hx] at hpv_x
    unfold StampsLt gamma' at h
    rw [← hpv_x, DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)] at h
    have hct := memoStampsLt_of_mem (c := DY.Bytes.rec (concretizeAll interp S g) ct) h (by simp)
    have hpv_e := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct; rw [he] at hpv_e
    rw [← hpv_e, DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)
      (concretizeAll interp S g)] at hct
    have hmsg := memoStampsLt_of_mem (c := DY.Bytes.rec (concretizeAll interp S g) msg) hct (by simp)
    have hpv_r := DY.Bytes.pack_view? DY.Random.Random msg; rw [hr] at hpv_r
    rw [← hpv_r, DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hmsg
    simp only [concretizeRandom, show r.size ≠ 0 by omega, ↓reduceIte] at hmsg
    have hlt := hmsg r.pack r.pack (g.σ r.timestamp r.size) r (List.mem_cons_self ..) (DY.BytesView.view_pack r)
    omega

/-! ## 5. Full Shared `send` Slot (`send_step_explained`) -/

section SendHelpers
variable {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost} {tr : ExecTrace}
  {initIds : Option BundlePreKeyIdsKg} {p : Participant} {x : RecordExtras}
  {g_st : GhostState HwBytes} {st_m : TRState} {stateIdx : Nat}

private theorem step_messageEncryptAbort_ok_false (me : Participant) (stateIdx : Nat)
    (tr : ExecTrace) : (Step.messageEncryptAbort me stateIdx).ok tr = false := by
  change ((DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx).run tr).1.isSome = false
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
  rw [DY.Traceful.run_bind]
  rcases (getLocalState me stateIdx : Traceful TRState).run tr with ⟨_ | _, tr1⟩; · rfl
  dsimp only; rw [DY.Traceful.run_bind]
  rcases (DY.Random.genRand 32 : Traceful DY.Bytes).run tr1 with ⟨_ | _, _⟩; · rfl
  dsimp only; rw [DY.Traceful.run_failure]; rfl

private theorem normPending_sessionToRecordRecPending
    (s : CryptoGames.LibsignalSessionApi.Session HwBytes) :
    normPending (sessionToRecordRecPending s) = sessionToRecordRecPending s := by
  unfold normPending Symbolic.Swarm.CREF.TR.normPendingS sessionToRecordRecPending
  cases s.pendingPreKey <;> cases s.pendingKyberPreKey <;> simp

private theorem stateRel_extract_rr_snd {sc : SenderChain} {remote : IdentityKey}
    (hrel : StateRel interp (realOpaqueSem interp) g st_m (sessionToRecordRecPending (pqSession x g_st)))
    (hks : TRKeyShape interp (realOpaqueSem interp) g st_m)
    (hsc : g_st.session.senderChain = some sc) (hrem : g_st.session.remoteIdentity = some remote) :
    gamma interp (realOpaqueSem interp) g st_m.spqr = g_st.session.pqRatchetState ∧
    sc.chainKey.index = st_m.ns.toBitVec ∧
    keyToBytes32 sc.chainKey.key = gamma interp (realOpaqueSem interp) g st_m.cks ∧
    sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk st_m.dhs) ∧
    g_st.session.previousCounter = st_m.pn.toBitVec ∧
    g_st.session.localIdentity.serialize = gamma interp (realOpaqueSem interp) g st_m.myIk ∧
    remote.serialize = gamma interp (realOpaqueSem interp) g st_m.peerIk := by
  have h2 := hrel.2
  have hloc : g_st.session.localIdentity.serialize = gamma interp (realOpaqueSem interp) g st_m.myIk :=
    (congrArg DY.Libsignal.Rust.SessionRec.localIdentityPublic h2).trans hks.myIk_ser
  have hrem_ser : remote.serialize = gamma interp (realOpaqueSem interp) g st_m.peerIk := by
    have h := congrArg DY.Libsignal.Rust.SessionRec.remoteIdentityPublic h2
    dsimp only [eraseSkipped, eraseUnmodelled, sessionOf, sessionToRecordRecPending,
      sessionToSessionRec, pqSession] at h
    rw [hrem] at h; exact h.trans hks.peerIk_ser
  have hsc_eq := congrArg DY.Libsignal.Rust.SessionRec.senderChain h2
  dsimp only [eraseSkipped, eraseUnmodelled, sessionOf, sessionToRecordRecPending,
    sessionToSessionRec, pqSession] at hsc_eq
  rw [hsc] at hsc_eq; simp only [Option.map_some, Option.some.injEq] at hsc_eq
  have hck := congrArg DY.Libsignal.Rust.ChainRec.chainKey hsc_eq
  simp only [Swarm.Phase0WholeFunctionBridge.senderChainToChainRec, Option.some.injEq, Prod.mk.injEq] at hck
  have hrk := (List.cons.inj (congrArg DY.Libsignal.Rust.ChainRec.senderRatchetKey hsc_eq)).2
  exact ⟨(congrArg DY.Libsignal.Rust.SessionRec.pqRatchetState h2).symm, hck.1, hck.2,
    hrk.trans (by rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg]; rfl),
    congrArg DY.Libsignal.Rust.SessionRec.previousCounter h2, hloc, hrem_ser⟩

private theorem recordCanonical_Q_unique_session {bs : HwBytes}
    {s₁ s₂ : CryptoGames.LibsignalSessionApi.Session HwBytes} (hlen : bs.length < 2 ^ 63)
    (h1 : slots_RecordCanonical_Q slots_NonEmptyV1Q bs s₁)
    (h2 : slots_RecordCanonical_Q slots_NonEmptyV1Q bs s₂) :
    sessionToRecordRecPending s₁ = sessionToRecordRecPending s₂ := by
  have hr1 := h1.1.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s₁ (h1.1 ▸ hlen)).symm
  have hr2 := h2.1.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s₂ (h2.1 ▸ hlen)).symm
  have hnp := recordBytes_injective (hr1.symm.trans hr2)
  rwa [normPending_sessionToRecordRecPending, normPending_sessionToRecordRecPending] at hnp

private theorem preKeyWire_msg_inj_snd {preKeyId : Option (BitVec 32)} {spkId kpkId regId : BitVec 32}
    {ik ek ct m₁ m₂ : HwBytes}
    (h : preKeyWire preKeyId spkId kpkId regId ik ek ct m₁ =
      preKeyWire preKeyId spkId kpkId regId ik ek ct m₂) : m₁ = m₂ := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode at h
  injection h with _ h1; injection h1 with _ h2
  simp only [List.append_assoc] at h2
  have h3 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h2))
  have h4 := List.append_cancel_right (by simpa [List.append_assoc] using h3 :
    encodeBytesField 4 (some m₁) ++ (encodeUint32Field 5 (some regId) ++
      encodeUint32Field 6 (some spkId) ++ encodeUint32Field 7 (some kpkId) ++
      encodeBytesField 8 (some (0x08#8 :: ct))) =
    encodeBytesField 4 (some m₂) ++ (encodeUint32Field 5 (some regId) ++
      encodeUint32Field 6 (some spkId) ++ encodeUint32Field 7 (some kpkId) ++
      encodeBytesField 8 (some (0x08#8 :: ct))))
  unfold encodeBytesField at h4; dsimp only at h4
  exact (encodeVarint_append_inj (by simpa [List.append_assoc] using h4)).2

private theorem keyPairOf_pubKey_clamp_eq_pubBytes_snd {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (hlen : bs.length = 32) :
    (CryptoVerification.E2E.keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes.toList =
      pubBytes interp (clamp bs) := by
  have hcl_len : (clamp bs).length = 32 := by unfold clamp; simp [hlen]
  have hcl_cl := DY.Libsignal.Composed.Refinement.clamp_clamp bs
  have hcl_idem : clampScalar (toByteVec 32 (clamp bs)) = toByteVec 32 (clamp bs) := by
    apply List.Vector.eq
    rw [← clamp_toList_eq_clampScalar, toByteVec_toList_of_len hcl_len, hcl_cl]
  unfold CryptoVerification.E2E.keyPairOf pubBytes
  simp only [hcl_idem, hcl_cl]
  rw [← toByteVec_toList_of_len hcl_len, hmatch.2.2.2.2.1 (toByteVec 32 (clamp bs))]; rfl

private theorem normPending_and_stateRel_of_recInv_snd {rec_w : RecordRec}
    (hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st =
      DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending (pqSession x g_st)))
    (hdisj : encodeRecordUnderExtras (fun _ => x) g_st =
        DY.Libsignal.Composed.Refinement.recordBytes rec_w ∨
      ∃ rr', encodeRecordUnderExtras (fun _ => x) g_st =
        DY.Libsignal.Composed.Refinement.recordBytes rr' ∧ rec_w = { rr' with previous := [] })
    (hrel_w : StateRel interp (realOpaqueSem interp) g st_m rec_w) :
    let rr₀ := sessionToRecordRecPending (pqSession x g_st)
    StateRel interp (realOpaqueSem interp) g st_m rr₀ ∧
    rec_w.current.receiverChains = rr₀.current.receiverChains := by
  obtain ⟨hrel, hrc⟩ := recInv_extract_stateRel
    (hdisj.imp (fun h => h.symm.trans hrec₀_rb) fun ⟨rr', h, hr⟩ => ⟨rr', h.symm.trans hrec₀_rb, hr⟩) hrel_w
  exact ⟨(Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff
    interp (realOpaqueSem interp) g st_m (pqSession x g_st)).mpr hrel, hrc⟩

private theorem pendingPreKey_none_of_recCanon_false_snd
    (hrc : Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks (realOpaqueSem interp)
      g tr initIds p (encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st =
      DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending (pqSession x g_st)))
    (hrec₀_lt63 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 63)
    (hcanon₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g_st) (pqSession x g_st))
    (hst_m : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st_m)
    (hcur_m : isCurrentSnapshot tr stateIdx = true) (hpp : g_st.session.pendingPreKey = false) :
    pendingPreKey tr stateIdx = none := by
  rcases hrc with ⟨_, hpp_tr⟩ | ⟨_, halice⟩ | ⟨rr', hrb', hprev', _⟩
  · exact hpp_tr st_m stateIdx hst_m hcur_m
  · exfalso
    obtain ⟨sess₀, _, _, _, _, _, _, _, _, _, _, hcan_s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp_s, _⟩ := halice
    have hpp_eq := congrArg (fun r => r.current.pendingPreKey)
      (recordCanonical_Q_unique_session hrec₀_lt63 hcanon₀ hcan_s)
    simp only [sessionToRecordRecPending, pqSession, hpp, hpp_s] at hpp_eq; simp at hpp_eq
  · exfalso; rw [hrec₀_rb] at hrb'
    exact hprev' (congrArg DY.Libsignal.Rust.RecordRec.previous (recordBytes_injective hrb')).symm

private theorem aliceInitPending_match_snd
    (hrc : Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks (realOpaqueSem interp)
      g tr initIds p (encodeRecordUnderExtras (fun _ => x) g_st))
    (hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st =
      DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending (pqSession x g_st)))
    (hrec₀_lt32 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20)
    (hcanon₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g_st) (pqSession x g_st))
    (hpp : g_st.session.pendingPreKey = true) :
    p = ks.alice ∧
    ∃ (items₀ : PendingPreKey) (kpk₀ : PendingKyberPreKey) (st_a : TRState)
      (stateIdx_a ekIdx ctIdx : Nat) (ek ct : DY.Bytes) (recR₀ : RecordRec),
      ((getLocalState ks.alice stateIdx_a : Traceful TRState).run tr).1 = some st_a ∧
      isCurrentSnapshot tr stateIdx_a = true ∧ st_a.initiator = true ∧ st_a.peer = ks.bob ∧
      tr.getMessageSentAt ekIdx = some ek ∧ tr.getMessageSentAt ctIdx = some ct ∧
      pendingPreKey tr stateIdx_a = some (ek, ct) ∧
      initIds = some ⟨items₀.preKeyId, items₀.signedPreKeyId, kpk₀.preKeyId⟩ ∧
      x.pending = items₀ ∧ x.kyber = some kpk₀ ∧ x.localRegistrationId = keygenRegId ks.coinsA ∧
      items₀.timestamp = 0#64 ∧
      items₀.baseKey.serialize = ecKey (gamma interp (realOpaqueSem interp) g ek) ∧
      kpk₀.ciphertext = kyberKey (gamma interp (realOpaqueSem interp) g ct) ∧
      encodeRecordUnderExtras (fun _ => x) g_st = DY.Libsignal.Composed.Refinement.recordBytes recR₀ ∧
      (∀ ch ∈ recR₀.current.receiverChains, ch.messageKeys = []) ∧
      (recR₀.current.receiverChains.map DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup := by
  rcases hrc with ⟨hsteady, _⟩ | ⟨hca, halice⟩ | ⟨rr', hrb', hprev', _⟩
  · exfalso
    obtain ⟨sess₀, hcan_s, _, _, _, _, hpp_none, _, _⟩ := hsteady hrec₀_lt32
    have hpp_eq := congrArg (fun r => r.current.pendingPreKey)
      (recordCanonical_Q_unique_session (by omega) hcanon₀ hcan_s)
    simp only [sessionToRecordRecPending, pqSession, hpp, hpp_none] at hpp_eq; simp at hpp_eq
  · obtain ⟨sess₀, _, _, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct, hcan_s, _, _,
      hst_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, hids_eq, hreg_s, _, _, _, _, _,
      _, _, _, _, hpp_s, hts0_s, hbk_s, hkpk_s, hct_s, _, recR₀, hrecR₀_rb, _, _, hmk_nil₀, hnd_rc₀⟩ := halice
    have heq_rr := recordCanonical_Q_unique_session (by omega) hcanon₀ hcan_s
    have hpp_eq : x.pending = items₀ := by
      have h := congrArg (fun r => r.current.pendingPreKey) heq_rr
      simp only [sessionToRecordRecPending, pqSession, hpp, hpp_s, ↓reduceIte,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact DY.Libsignal.Composed.Refinement.Cli.SDet.encPendingPreKeyX_inj h.1
    have hxk_eq : x.kyber = some kpk₀ := by
      have h := congrArg (fun r => r.current.pendingKyberPreKey) heq_rr
      simp only [sessionToRecordRecPending, pqSession, hpp, hkpk_s, ↓reduceIte] at h
      rcases hxk : x.kyber with _ | kpk; · rw [hxk] at h; cases h
      rw [hxk] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [DY.Libsignal.Composed.Refinement.Cli.SDet.encPendingKyberX_inj h.1]
    exact ⟨hca, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct, recR₀,
      hst_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, hids_eq, hpp_eq, hxk_eq,
      (congrArg (fun r => r.current.localRegistrationId) heq_rr).trans hreg_s,
      hts0_s, hbk_s, hct_s, hrecR₀_rb, hmk_nil₀, hnd_rc₀⟩
  · exfalso; rw [hrec₀_rb] at hrb'
    exact hprev' (congrArg DY.Libsignal.Rust.RecordRec.previous (recordBytes_injective hrb')).symm

private abbrev sendSigMsg (ver : BitVec 8) (sc : SenderChain) (salt? : Salt)
    (addrs : Option HwBytes) (pctr : BitVec 32) (pt : HwBytes)
    (loc rem : IdentityKey) (pqMsg : HwBytes) : SignalMessage :=
  let mk := (sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?
  SignalMessage.new realCrypto.F protoSignalCodec ver mk.macKey addrs
    sc.ratchetKey.publicKey sc.chainKey.index pctr
    (aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv pt) loc rem pqMsg

private theorem encryptAddresses_and_innerMsg_snd (hwf : KeygenSetupWF ks)
    {accepted : List HwBytes} {st : PqParty} {d : DirectorySnapshot} {sc : SenderChain}
    {remote : IdentityKey} {salt? : Salt} {pqMsg pt : HwBytes} {innerMsg : SignalMessage}
    (hP : PartyInvFor interp realPEParams ks accepted p st d) (hsess : st.session = some (x, g_st))
    (h_ver4 : g_st.session.sessionVersion = 4#32)
    (hinner_eq : innerMsg = sendSigMsg (BitVec.ofNat 8 g_st.session.version.toNat) sc salt?
      (g_st.session.encryptAddresses
        ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party))
      g_st.session.previousCounter pt g_st.session.localIdentity remote pqMsg)
    (hca_if : g_st.session.pendingPreKey = true → p = ks.alice) :
    let addrs : Option HwBytes :=
      if g_st.session.pendingPreKey then some (serializeAddresses ks.aliceAddr ks.bobAddr) else none
    innerMsg = sendSigMsg 4#8 sc salt? addrs g_st.session.previousCounter pt
      g_st.session.localIdentity remote pqMsg ∧
    (∀ a, addrs = some a → a.length = 36) := by
  intro addrs
  have haddr_eq : g_st.session.encryptAddresses
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_st.party) = addrs := by
    unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses
    cases hpp : g_st.session.pendingPreKey with
    | false => simp [addrs, hpp]
    | true =>
      have hgp : g_st.party = .A := by
        rw [(hP.session_reach x g_st hsess).2, hP.party_eq, hca_if hpp]
        simp [Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf]
      simp only [addrs, hpp, ↓reduceIte, hgp, pqxdhSessionParamsFor]
      exact LibsignalBinary.UntrustedSpecs.Cli.serializedAddressesFor_eq_serializeAddresses
        hwf.2.1.1 hwf.2.1.2.1
  have hv : g_st.session.version = 4#32 := by simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
  refine ⟨by rw [hinner_eq, haddr_eq, hv]; rfl, fun a ha => ?_⟩
  dsimp only [addrs] at ha; split_ifs at ha
  injection ha with ha'; rw [← ha']; exact serializeAddresses_length_for hwf.2.1

private theorem sessionRecord_len_lt32_snd {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_st : GhostState HwBytes}
    (hpeer_valid : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hsess : st.session = some (x, g_st)) :
    (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20 := by
  have hle := (hwf_st.2.1 (sessionFile (addrOfParty aA aB st.party.other),
      encodeRecordUnderExtras (fun _ => x) g_st) (by unfold encodeDirFor; simp [hsess])).2
    fun idx => sessionFile_ne_baseKeysFile hpeer_valid idx
  dsimp only at hle; unfold CryptoVerification.SignalSession.fileCapBytes at hle; omega

private theorem firstMessageBody_eq_preKeyWire_snd {wire : HwBytes} {kpk₀ : PendingKyberPreKey}
    {innerMsg : SignalMessage} {ekBytes ctBytes ikSer : HwBytes}
    (hwire_eq : wire = (if g_st.session.pendingPreKey then wirePrekey :: firstMessageBody x g_st.session innerMsg
      else wireWhisper :: innerMsg.serialized))
    (hpp : g_st.session.pendingPreKey = true) (h_ver4 : g_st.session.sessionVersion = 4#32)
    (hxk_eq : x.kyber = some kpk₀) (hbk_eq : x.pending.baseKey.serialize = ecKey ekBytes)
    (hik_eq : g_st.session.localIdentity.serialize = ikSer)
    (hct_eq : kpk₀.ciphertext = kyberKey ctBytes)
    (hct_len : (kyberKey ctBytes).length < 2 ^ 64) (hinner_lt : innerMsg.serialized.length < 2 ^ 64) :
    wire = preKeyWire x.pending.preKeyId x.pending.signedPreKeyId kpk₀.preKeyId
      x.localRegistrationId ikSer ekBytes ctBytes innerMsg.serialized := by
  have hpw := preKeySignalMessage_serialized_eq_preKeyWire x.localRegistrationId
    x.pending.preKeyId x.pending.signedPreKeyId kpk₀.preKeyId ekBytes ctBytes x.pending.baseKey
    g_st.session.localIdentity ikSer innerMsg hbk_eq hik_eq hct_len hinner_lt
  rw [← hpw, hwire_eq]; simp only [hpp, ↓reduceIte]; unfold firstMessageBody; rw [hxk_eq]
  have hv : g_st.session.version = 4#32 := by
    simp [CryptoGames.LibsignalSession.SessionState.version, h_ver4]
  simp only [Option.map_some, hv, hct_eq]; rfl

end SendHelpers

private structure SendStepCtx (interp : ExternInterpretation) (ks : KeygenSetup) (t : CliTurnKg)
    (evs : List CliEventKg) (accepted : List HwBytes) (c : CliCallKg) (peer : Address)
    (wire : HwBytes) (files : DirectorySnapshot) (st : PqParty) (x : RecordExtras)
    (g_st : GhostState HwBytes) (sc : SenderChain) (remote : IdentityKey)
    (newPq pqMsg : HwBytes) (salt? : Salt) (nextCk : ChainKey) (innerMsg : SignalMessage)
    (s' : SessionState HwBytes) : Prop where
  hagree : RealPrimsMatchKg interp
  hwf : KeygenSetupWF ks
  hcmd : c.cmd = .send peer
  hcoins_len : c.coins.length = 64
  hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c
  hP : PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party)
  hdeq'_pair : CryptoVerification.SignalSession.DirReadEquiv (scrubDir files) (filesOf
      (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
        (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
        (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
        { st with session := some (x, { g_st with session := s' }) }))
  hsc_eq : g_st.session.senderChain = some sc
  hrem_eq : g_st.session.remoteIdentity = some remote
  hspqr_send : realSpqrModel.send g_st.session.pqRatchetState c.coins = some (newPq, salt?, pqMsg)
  hnextCk : sc.chainKey.nextChainKey realCrypto.F = .ok nextCk
  hinner_std : innerMsg = sendSigMsg 4#8 sc salt?
    (if g_st.session.pendingPreKey then some (serializeAddresses ks.aliceAddr ks.bobAddr) else none)
    g_st.session.previousCounter c.stdin g_st.session.localIdentity remote pqMsg
  haddrs_36 : ∀ a,
    (if g_st.session.pendingPreKey then some (serializeAddresses ks.aliceAddr ks.bobAddr) else none) = some a →
    a.length = 36
  hs'_eq : s' = { g_st.session with
    senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq }
  hwire_eq : wire = (if g_st.session.pendingPreKey then wirePrekey :: firstMessageBody x g_st.session innerMsg
    else wireWhisper :: innerMsg.serialized)
  hrec₀ : t.records ks c.party = some (encodeRecordUnderExtras (fun _ => x) g_st)
  hrec₁ : (t.after ks c 0 wire files).records ks c.party =
    some (encodeRecordUnderExtras (fun _ => x) { g_st with session := s' })
  hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q
  hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_st =
    DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending (pqSession x g_st))
  hrec₁_rb : encodeRecordUnderExtras (fun _ => x) { g_st with session := s' } =
    DY.Libsignal.Composed.Refinement.recordBytes
      (sessionToRecordRecPending (pqSession x { g_st with session := s' }))
  hrec₀_lt32 : (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20
  hrec₁_lt32 : (encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }).length < 2 ^ 32 - 2 ^ 20
  hcanon₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q
    (encodeRecordUnderExtras (fun _ => x) g_st) (pqSession x g_st)
  hcanon₁ : slots_RecordCanonical_Q slots_NonEmptyV1Q
    (encodeRecordUnderExtras (fun _ => x) { g_st with session := s' })
    (pqSession x { g_st with session := s' })
  hinScope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP
    ⟨some (pqSession x { g_st with session := s' })⟩
  hscope₁ : Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP slots_NonEmptyV1Q
    ⟨some (pqSession x { g_st with session := s' })⟩
  hooo₁_pq : SpqrOooBounded newPq
  hinner_lt : innerMsg.serialized.length < 2 ^ 64
  h_ver4 : g_st.session.sessionVersion = 4#32
  hkyb_len : ∀ k, x.kyber = some k → k.ciphertext.length = 1569
  hloc_ik_of_alice : c.party = ks.alice →
    g_st.session.localIdentity.serialize = ecKey (pubBytes interp (keygenIkSec ks.coinsA))
  hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized]
  hids_snoc : finalInitIdsKg (evs ++ [.run (runEventOfKg c (some (0, wire)))]) = finalInitIdsKg evs

section SendCtx
variable {interp : ExternInterpretation} {ks : KeygenSetup} {t : CliTurnKg}
  {evs : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg} {peer : Address}
  {wire : HwBytes} {files : DirectorySnapshot} {st : PqParty} {x : RecordExtras}
  {g_st : GhostState HwBytes} {sc : SenderChain} {remote : IdentityKey}
  {newPq pqMsg : HwBytes} {salt? : Salt} {nextCk : ChainKey} {innerMsg : SignalMessage}
  {s' : SessionState HwBytes}

private theorem pending_wire_eq_preKeyWire_snd
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg
      salt? nextCk innerMsg s')
    {g : Ghost} {items₀ : PendingPreKey} {kpk₀ : PendingKyberPreKey} {ek ct : DY.Bytes}
    (hpp : g_st.session.pendingPreKey = true) (hca : c.party = ks.alice)
    (hpp_eq : x.pending = items₀) (hxk_eq : x.kyber = some kpk₀)
    (hreg_eq : x.localRegistrationId = keygenRegId ks.coinsA)
    (hbk_s : items₀.baseKey.serialize = ecKey (gamma interp (realOpaqueSem interp) g ek))
    (hct_s : kpk₀.ciphertext = kyberKey (gamma interp (realOpaqueSem interp) g ct)) :
    wire = preKeyWire items₀.preKeyId items₀.signedPreKeyId kpk₀.preKeyId
      (keygenRegId ks.coinsA) (ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
      (gamma interp (realOpaqueSem interp) g ek) (gamma interp (realOpaqueSem interp) g ct)
      innerMsg.serialized := by
  have h := firstMessageBody_eq_preKeyWire_snd ctx.hwire_eq hpp ctx.h_ver4 hxk_eq
    (hpp_eq.symm ▸ hbk_s) (ctx.hloc_ik_of_alice hca) hct_s
    (by rw [← hct_s, ctx.hkyb_len kpk₀ hxk_eq]; omega) ctx.hinner_lt
  rwa [hpp_eq, hreg_eq] at h

private theorem gammaAgreeLt_of_agree_snd (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g₁ g₂ : Ghost) (ts : Nat) (hσ : ∀ j n, j < ts → g₂.σ j n = g₁.σ j n)
    (haddr : ∀ w, isFreshSendWire ts w = false → g₂.addr w = g₁.addr w) :
    GammaAgreeLt i S g₁ g₂ ts :=
  gammaAgreeLt_of_stampsLt_addr_sigma i S
    (fun w hw => haddr w (isFreshSendWire_false_of_stampsLt_kg hw)) hσ

private theorem send_view_of_pending_snd {tr : ExecTrace} {st_m : TRState}
    {stateIdx cLen : Nat} {wrap : Bool} {sendEntry : VisEntry}
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg
      salt? nextCk innerMsg s')
    (hpp : g_st.session.pendingPreKey = wrap)
    (hst : ((getLocalState c.party stateIdx : Traceful TRState).run tr).1 = some st_m)
    (hns : st_m.ns ≠ u32Max)
    (hsend : encSendEntry tr (encTr tr c.party stateIdx cLen st_m) stateIdx wrap = [sendEntry]) :
    stepView (Step.messageEncrypt c.party stateIdx cLen (tr.length + 2)) tr
        (runWrappedKg (runEventOfKg c (some (0, wire)))) =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
        ((if cLen = 0 then []
          else [⟨.rng, [randTerm (tr.length + 1) cLen], .single, none⟩]) ++ [sendEntry]) := by
  have hwrap : runWrappedKg (runEventOfKg c (some (0, wire))) = wrap := by
    unfold runWrappedKg; simp only [runEventOfKg, ctx.hcmd, ctx.hwire_eq, hpp]; cases wrap <;> rfl
  rw [hwrap]; exact stepView_messageEncrypt_eq hst hns hsend

private theorem send_step_witness {Rel : Inputs → Option Outcome → Prop} {kb : KeygenBoot Rel ks}
    (hInv : StepInvKg interp ks kb t evs accepted)
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg
      salt? nextCk innerMsg s')
    (hsent_lt : t.sent.length < 2 ^ 32 - 1) :
    let ev := runEventOfKg c (some (0, wire))
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
        (evs ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
        (evs ++ [.run ev]) := by
  dsimp only; set ev : RunEvent := runEventOfKg c (some (0, wire))
  have hev_input : ev.input = c.stdin := by
    unfold ev runEventOfKg DY.Libsignal.Composed.Refinement.Keygen.runInputKg; rw [ctx.hcmd]
  let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by dsimp only [rec₀]; have := ctx.hrec₀_lt32; omega
  obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
  have hi₀ := hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀
  set tr₀ := runTraceN ks ss₀
  have htr₀_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp
    (realOpaqueSem interp) g₀ tr₀.length
    (Symbolic.Proofs.Keygen.SlotEnv.modelRunWFN_reachable hE₀.2.2.2.1) (Nat.le_refl _)
  have hvis₀_lt := Symbolic.Proofs.DyWP.GhostFrame.visStampsLt_of_matchesEventsAtKeygen
    (Nat.le_refl _) htr₀_lt hE₀.2.2.2.1.2.1 hE₀.2.2.2.1.2.2.1 (DY.Trace.le_refl _) hE₀.2.2.2.2
  have hsetup_lt : ∀ p ∈ setupRandomsAtN ks, p.1 < tr₀.length := fun _ hp =>
    Nat.lt_of_lt_of_le (lt_length_of_mem_setupRandomsAtN hp)
      (DY.Trace.length_le _ _ (runSteps_le ss₀ (setupTraceN ks)))
  obtain ⟨_, rec_w, st_m, stateIdx, hrec_disj, hst_m, hcur_m, hrel_w, _, hks_m, _⟩ :=
    hi₀.recInv c.party rec₀ ctx.hrec₀
  obtain ⟨hrel_m, _⟩ := normPending_and_stateRel_of_recInv_snd ctx.hrec₀_rb hrec_disj hrel_w
  have hns_ne : st_m.ns ≠ u32Max := fun hmax => by
    have := hi₀.nsBound c.party stateIdx st_m hst_m
    have h1 : st_m.ns.toNat = 4294967295 := by rw [hmax]; rfl
    omega
  have hinit_kdf := Symbolic.Proofs.DyWP.TraceWP.spqrInitA2BKdf_of_getLocalState_runTraceN
    (Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen hE₀.2.2.2.2) hst_m
  have hst_m_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr₀_lt
    (at?_eq_some_of_getLocalState_some hst_m)
  obtain ⟨hspqr_gam₀, hidx_eq, hck_eq₀, hrk_eq₀, hpctr_eq, hloc_eq₀, hrem_ser₀⟩ :=
    stateRel_extract_rr_snd hrel_m hks_m ctx.hsc_eq ctx.hrem_eq
  let usedCoins := realSendCoins g_st.session.pqRatchetState c.coins
  have hused_len : usedCoins.length = realSendDrawSize g_st.session.pqRatchetState := by
    unfold usedCoins realSendCoins; rw [List.length_take]
    have := realSendDrawSize_le_64 ctx.hagree g_st.session.pqRatchetState
    have := ctx.hcoins_len; omega
  have hspqr_used : realSpqrModel.send g_st.session.pqRatchetState usedCoins =
      some (newPq, salt?, pqMsg) := by
    unfold usedCoins realSendCoins
    rw [realSpqr_send_take_of_ge_drawSize ctx.hagree _ c.coins (Nat.le_refl _)
      (by have := realSendDrawSize_le_64 ctx.hagree g_st.session.pqRatchetState; have := ctx.hcoins_len; omega)]
    exact ctx.hspqr_send
  let s_step : Step := .messageEncrypt c.party stateIdx usedCoins.length (tr₀.length + 2)
  have hga_of : ∀ addrBytes,
      GammaAgreeLt interp (realOpaqueSem interp) g₀
        (sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes) tr₀.length ∧
      GammaAgreeLt interp (realOpaqueSem interp)
        (sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes) g₀ tr₀.length := fun addrBytes =>
    let hσ : ∀ j n, j < tr₀.length →
        (sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes).σ j n = g₀.σ j n := fun j n hj => by
      simp [sendGhostCore, setSendAddr, updateFreshAt, show j ≠ tr₀.length by omega,
        show j ≠ tr₀.length + 1 by omega]
    let had : ∀ w, isFreshSendWire tr₀.length w = false →
        (sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes).addr w = g₀.addr w := fun w hw => by
      simp [sendGhostCore, setSendAddr, hw]
    ⟨gammaAgreeLt_of_agree_snd interp (realOpaqueSem interp) _ _ tr₀.length hσ had,
      gammaAgreeLt_of_agree_snd interp (realOpaqueSem interp) _ _ tr₀.length
        (fun j n hj => (hσ j n hj).symm) (fun w hw => (had w hw).symm)⟩
  have hfinish : ∀ (addrBytes : HwBytes) (sendTerms : List DY.Bytes)
      (sendLayout : DY.Libsignal.Composed.Refinement.VisByteLayout),
      let g' := sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes
      let sendEntry : VisEntry := ⟨.send, sendTerms, sendLayout, none⟩
      (addrBytes = [] ∨
        addrBytes = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr) →
      ((sendLayout = .preKeySend → ∀ ek ct msg, sendTerms = [ek, ct, msg] →
          msg = encMsg st_m usedCoins.length tr₀.length ∧
            addrBytes = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr) ∧
       (sendLayout = .whisper → ∀ msg, sendTerms = [msg] →
          msg = encMsg st_m usedCoins.length tr₀.length ∧ addrBytes = [])) →
      stepView s_step tr₀ (runWrappedKg ev) = ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ::
          ((if usedCoins.length = 0 then []
            else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]) ++ [sendEntry]) →
      BytesMatchEntryKeygen interp kyber1024KeyPair ks (realOpaqueSem interp)
        g' .send wire sendEntry (finalInitIdsKg evs) →
      ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
          (evs ++ [.run ev]) ∧
        ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
          (evs ++ [.run ev]) := by
    intro addrBytes sendTerms sendLayout g' sendEntry haddr_ok hsend_ok hview hout_m
    let v_new := ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ::
      ((if usedCoins.length = 0 then []
        else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]) ++ [sendEntry])
    obtain ⟨hga, hga_rev⟩ := hga_of addrBytes
    have hme_g' := matchesEventsAtKeygen_congr_of_stampsLt hga htr₀_lt hvis₀_lt hE₀.2.2.2.2
    have hrm_new : RunMatchesKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' tr₀
        s_step ev v_new (finalInitIdsKg evs) (activeBobBaseKeyKg ks evs) := by
      refine ⟨rfl, by simp [Step.party?, s_step, ev, runEventOfKg],
        by simp [DY.Libsignal.Composed.Refinement.Keygen.FitsCmdKg, s_step, ev, runEventOfKg, ctx.hcmd],
        trivial, step_messageEncrypt_ok hst_m hns_ne, ⟨wire, rfl⟩, hview.symm,
        ⟨.pt, [randTerm tr₀.length 32], .single, none⟩,
        (if usedCoins.length = 0 then []
          else [⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩]),
        [sendEntry], rfl,
        ⟨by simp [inputKindKg, ev, runEventOfKg, ctx.hcmd],
         by simp [hev_input]; exact gamma_sendGhostCore_pt interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins addrBytes⟩, ?_,
        by unfold OutputsMatchKeygen; simp only [ev, runEventOfKg, ctx.hcmd]; exact ⟨_, rfl, hout_m⟩,
        trivial, fun _ _ => trivial⟩
      by_cases hc : usedCoins.length = 0
      · simp only [hc, ↓reduceIte]; exact ⟨[], (fun _ hx => nomatch hx), List.nil_prefix, .nil⟩
      · simp only [hc, ↓reduceIte]
        exact ⟨[usedCoins], fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact fun h => hc (by simp [h]),
          by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.take_prefix _ c.coins,
          .cons ⟨rfl, by simp; exact gamma_sendGhostCore_coins_all interp (realOpaqueSem interp) g₀ tr₀.length c.stdin usedCoins addrBytes⟩ .nil⟩
    have hme_ext : MatchesEventsKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g'
        (setupTraceN ks) (ss₀ ++ [s_step]) (evs ++ [.run ev]) (vis₀ ++ v_new) := by
      simpa only [List.nil_append, s_step, v_new] using
        Symbolic.Proofs.Keygen.SlotEnv.matchesEventsAtKeygen_snoc_run1 (pre := [])
          (fun _ h => nomatch h) hme_g' hrm_new
    have hnrc_g' := readCollisionKeygen_congr_of_gammaAgree hga hga_rev hE₀.2.2.2.1 (Nat.le_refl _) htr₀_lt hnrc₀
    have hv_new_cases : ∀ v ∈ v_new, v = ⟨.pt, [randTerm tr₀.length 32], .single, none⟩ ∨
        (usedCoins.length ≠ 0 ∧ v = ⟨.rng, [randTerm (tr₀.length + 1) usedCoins.length], .single, none⟩) ∨
        v = sendEntry := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv_tail; · exact Or.inl rfl
      rcases List.mem_append.mp hv_tail with hv_rng | hv_snd
      · split_ifs at hv_rng with hc; · cases hv_rng
        exact Or.inr (Or.inl ⟨hc, List.mem_singleton.mp hv_rng⟩)
      · exact Or.inr (Or.inr (List.mem_singleton.mp hv_snd))
    have hgwf_new : GhostWFKeygen ks g' (vis₀ ++ v_new) := by
      refine ⟨?_, fun t => by dsimp only [g', sendGhostCore, setSendAddr]; split_ifs; exacts [haddr_ok, hE₀.2.2.1.2.1 t], ?_⟩
      · intro v hv hvk i n hn hmem
        rcases List.mem_append.mp hv with hv_old | hv_new
        · have hilt := lt_of_stampsLt_randTerm hn ((hvis₀_lt v hv_old).1 _ hmem)
          simpa [g', sendGhostCore, setSendAddr, updateFreshAt, show i ≠ tr₀.length by omega,
            show i ≠ tr₀.length + 1 by omega] using hE₀.2.2.1.1 v hv_old hvk i n hn hmem
        · rcases hv_new_cases v hv_new with rfl | ⟨_, rfl⟩ | rfl <;> try (cases hvk; done)
          have hv' := congrArg (fun b => b.view? DY.Random.Random) (List.mem_singleton.mp hmem)
          simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq, DY.Random.Random.mk.injEq] at hv'
          rcases hv' with ⟨rfl, rfl⟩; simp [g', sendGhostCore, setSendAddr, updateFreshAt]
      · intro v hv hvk
        rcases List.mem_append.mp hv with hv_old | hv_new
        · have hnf : ∀ msg pm, msg ∈ v.terms → parseTrSignalMsg msg = some pm →
              g'.addr pm.wire = g₀.addr pm.wire := fun msg pm hm hpm => by
            dsimp only [g', sendGhostCore, setSendAddr]
            rw [isFreshSendWire_false_of_stampsLt_kg
              (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ((hvis₀_lt v hv_old).1 msg hm) hpm).1]; rfl
          exact ⟨fun hlay ek ct msg pm ht hpm =>
              (hnf msg pm (by rw [ht]; simp) hpm).trans ((hE₀.2.2.1.2.2 v hv_old hvk).1 hlay ek ct msg pm ht hpm),
            fun hlay msg pm ht hpm =>
              (hnf msg pm (by rw [ht]; simp) hpm).trans ((hE₀.2.2.1.2.2 v hv_old hvk).2 hlay msg pm ht hpm)⟩
        · rcases hv_new_cases v hv_new with rfl | ⟨_, rfl⟩ | rfl <;> try (cases hvk; done)
          have hwr : ∀ msg pm, msg = encMsg st_m usedCoins.length tr₀.length →
              parseTrSignalMsg msg = some pm → g'.addr pm.wire = addrBytes := by
            rintro _ pm rfl hpm
            rw [parseTrSignalMsg_encMsg_wire st_m usedCoins.length tr₀.length hpm, sendGhostCore_addr_encWire]
          exact ⟨fun hlay ek ct msg pm ht hpm =>
              let ⟨hm, had⟩ := hsend_ok.1 hlay ek ct msg ht; (hwr msg pm hm hpm).trans had,
            fun hlay msg pm ht hpm =>
              let ⟨hm, had⟩ := hsend_ok.2 hlay msg ht; (hwr msg pm hm hpm).trans had⟩
    refine ⟨g', ss₀ ++ [s_step], vis₀ ++ v_new, ⟨hE₀.1,
        ⟨fun p hp => by
          have hlt := hsetup_lt p hp
          simpa [g', sendGhostCore, setSendAddr, updateFreshAt, show p.1 ≠ tr₀.length by omega,
            show p.1 ≠ tr₀.length + 1 by omega] using hE₀.2.1.1 p hp, hE₀.2.1.2⟩,
        hgwf_new,
        modelRunWFN_snoc_stateLoad_of_current_kg (s := s_step) hE₀.2.2.2.1
          (stepIn_preCond_of DY.Libsignal.TripleRatchet.messageEncrypt.reachability
            (c.party, stateIdx, usedCoins.length, tr₀.length + 2) _ hcur_m)
          ⟨hused_len ▸ realSendDrawSize_cases ctx.hagree g_st.session.pqRatchetState, Or.inl rfl⟩
          rfl hcur_m,
        hme_ext⟩, ?_⟩
    simpa using Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1
      (pre := []) (m := s_step) hme_g' hnrc_g' (fun _ h => nomatch h) (by intro h; cases h) (fun h => h)
  have hinner_gam_of : ∀ (addrBytes : HwBytes) (addrs : Option HwBytes),
      let g' := sendGhostCore g₀ tr₀.length c.stdin usedCoins addrBytes
      addrBytes = addrs.getD [] → (∀ a, addrs = some a → a.length = 36) →
      innerMsg = sendSigMsg 4#8 sc salt? addrs g_st.session.previousCounter c.stdin
        g_st.session.localIdentity remote pqMsg →
      innerMsg.serialized =
        gamma interp (realOpaqueSem interp) g' (encMsg st_m usedCoins.length tr₀.length) := by
    intro addrBytes addrs g' hab hlen hin'
    have hrew : ∀ {b}, StampsLt interp (realOpaqueSem interp) g₀ tr₀.length b →
        gamma interp (realOpaqueSem interp) g' b = gamma interp (realOpaqueSem interp) g₀ b :=
      fun hb => congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes ((hga_of addrBytes).1 _ hb)
    dsimp only at hst_m_lt
    set S := realOpaqueSem interp; set F := realCrypto.F; have hF : F = sha256CompressFunction interp := ctx.hagree.1
    set coinsTerm := randTerm (tr₀.length + 1) usedCoins.length
    have hpt_gam := gamma_sendGhostCore_pt interp S g₀ tr₀.length c.stdin usedCoins addrBytes
    have hcoins_gam := gamma_sendGhostCore_coins_all interp S g₀ tr₀.length c.stdin usedCoins addrBytes
    have haddr_gam : g'.addr (encWire st_m usedCoins.length tr₀.length) = addrs.getD [] := by
      rw [sendGhostCore_addr_encWire, hab]
    have hck : keyToBytes32 sc.chainKey.key = gamma interp S g' st_m.cks := by
      rw [hrew hst_m_lt.2.2.2.2.1, hck_eq₀]
    have hrk : sc.ratchetKey.publicKey.bytes.toList = gamma interp S g' (DY.DiffieHellman.dhPk st_m.dhs) := by
      rw [hrew (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_dhPk hst_m_lt.2.2.2.1), hrk_eq₀]
    have hloc : g_st.session.localIdentity.serialize = gamma interp S g' st_m.myIk := by
      rw [hrew hst_m_lt.1, hloc_eq₀]
    have hrem : remote.serialize = gamma interp S g' st_m.peerIk := by
      rw [hrew hst_m_lt.2.1, hrem_ser₀]
    obtain ⟨_, hspqr2, hspqr3⟩ := gamma_spqrSend_realOpaqueSem interp g' st_m.spqr coinsTerm
      hinit_kdf (by rw [hcoins_gam, hrew hst_m_lt.2.2.2.2.2.1, hspqr_gam₀]; exact hspqr_used)
    set seed := (kdfCk st_m.cks).2
    set pqSalt := (DY.Spqr.spqrSend st_m.spqr coinsTerm).2.1
    set pqTerm := (DY.Spqr.spqrSend st_m.spqr coinsTerm).2.2
    set keys := trMsgKeys pqSalt seed
    set mk := (sc.chainKey.messageKeys F).generateKeys F salt?
    set ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv c.stdin
    obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt_for F mk.macKey
      sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter ctext pqMsg
      g_st.session.localIdentity remote addrs (by dsimp only [sendSigMsg] at hin'; rw [← hin']; exact ctx.hinner_lt)
    have hmkg : sc.chainKey.messageKeys F = ⟨gamma interp S g' seed, sc.chainKey.index⟩ := by
      unfold CryptoGames.LibsignalSession.ChainKey.messageKeys
      rw [gamma_kdfCk_snd_tr, ← hck, hF]; rfl
    have hgen := gamma_trMsgKeys_eq_generateKeys interp S g' pqSalt seed sc.chainKey.index salt? hspqr2
    dsimp only at hgen
    have hct_gam : ctext = gamma interp S g' (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₀.length 32)) := by
      dsimp only [ctext, mk]
      rw [realCrypto_aesCbcEncrypt_eq interp ctx.hagree, ← hpt_gam, hmkg, hF, hgen.1, hgen.2.2.1, gamma_symEnc_tr]
    have htrw : gamma interp S g' (encWire st_m usedCoins.length tr₀.length) =
        trWireBytes (g'.addr (encWire st_m usedCoins.length tr₀.length)) canonicalVariation
          ⟨4, gamma interp S g' (DY.DiffieHellman.dhPk st_m.dhs), st_m.ns.toNat, st_m.pn.toNat,
            gamma interp S g' (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₀.length 32))⟩
          (gamma interp S g' pqTerm) := by
      change (((⟨4, DY.DiffieHellman.dhPk st_m.dhs, st_m.ns, st_m.pn,
        DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₀.length 32), pqTerm,
        DY.TrWire.canonicalVariation⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack).rec
        (concretizeAll interp S g')).bytes = _
      rw [DY.Bytes.rec_eq (concretizeTrWire g') (concretizeAll interp S g')]; rfl
    have hwire_gam : serializeContent protoSignalCodec 4#8
        sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter ctext pqMsg addrs =
        gamma interp S g' (encWire st_m usedCoins.length tr₀.length) := by
      cases addrs with
      | none =>
        rw [serializeContent_tr_eq_encodeWith _ _ _ _ _ hct_lt hpq_lt, htrw, haddr_gam,
          Option.getD_none, trWireBytes_canonical, hrk, hidx_eq, hpctr_eq, hct_gam, hspqr3]; simp
      | some a =>
        rw [serializeContent_pendingFor_eq_trWireBytes _ _ _ _ _ a (hlen a rfl) hct_lt hpq_lt,
          htrw, haddr_gam, Option.getD_some, hrk, hidx_eq, hpctr_eq, hct_gam, hspqr3]; rfl
    have hmac_gam := gamma_computeMac_tr interp S g' keys.macKey st_m.myIk st_m.peerIk
      (encWire st_m usedCoins.length tr₀.length) g_st.session.localIdentity remote mk.macKey
      (by dsimp only [mk]; rw [hmkg, hF]; exact hgen.2.1) hloc hrem _ hwire_gam
    rw [hin']; dsimp only [sendSigMsg, SignalMessage.new, encMsg, encMac]
    rw [gamma_concat, ← hwire_gam, ← hmac_gam, ← hF]
  have hrc₀ := hi₀.recCanon c.party rec₀ ctx.hrec₀
  cases hpp : g_st.session.pendingPreKey with
  | false =>
    have hpend_none := pendingPreKey_none_of_recCanon_false_snd hrc₀ ctx.hrec₀_rb hrec₀_lt63
      ctx.hcanon₀ hst_m hcur_m hpp
    have hw_eq : wire = wireWhisperTag :: innerMsg.serialized := by rw [ctx.hwire_eq]; simp [hpp]; rfl
    have hmsg_eq := hinner_gam_of [] none rfl (fun _ h => nomatch h) (by simpa [hpp] using ctx.hinner_std)
    exact hfinish [] [encMsg st_m usedCoins.length tr₀.length] .whisper (.inl rfl)
      ⟨(fun h => nomatch h), (fun _ msg hm => ⟨(List.cons.inj hm).1.symm, rfl⟩)⟩
      (send_view_of_pending_snd ctx hpp hst_m hns_ne (by unfold encSendEntry; rw [lastSent_encTr, hpend_none]))
      ⟨rfl, _, rfl, by rw [hw_eq, hmsg_eq]⟩
  | true =>
    obtain ⟨hca, items₀, kpk₀, st_a, _, _, _, ek, ct, _, hst_a, hcur_a, _, _, hek_sent, hct_sent,
      hppk_a, hids_eq, hpp_eq, hxk_eq, hreg_eq, _, hbk_s, hct_s, _, _, _⟩ :=
      aliceInitPending_match_snd hrc₀ ctx.hrec₀_rb ctx.hrec₀_lt32 ctx.hcanon₀ hpp
    obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₀.roles (hca ▸ hst_m) hst_a hcur_m hcur_a
    let ab := DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr
    have hmsg_eq := hinner_gam_of ab (some (serializeAddresses ks.aliceAddr ks.bobAddr))
      (serializeAddresses_eq_cli ks.aliceAddr ks.bobAddr).symm
      (by simpa [hpp] using ctx.haddrs_36) (by simpa [hpp] using ctx.hinner_std)
    have hgam_sent : ∀ {idx b}, tr₀.getMessageSentAt idx = some b →
        gamma interp (realOpaqueSem interp) (sendGhostCore g₀ tr₀.length c.stdin usedCoins ab) b =
        gamma interp (realOpaqueSem interp) g₀ b := fun hb =>
      congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
        ((hga_of ab).1 _ (Symbolic.Swarm.CREF.CliPure.SndPure.stampsLt_of_getMessageSentAt htr₀_lt hb))
    have hout_p := pending_wire_eq_preKeyWire_snd (g := sendGhostCore g₀ tr₀.length c.stdin usedCoins ab)
      ctx hpp hca hpp_eq hxk_eq hreg_eq (by rw [hgam_sent hek_sent]; exact hbk_s)
      (by rw [hgam_sent hct_sent]; exact hct_s)
    rw [hmsg_eq] at hout_p
    exact hfinish ab [ek, ct, encMsg st_m usedCoins.length tr₀.length] .preKeySend (.inr rfl)
      ⟨(fun _ _ _ _ hm => by rcases List.cons.inj hm with ⟨_, h1⟩; rcases List.cons.inj h1 with ⟨_, h2⟩; exact ⟨(List.cons.inj h2).1.symm, rfl⟩),
       (fun h => nomatch h)⟩
      (send_view_of_pending_snd ctx hpp hst_m hns_ne (by unfold encSendEntry; rw [lastSent_encTr, hppk_a]))
      (by rw [hids_eq]; exact ⟨rfl, items₀.preKeyId, items₀.signedPreKeyId, kpk₀.preKeyId, rfl, hout_p⟩)

private theorem send_step_clean {Rel : Inputs → Option Outcome → Prop} {kb : KeygenBoot Rel ks}
    (hInv : StepInvKg interp ks kb t evs accepted)
    (ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg
      salt? nextCk innerMsg s') :
    let ev := runEventOfKg c (some (0, wire))
    ∀ g' ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss vis
        (evs ++ [.run ev]) →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss
        (evs ++ [.run ev]) →
      StepInvAtKg interp ks (realOpaqueSem interp) g' ss (t.after ks c 0 wire files)
        (evs ++ [.run ev]) accepted := by
  dsimp only; set ev : RunEvent := runEventOfKg c (some (0, wire))
  have hev_input : ev.input = c.stdin := by
    unfold ev runEventOfKg DY.Libsignal.Composed.Refinement.Keygen.runInputKg; rw [ctx.hcmd]
  let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
  have hrec₀_lt63 : rec₀.length < 2 ^ 63 := by dsimp only [rec₀]; have := ctx.hrec₀_lt32; omega
  intro g' ss vis hE hnrc
  obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, hss_eq, hvis_eq, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.matchesEventsKeygen_snoc_run1_split rfl hE hnrc
  have hi₁ := Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
    (by unfold runTraceN; rw [runSteps_append]
        exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible pre _ hpre)
    rfl (hInv.clean g' ss₁ vis₁ hE₁ hnrc₁)
  set tr₁ := runTraceN ks (ss₁ ++ pre)
  obtain ⟨hwf_pre, hwf_stail⟩ := (stepsWF_append_iff (ss₁ ++ pre) (s :: tail) (setupTraceN ks)).mp
    ((by simpa [List.append_assoc] using hss_eq : ss = (ss₁ ++ pre) ++ s :: tail) ▸ hE.2.2.2.1.2.2.1)
  have hReach₁ : tr₁.Reachable reachability :=
    Symbolic.Proofs.DyWP.TraceWP.runSteps_reachable (ss₁ ++ pre) hE.2.2.2.1.2.1 hwf_pre
  have hs_ok : s.ok tr₁ = true := hrm.2.2.2.2.1
  have hs_enc_ex : ∃ stateIdx cLen pqIdx, s = .messageEncrypt c.party stateIdx cLen pqIdx := by
    have hfits := hrm.2.2.1; rw [show ev.cmd = .send peer from ctx.hcmd] at hfits
    cases s with
    | messageEncrypt me stateIdx cLen pqIdx =>
      have hp := hrm.2.1; simp only [Step.party?, Option.some.injEq] at hp
      exact ⟨stateIdx, cLen, pqIdx, by rw [hp]; rfl⟩
    | messageEncryptAbort _ _ => rw [step_messageEncryptAbort_ok_false] at hs_ok; cases hs_ok
    | _ => cases hfits
  obtain ⟨stateIdx, cLen, pqIdx, rfl⟩ := hs_enc_ex
  have hcur_m : isCurrentSnapshot tr₁ stateIdx = true :=
    preCond_of_stepIn_kg DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ tr₁ hwf_stail.1
  obtain ⟨rfl, st_m, hst_m, hns_m, hnext_eq⟩ := step_messageEncrypt_ok_inv hwf_stail.2.1 hs_ok
  have hcLen_le_64 : cLen ≤ 64 := by rcases hwf_stail.2.1.1 with rfl | rfl | rfl <;> omega
  have htr₁_eq : runSteps (ss₁ ++ pre) (setupTraceN ks) = tr₁ := rfl
  rw [htr₁_eq] at hss_eq hrm hwf_stail hst_m hnext_eq
  have hs_tr_eq : runTraceN ks ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) =
      encTr tr₁ c.party stateIdx cLen st_m := by
    unfold runTraceN; rw [runSteps_append]; exact hnext_eq
  obtain ⟨hparty_ab, rec_w, st_w, stateIdx_w, hdisj_w, hst_w, hcur_w, hrel_w, hsk_m, hks_w, hrc_w⟩ :=
    hi₁.recInv c.party rec₀ ctx.hrec₀
  obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles hst_m hst_w hcur_m hcur_w
  obtain ⟨hrel_rr₀, hrc_w_eq⟩ := normPending_and_stateRel_of_recInv_snd ctx.hrec₀_rb hdisj_w hrel_w
  obtain ⟨hspqr_gam, hidx_eq, _, hrk_eq, hpctr_eq, _, _⟩ :=
    stateRel_extract_rr_snd hrel_rr₀ hks_w ctx.hsc_eq ctx.hrem_eq
  have hvis₂_sv := hrm.2.2.2.2.2.2.1
  obtain ⟨inp, drs, outs, hvis₂_split, hinp_m, hdrs_m, houts_m, _, _⟩ := hrm.2.2.2.2.2.2.2
  obtain ⟨v_out, rfl, hout_m⟩ : ∃ v_out, outs = [v_out] ∧
      BytesMatchEntryKeygen interp kyber1024KeyPair ks (realOpaqueSem interp)
        g' .send wire v_out (finalInitIdsKg evs) := by
    unfold OutputsMatchKeygen at houts_m; rw [show ev.cmd = .send peer from ctx.hcmd] at houts_m; exact houts_m
  have hspqr_of_encMsg : ∀ (sendEntry : VisEntry),
      stepView (.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)) tr₁ (runWrappedKg ev) =
        ⟨.pt, [randTerm tr₁.length 32], .single, none⟩ ::
          ((if cLen = 0 then [] else [⟨.rng, [randTerm (tr₁.length + 1) cLen], .single, none⟩]) ++ [sendEntry]) →
      (v_out = sendEntry → gamma interp (realOpaqueSem interp) g' (encMsg st_m cLen tr₁.length) = innerMsg.serialized) →
      realSpqrModel.send (gamma interp (realOpaqueSem interp) g' st_m.spqr)
        (gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen)) =
        some (newPq, salt?, pqMsg) := by
    intro sendEntry hsv hgam_fn
    rw [hsv] at hvis₂_sv; rw [hvis₂_sv] at hvis₂_split
    injection hvis₂_split with hinp_eq htail_eq
    have hrev := congrArg List.reverse htail_eq
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons.injEq] at hrev
    have hdrs_eq := List.reverse_injective hrev.2
    have hgam_enc := hgam_fn hrev.1.symm
    have hpt_g : gamma interp (realOpaqueSem interp) g' (randTerm tr₁.length 32) = c.stdin := by
      rw [← hinp_eq] at hinp_m
      have hik : inputKindKg ev = .pt := by unfold inputKindKg; rw [show ev.cmd = .send peer from ctx.hcmd]
      rw [hik, hev_input] at hinp_m; exact (List.cons.inj hinp_m.2).1
    have hcoins_g : gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen) =
        c.coins.take cLen := by
      by_cases hc0 : cLen = 0
      · subst hc0; exact gamma_randTerm_zero interp (realOpaqueSem interp) g' (tr₁.length + 1)
      · exact (drawsMatch_singleton_randTerm_eq_kg hc0 hE.2.2.1
          (by rw [hvis_eq, hvis₂_sv]; simp [hc0, DY.Libsignal.Composed.Refinement.rngEntry])
          (by rw [← hdrs_eq] at hdrs_m; simpa [ev, runEventOfKg, hc0, DY.Libsignal.Composed.Refinement.rngEntry] using hdrs_m)).2
    have hdraw_le := realSendDrawSize_le_of_encMsg_eq (fullCoins := c.coins) ctx.hagree hrk_eq hidx_eq hpctr_eq
      hpt_g hcoins_g (by rw [List.length_take]; have := ctx.hcoins_len; omega)
      (by rw [hspqr_gam]; exact ctx.hspqr_send) ctx.haddrs_36
      ⟨by have h := ctx.hinner_std; dsimp only [sendSigMsg] at h; rw [← h]; exact ctx.hinner_lt,
       by have h := ctx.hinner_std; dsimp only [sendSigMsg] at h; rwa [← h]⟩
    rw [hspqr_gam] at hdraw_le ⊢
    rw [hcoins_g, realSpqr_send_take_of_ge_drawSize ctx.hagree g_st.session.pqRatchetState c.coins
      hdraw_le (by have := ctx.hcoins_len; omega)]
    exact ctx.hspqr_send
  have hspqr_send_cLen : realSpqrModel.send (gamma interp (realOpaqueSem interp) g' st_m.spqr)
      (gamma interp (realOpaqueSem interp) g' (randTerm (tr₁.length + 1) cLen)) =
      some (newPq, salt?, pqMsg) := by
    have hrc₁ := hi₁.recCanon c.party rec₀ ctx.hrec₀
    cases hpp : g_st.session.pendingPreKey with
    | false =>
      have hpend_none := pendingPreKey_none_of_recCanon_false_snd hrc₁ ctx.hrec₀_rb hrec₀_lt63
        ctx.hcanon₀ hst_m hcur_m hpp
      have hw_eq : wire = wireWhisperTag :: innerMsg.serialized := by rw [ctx.hwire_eq]; simp [hpp]; rfl
      refine hspqr_of_encMsg _ (send_view_of_pending_snd ctx hpp hst_m hns_m
        (by unfold encSendEntry; rw [lastSent_encTr, hpend_none])) fun hvout => ?_
      rw [hvout] at hout_m; obtain ⟨_, ht_w, hwire_gam⟩ := hout_m.2; injection ht_w with ht_w; subst ht_w
      exact (List.cons.inj (hwire_gam.symm.trans hw_eq)).2
    | true =>
      obtain ⟨hca, items₀, kpk₀, st_a, _, _, _, ek, ct, _, hst_a, hcur_a, _, _, _, _,
        hppk_a, hids_eq, hpp_eq, hxk_eq, hreg_eq, _, hbk_s, hct_s, _, _, _⟩ :=
        aliceInitPending_match_snd hrc₁ ctx.hrec₀_rb ctx.hrec₀_lt32 ctx.hcanon₀ hpp
      obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles (hca ▸ hst_m) hst_a hcur_m hcur_a
      have hwire_pw := pending_wire_eq_preKeyWire_snd ctx hpp hca hpp_eq hxk_eq hreg_eq hbk_s hct_s
      refine hspqr_of_encMsg _ (send_view_of_pending_snd ctx hpp hst_m hns_m
        (by unfold encSendEntry; rw [lastSent_encTr, hppk_a])) fun hvout => ?_
      rw [hvout, hids_eq] at hout_m; obtain ⟨_, _, _, hids_inj, hwire_gam⟩ := hout_m.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hids_inj; obtain ⟨rfl, rfl, rfl⟩ := hids_inj
      exact preKeyWire_msg_inj_snd (hwire_gam.symm.trans hwire_pw)
  have hnc_pre : ∀ s ∈ ss₁ ++ pre, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx := fun x hx =>
    Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen hE.2.2.2.2 x
      (by rw [hss_eq]; exact List.mem_append_left _ hx)
  have hi_step : StepInvAtKg interp ks (realOpaqueSem interp) g'
      ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)])
      (t.after ks c 0 wire files) (evs ++ [.run ev]) accepted := by
    let g_st' : GhostState HwBytes := { g_st with session := s' }
    let rr₀ := sessionToRecordRecPending (pqSession x g_st)
    let rr₁ := sessionToRecordRecPending (pqSession x g_st')
    have hinit_kdf := Symbolic.Proofs.DyWP.TraceWP.spqrInitA2BKdf_of_getLocalState_runTraceN hnc_pre hst_m
    have hrc_eq_rr : rr₁.current.receiverChains = rr₀.current.receiverChains := by
      simp only [rr₁, rr₀, sessionToRecordRecPending, sessionToSessionRec, pqSession, g_st', ctx.hs'_eq]
    have hrel₁ : StateRel interp (realOpaqueSem interp) g' (encSt st_m cLen tr₁.length) rr₁ := by
      let S := realOpaqueSem interp
      have hrel0 := (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff
        interp S g' st_m (pqSession x g_st)).mp hrel_rr₀
      obtain ⟨sc', hsc', _, _, hidx_sc, hck_sc⟩ :=
        (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRec_extract_TR
          interp S g' st_m (pqSession x g_st) hrel0).2.2.2.2.2
      rw [show (pqSession x g_st).state.senderChain = some sc from ctx.hsc_eq, Option.some.injEq] at hsc'
      subst hsc'
      have hnext_eq : nextCk = ⟨bytesToKey32 (chainHmac realCrypto.F sc.chainKey.key chainKeySeed),
          sc.chainKey.index + 1#32⟩ := by
        have hnck := ctx.hnextCk; unfold CryptoGames.LibsignalSession.ChainKey.nextChainKey at hnck
        split_ifs at hnck; injection hnck with hnck; exact hnck.symm
      have hkey_eq : keyToBytes32 nextCk.key = gamma interp S g' (kdfCk st_m.cks).1 := by
        rw [hnext_eq, gamma_kdfCk_fst_tr, ← hck_sc, ← ctx.hagree.1]
        exact LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet.keyToBytes32_bytesToKey32 (length_hmacWith _ _ _)
      have h := (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRecPending_iff
        interp S g' _ _).mpr
        (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.stateRel_sessionToRecordRec_advance_TR
          interp S g' st_m (pqSession x g_st) sc nextCk (kdfCk st_m.cks).1
          (DY.Spqr.spqrSend st_m.spqr (randTerm (tr₁.length + 1) cLen)).1 newPq
          hrel0 ctx.hsc_eq (by rw [hnext_eq, hidx_sc]; exact UInt32.toBitVec_add.symm) hkey_eq
          (gamma_spqrSend_realOpaqueSem interp g' st_m.spqr (randTerm (tr₁.length + 1) cLen)
            hinit_kdf hspqr_send_cLen).1.symm)
      have hsess_eq : pqSession x g_st' = { pqSession x g_st with
          state := { (pqSession x g_st).state with
            senderChain := some ({ sc with chainKey := nextCk }), pqRatchetState := newPq } } := by
        unfold pqSession; simp only [g_st', ctx.hs'_eq]
      change StateRel interp S g' (encSt st_m cLen tr₁.length) (sessionToRecordRecPending (pqSession x g_st'))
      rw [hsess_eq]; exact h
    have hks₁ := Symbolic.Swarm.CREF.SendWire.trKeyShape_encSt hks_w cLen tr₁.length
    have hmem_stm := Symbolic.Proofs.DyWP.TraceWP.mem_availableStatesKeygen_of_getLocalState hst_m
    refine stepInvAtKg_of_single_snapshot_step (stB_pre := st) (peerId' := st.peerId)
      (x := x) (g' := g_st') (rr_old := rr₀) (rr_new := rr₁) (st₀ := st_m)
      (st' := encSt st_m cLen tr₁.length) (stateIdx := stateIdx) (k := tr₁.length + 5)
      ctx.hwf ctx.hbo (fun ⟨_, ⟨_, hcr⟩, _⟩ => by rw [ctx.hcmd] at hcr; cases hcr)
      (fun hcb => hcb ▸ ctx.hP) (fun hcb => by simpa [g_st'] using hcb ▸ ctx.hdeq'_pair)
      hi₁ hparty_ab (ctx.hrec₀_rb ▸ ctx.hrec₀) (ctx.hrec₁_rb ▸ ctx.hrec₁) ctx.hrec_ne ctx.hids_snoc
      (by simp only [rr₁, rr₀, sessionToRecordRecPending, sessionToSessionRec, pqSession, g_st', ctx.hs'_eq])
      (hs_tr_eq.symm ▸ encTr_le_self tr₁ c.party stateIdx cLen st_m) (Nat.le_add_right _ 5)
      (fun i => by rw [hs_tr_eq]; unfold encTr; iterate 7 rw [at?_append_non_entry _ _ rfl])
      (fun i => by rw [hs_tr_eq]; unfold encTr; iterate 7 rw [at?_append_non_entry _ _ rfl])
      (fun i hi => by
        rw [hs_tr_eq]; unfold encTr; dsimp only; rw [at?_append_non_entry _ _ rfl]
        by_cases hlt : i < tr₁.length + 5
        · rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
          iterate 5 rw [at?_append_non_entry _ _ rfl]
        · rw [at?_eq_none_of_not_lt _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_eq_none_of_not_lt tr₁ (by omega)])
      (by rw [hs_tr_eq]; exact at?_eq_some_of_getLocalState_some (getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m))
      hst_m hcur_m rfl rfl hrel₁
      (fun ch hch k hk => by
        obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hnsu, hnru, hgam, hrk, hfind⟩ :=
          hsk_m ch (hrc_w_eq.symm ▸ hrc_eq_rr ▸ hch) k hk
        rw [hs_tr_eq]
        exact ⟨pk, rIdx, srcIdx, skIdx, seed,
          (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mpr hlog,
          by rw [Symbolic.Swarm.CREF.SendWire.skippedKeyUsedB_encTr]; exact hnsu,
          by rw [Symbolic.Swarm.CREF.SendWire.receiverKeyUsedB_encTr]; exact hnru, hgam, hrk, hfind⟩)
      hks₁ (by unfold RcNodupLtKg; rwa [hrc_eq_rr, ← hrc_w_eq])
      (fun _ _ hsu hru => by
        rw [hs_tr_eq, Symbolic.Swarm.CREF.SendWire.skippedKeyUsedB_encTr,
          Symbolic.Swarm.CREF.SendWire.receiverKeyUsedB_encTr]
        exact ⟨hsu, hru⟩)
      (fun hroles' hget_k hcurr_k => by
        rw [← ctx.hrec₁_rb]; rw [hs_tr_eq] at hroles' hget_k hcurr_k ⊢
        have hrc₀ := hi₁.recCanon c.party rec₀ ctx.hrec₀
        cases hpp : g_st.session.pendingPreKey with
        | false =>
          have hpend_none := pendingPreKey_none_of_recCanon_false_snd hrc₀ ctx.hrec₀_rb hrec₀_lt63
            ctx.hcanon₀ hst_m hcur_m hpp
          refine Or.inl ⟨fun _ => ⟨pqSession x g_st', ctx.hcanon₁, ctx.hinScope₁, ctx.hscope₁,
              by simp only [pqSession, g_st', ctx.hs'_eq, ctx.hrem_eq, Option.isSome_some],
              by have := ctx.hrec₁_lt32; omega,
              by simp only [pqSession, g_st', ctx.hs'_eq, hpp, Bool.false_eq_true, ↓reduceIte],
              ctx.hrec₁_lt32, by simpa only [pqSession, g_st', ctx.hs'_eq] using ctx.hooo₁_pq⟩,
            fun st_q idx_q hst_q hcur_q => by
              obtain ⟨rfl, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles' hst_q hget_k hcur_q hcurr_k
              have hat := at?_eq_some_of_getLocalState_some hst_m
              have hi_lt := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat
              have hle := encTr_le_self tr₁ c.party stateIdx cLen st_m
              rw [pendingPreKey_eq_ppkOf hat] at hpend_none
              rw [pendingPreKey_eq_ppkOf (at?_eq_some_of_getLocalState_some (getLocalState_fst_encTr_new tr₁ c.party stateIdx cLen st_m))]
              change (if sessionHasDecrypted (encTr tr₁ c.party stateIdx cLen st_m) (st_m.sessionInfo c.party) (tr₁.length + 5) then none
                else Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf (encTr tr₁ c.party stateIdx cLen st_m) (st_m.sessionInfo c.party)) = none
              cases hdec : sessionHasDecrypted tr₁ (st_m.sessionInfo c.party) stateIdx
              · rw [hdec] at hpend_none; simp only [Bool.false_eq_true, ↓reduceIte] at hpend_none
                rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs (handshakeSessionValid_reachable hReach₁)
                  hle ⟨by rw [encTr_length]; omega, fun _ hm _ _ _ hev => by
                    simp only [DY.Trace.getEventAt_eq_1] at hev; unfold encTr at hev
                    iterate 7 rw [at?_append_non_entry _ _ rfl] at hev
                    rw [at?_eq_none_of_not_lt tr₁ (by omega)] at hev; cases hev⟩ rfl, hpend_none]; simp
              · rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_mono_true hle (Nat.le_of_lt hi_lt)
                  (by omega) hdec]; rfl⟩
        | true =>
          obtain ⟨hca, items₀, kpk₀, st_a, stateIdx_a, ekIdx, ctIdx, ek, ct, recR₀, hst_a, hcur_a,
            hinit_a, hpeer_a, hek_sent, hct_sent, hppk_a, hids_eq, hpp_eq, hxk_eq, hreg_eq, hts0_s,
            hbk_s, hct_s, hrecR₀_rb, hmk_nil₀, hnd_rc₀⟩ :=
            aliceInitPending_match_snd hrc₀ ctx.hrec₀_rb ctx.hrec₀_lt32 ctx.hcanon₀ hpp
          obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi₁.roles (hca ▸ hst_m) hst_a hcur_m hcur_a
          have hrc_recR₀ : rr₁.current.receiverChains = recR₀.current.receiverChains := by
            rw [hrc_eq_rr]
            have hnp := recordBytes_injective (ctx.hrec₀_rb.symm.trans hrecR₀_rb)
            rw [normPending_sessionToRecordRecPending] at hnp
            exact congrArg (fun r => r.current.receiverChains) hnp
          obtain ⟨hpq_1, hidx_1, hck_1, hrk_1, hpctr_1, hloc_1, hrem_1⟩ :=
            stateRel_extract_rr_snd (sc := { sc with chainKey := nextCk }) hrel₁ hks₁
              (by simp only [g_st', ctx.hs'_eq]) (by simp only [g_st', ctx.hs'_eq]; exact ctx.hrem_eq)
          have hsent_le : ∀ {idx m}, tr₁.getMessageSentAt idx = some m →
              (encTr tr₁ c.party stateIdx cLen st_m).getMessageSentAt idx = some m := fun {idx m} hm => by
            rw [DY.Trace.getMessageSentAt_eq_1] at hm ⊢
            rcases hat : (tr₁.at? idx : Option DY.Network.ExecEntryT) with _ | e <;> rw [hat] at hm
            · cases hm
            · rwa [Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le (encTr_le_self ..) hat]
          have hppk_new : pendingPreKey (encTr tr₁ c.party stateIdx cLen st_m) (tr₁.length + 5) =
              some (ek, ct) :=
            Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_of_sinfo
              (handshakeSessionValid_reachable hReach₁) (encTr_le_self tr₁ c.party stateIdx cLen st_m)
              (at?_eq_some_of_getLocalState_some hst_m) hcur_m
              (at?_eq_some_of_getLocalState_some hget_k)
              rfl ⟨by rw [encTr_length]; omega, fun _ hm _ _ _ _ _ _ _ hev => by
                rcases getEventAt_encTr_tr_ge_cases tr₁ c.party stateIdx cLen st_m hm hev with h | h <;> cases h⟩
              hppk_a
          exact Or.inr (Or.inl ⟨hca, pqSession x g_st', { sc with chainKey := nextCk }, remote,
            items₀, kpk₀, encSt st_m cLen tr₁.length, tr₁.length + 5, ekIdx, ctIdx, ek, ct,
            ctx.hcanon₁, ctx.hinScope₁, ctx.hscope₁, hca ▸ hget_k, hcurr_k,
            hinit_a, hpeer_a, hsent_le hek_sent, hsent_le hct_sent,
            hppk_new, hids_eq, hreg_eq, by simpa only [pqSession, g_st', ctx.hs'_eq] using ctx.h_ver4,
            hpctr_1, hloc_1, by simpa only [pqSession, g_st', ctx.hs'_eq] using ctx.hrem_eq,
            hrem_1, by simp only [pqSession, g_st', ctx.hs'_eq], hrk_1, hck_1, hidx_1,
            by simp only [pqSession, g_st', ctx.hs'_eq, hpp, ↓reduceIte, hpp_eq],
            hts0_s, hbk_s, by simp only [pqSession, g_st', ctx.hs'_eq, hpp, ↓reduceIte, hxk_eq],
            hct_s, hpq_1.symm, rr₁, ctx.hrec₁_rb, hrel₁, hks₁, hrc_recR₀ ▸ hmk_nil₀, hrc_recR₀ ▸ hnd_rc₀⟩))
        (by rw [ctx.hsent_after, List.length_append, List.length_singleton]
            have := hi₁.nsBound c.party stateIdx st_m hst_m
            have hbd : st_m.ns.toNat < 2 ^ 32 := st_m.ns.toBitVec.isLt
            have hne : st_m.ns.toNat ≠ 4294967295 := fun heq => hns_m (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
            dsimp only [encSt]; simp only [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega : st_m.ns.toNat + 1 < 2 ^ 32)]; omega)
      (by rw [ctx.hsent_after, List.length_append]; omega)
      (fun c_r hc_r => ⟨hi₁.chist.1 st_m hmem_stm c_r hc_r, hi₁.chist.2.1 st_m hmem_stm c_r hc_r⟩)
      (hi₁.chist.2.2.2 st_m hmem_stm)
      (fun s0 pk n seed rIdx src i p₀ st₀ c₀ hlog hat hrc ch hch => by
        rw [hs_tr_eq] at hlog hat
        have hlog0 := (eventLoggedAt_encTr_skipped_iff tr₁ c.party stateIdx cLen st_m).mp hlog
        rw [at?_encTr_of_lt tr₁ c.party stateIdx cLen st_m
          (Symbolic.Proofs.DyWP.TraceWP.skippedKeySrcLt_runTraceN ks (ss₁ ++ pre) s0 pk n seed rIdx src i hlog0)] at hat
        exact hi₁.chist.2.2.1 s0 pk n seed rIdx src i p₀ st₀ c₀ hlog0 hat hrc ch hch)
  rw [show ss = ((ss₁ ++ pre) ++ [.messageEncrypt c.party stateIdx cLen (tr₁.length + 2)]) ++ tail by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hss_eq]
  exact Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
    (by unfold runTraceN; rw [runSteps_append _ tail (setupTraceN ks)]
        exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible tail _ htail) rfl hi_step

end SendCtx

/-- Shared direct-`ExplainsKeygen` `send` slot (`SlotSend`), matching
`MilestoneN0.CliKeygenSlotContracts.send` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr` (`nsb-syn-26`). -/
theorem send_step_explained {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (_hext : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hagree : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks) (hpost : Symbolic.Proofs.Keygen.SlotEnv.PostBootCliCorrectFor Rel)
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hInv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {i : Inputs} {code : Nat} {out : HwBytes}
    {files : DirectorySnapshot}
    (hvalid : DY.Libsignal.Composed.Refinement.Keygen.ValidCallKeygen ks kb.rawDirB t c)
    (hcmd : c.cmd = .send peer)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c (t.dirs c.party) i)
    (hrel : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := by
  obtain ⟨hcoins_len_raw, hstdin_raw, hbnd, hbo, hcmd_body⟩ := hvalid
  unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hstdin_raw
  rw [hcmd] at hcoins_len_raw hstdin_raw hcmd_body
  have hcoins_len : c.coins.length = 64 := hcoins_len_raw
  have hstdin_lt : c.stdin.length < 2 ^ 32 := hstdin_raw
  obtain ⟨hparty, hpeer_eq, hbundle, hsent_lt, _⟩ := hcmd_body
  have hi_valid := Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hin
    (fun _ _ h => by rw [hcmd] at h; cases h)
  obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨k_lr, seen_lr, hklr⟩, hdeq_d⟩ :=
    Symbolic.Proofs.DyWP.StepWP.caller_ctx_of_pqDirInvFor hwf hInv.dirInv hbnd hbo hparty
  let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
  have hfs := (Symbolic.Proofs.DyWP.FsBootEnv.fsReadEquiv_pqSendInputsFor_of_inputsForKg
    realPEParams ks.aliceAddr ks.bobAddr (pt := c.stdin) (sc := coinsVec) hpeer_valid hklr hdeq_d
    hin (by rw [hcmd, hpeer_eq, ← hpr_eq]) hbundle rfl rfl).2
  have hodeq := hpost.send ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin coinsVec i code out files
    hwf_st hstdin_lt hi_valid (by rw [hin.1, hcmd, hpeer_eq, ← hpr_eq]; rfl) hin.2.2.1 hfs hrel
  have hrej_fn : ∀ {c₁}, c₁ ≠ 0 → CryptoVerification.SignalSession.OutcomeDirReadEquiv
        (filesOf (LibsignalBinary.UntrustedSpecs.Cli.pqSendInputsFor realPEParams
          ks.aliceAddr ks.bobAddr st c.stdin coinsVec).files)
        (filesOf i.files)
        (.exited c₁ [] (filesOf (LibsignalBinary.UntrustedSpecs.Cli.pqSendInputsFor
          realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).files))
        (.exited code out files) →
      StepInvKg interp ks kb (t.after ks c code out files)
        (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := fun hc₁ hodeq_r => by
    obtain ⟨hcode, hdeq_r, hpub_r⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject_noExtra
      realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d hin hbundle hodeq_r
    exact Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf (hcode ▸ hc₁) hparty hbo hdeq_r hpub_r hInv
  by_cases hcap : c.stdin.length > CryptoVerification.SignalSession.stdinCapBytes
  · simp only [hcap, ↓reduceIte] at hodeq; exact hrej_fn (by omega) hodeq
  by_cases hmax : c.stdin.length > CryptoVerification.SignalSession.maxPlaintextBytes
  · simp only [hcap, hmax, ↓reduceIte] at hodeq; exact hrej_fn (by omega) hodeq
  simp only [hcap, hmax, ↓reduceIte] at hodeq
  rcases hmod : pqSendModelFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec.toList with
    _ | _ | ⟨st_out, wire⟩ <;> rw [hmod] at hodeq
  · cases hodeq
  · exact hrej_fn (by omega) hodeq
  rcases hsess : st.session with _ | ⟨x, g_st⟩
  · simp [pqSendModelFor, hsess] at hmod
  obtain ⟨innerMsg, s', remote, henc, hrem_eq, htrust, _, hst_out_eq, hwire_eq⟩ :=
    pqSendModelFor_eq_some_some hsess hmod
  have henc_u := henc
  unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
    OutgoingTripleRatchet.encrypt at henc_u
  rcases hsc_eq : g_st.session.senderChain with _ | sc; · simp [hsc_eq] at henc_u
  simp only [hsc_eq, mut_exec_bind, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_get,
    Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_modifyGet] at henc_u
  split_ifs at henc_u; · simp at henc_u
  simp only [hrem_eq, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_pure] at henc_u
  split_ifs at henc_u; · simp at henc_u
  rcases hspqr_send : (pqxdhSpqrSession realPEParams).send g_st.session.pqRatchetState coinsVec.toList with
    _ | ⟨newPq, salt?, pqMsg⟩ <;> simp only [hspqr_send] at henc_u; · cases henc_u
  rcases hnextCk : sc.chainKey.nextChainKey realPEParams.C.F with _ | nextCk <;>
    simp only [hnextCk, mut_exec_bind, Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_liftE,
      Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_set,
      Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at henc_u
  · cases henc_u.1
  rcases henc_u with ⟨hinner_eq', hs'_raw⟩
  have hinner_eq := hinner_eq'.symm
  have hs'_eq : s' = { g_st.session with senderChain := some { sc with chainKey := nextCk }, pqRatchetState := newPq } := by
    rw [← hs'_raw]; cases hgs : g_st.session; simp only [hgs] at hsc_eq hrem_eq; subst hsc_eq hrem_eq; rfl
  let g_st' : GhostState HwBytes := { g_st with session := s' }
  let st' : PqParty := { st with session := some (x, g_st') }
  have hst_pid : ({ st with peerId := some remote, session := some (x, g_st') } : PqParty) = st' := by
    rw [Symbolic.Proofs.DyWP.FsBootEnv.peerId_eq_of_trusts hP.peerId_eq htrust]
    have hpid := hP.peerId_eq; cases st; simp only at hpid; subst hpid; rfl
  rw [hst_out_eq.trans hst_pid] at hodeq
  simp only [LibsignalBinary.UntrustedSpecs.Cli.pqxdhExpectedOutcomeFor,
    Option.map_some, CryptoVerification.SignalSession.observe] at hodeq
  obtain ⟨hcode_eq, hout_eq, hdeq_st', hpub'⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_ok_noExtra
    realPEParams ks.aliceAddr ks.bobAddr (st := st) (st' := st')
    (cmd := .send (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (coins := coinsVec.toList) (stdin := c.stdin) (expOut := wire)
    hpeer_valid rfl hklr
    (Symbolic.Proofs.DyWP.FsBootEnv.same_paths_of_session_update realPEParams ks.aliceAddr
      ks.bobAddr st st' rfl rfl (.inr rfl) rfl rfl rfl rfl) hin hbundle hodeq
  subst hcode_eq; subst out
  have hdeq'_pair : CryptoVerification.SignalSession.DirReadEquiv (scrubDir files)
      (filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
        (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
        (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) st')) := by
    simpa only [st', hmy_eq, hpr_eq] using hdeq_st'
  have hP' : PartyInvFor interp realPEParams ks accepted c.party st' (scrubDir files) :=
    hst_pid ▸ Symbolic.Proofs.DyWP.FsBootEnv.partyInvFor_update_session (k := remote) (x := x)
      (g' := g_st') hP htrust
      (Symbolic.Proofs.DyWP.StepWP.reachablePqxdhSessionFor_of_send (g_s := g_st) hwf_st hsess henc)
      (hst_pid.symm ▸ hdeq'_pair) hpub'
  have hwf_st' : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st' :=
    pqxdhPartyInSpecDomainFor_update_session hwf.2.1 hwf_st hsess
      (Symbolic.Proofs.DyWP.StepWP.reachablePqxdhSessionFor_of_send hwf_st hsess henc)
  have hdirInv' := Symbolic.Proofs.DyWP.StepWP.pqDirInvFor_update_party (code := 0) (out := wire)
    hwf hInv.dirInv hbo hparty
    (by unfold after; simp [show ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c from
        fun ⟨_, ⟨_, hr⟩, _⟩ => by rw [hcmd] at hr; cases hr])
    hP' (fun _ => rfl)
  let rec₀ := encodeRecordUnderExtras (fun _ => x) g_st
  let rec₁ := encodeRecordUnderExtras (fun _ => x) g_st'
  let rr₀ := sessionToRecordRecPending (pqSession x g_st)
  let rr₁ := sessionToRecordRecPending (pqSession x g_st')
  have hrec₀ : t.records ks c.party = some rec₀ := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hP, hsess]; rfl
  have hrec₁ : (t.after ks c 0 wire files).records ks c.party = some rec₁ := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf (by simpa [after] using hP')]; rfl
  have hrec_ne : ∀ q, q ≠ c.party → (t.after ks c 0 wire files).records ks q = t.records ks q :=
    fun q hq => by unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.records after; simp [hq]
  have hrec₀_rb : rec₀ = DY.Libsignal.Rust.recordBytes rr₀ :=
    encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st hsess
  have hrec₁_rb : rec₁ = DY.Libsignal.Rust.recordBytes rr₁ :=
    encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st' rfl
  obtain ⟨hscope₀, _, hcanon₀⟩ := recordCanon_triple_of_wfPqFor hwf_st hsess
  obtain ⟨hscope₁, hinScope₁, hcanon₁⟩ := recordCanon_triple_of_wfPqFor hwf_st' rfl
  have hrec₀_lt32 := sessionRecord_len_lt32_snd hpeer_valid hwf_st hsess
  have hrec₁_lt32 := sessionRecord_len_lt32_snd (st := st') hpeer_valid hwf_st' rfl
  have hooo₀ : SpqrOooBounded g_st.session.pqRatchetState := by
    have h0 := hInv.oooAll c.party rec₀ hrec₀
    rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.SndPure.pqStateOf_recordBytes_pure] at h0; exact h0
  have hooo₁_pq : SpqrOooBounded newPq :=
    (realSpqr_send_growth g_st.session.pqRatchetState c.coins newPq salt? pqMsg hooo₀
      (hscope₀ _ rfl) hspqr_send).1
  have hoooAll' : Symbolic.Swarm.CREF.COooAll ((t.after ks c 0 wire files).records ks) := fun q rec hq => by
    by_cases hqc : q = c.party
    · subst hqc; rw [hrec₁] at hq; injection hq with hq'; subst hq'
      rw [hrec₁_rb, Symbolic.Swarm.CREF.CliPure.SndPure.pqStateOf_recordBytes_pure]
      simpa only [rr₁, sessionToRecordRecPending, sessionToSessionRec, pqSession, g_st', hs'_eq] using hooo₁_pq
    · rw [hrec_ne q hqc] at hq; exact hInv.oooAll q rec hq
  have hbobKyberNone' : Symbolic.Proofs.Keygen.SlotEnv.BobRecordKyberNoneKg ks (t.after ks c 0 wire files) :=
    fun rr hrr => by
      by_cases hcb : c.party = ks.bob
      · rw [← hcb, hrec₁, hrec₁_rb] at hrr
        exact (aliceBaseKey_and_kyberNone_of_rb_kg (Option.some.inj hrr).symm rfl
          (by simpa only [rr₁, rr₀, sessionToRecordRecPending, pqSession, g_st', hs'_eq] using
            hInv.bobKyberNone rr₀ (by rw [← hcb, hrec₀, hrec₀_rb]))).2
      · rw [hrec_ne ks.bob (Ne.symm hcb)] at hrr; exact hInv.bobKyberNone rr hrr
  let ev := runEventOfKg c (some (0, wire))
  have hids_snoc : finalInitIdsKg (evs ++ [.run ev]) = finalInitIdsKg evs := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg_snoc_run]
    unfold Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg
      DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg
    simp [ev, runEventOfKg, hcmd]
  have hbobActiveBk' : ((t.after ks c 0 wire files).records ks ks.bob = none →
        activeBobBaseKeyKg ks (evs ++ [.run ev]) = none) ∧
      (∀ rr : RecordRec, (t.after ks c 0 wire files).records ks ks.bob =
          some (DY.Libsignal.Composed.Refinement.recordBytes rr) →
        activeBobBaseKeyKg ks (evs ++ [.run ev]) = some rr.current.aliceBaseKey) := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.activeBobBaseKeyKg_snoc_run]; unfold nextBobBaseKeyKg
    simp only [ev, runEventOfKg, hcmd]
    by_cases hcb : c.party = ks.bob
    · refine ⟨(fun hnone => by rw [← hcb, hrec₁] at hnone; cases hnone), fun rr hrr => ?_⟩
      rw [← hcb, hrec₁, hrec₁_rb] at hrr
      have habk : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
        have h := congrArg (fun r => r.current.aliceBaseKey) (recordBytes_injective (Option.some.inj hrr).symm)
        simpa only [normPending, Symbolic.Swarm.CREF.TR.normPendingS, rr₁, rr₀,
          sessionToRecordRecPending, sessionToSessionRec, pqSession, g_st'] using h
      rw [hInv.bobActiveBk.2 rr₀ (by rw [← hcb, hrec₀, hrec₀_rb]), habk]
    · rw [hrec_ne ks.bob (Ne.symm hcb)]; exact hInv.bobActiveBk
  have hwire_lt := Symbolic.Swarm.CREF.Cli.Slots.pqSendModelFor_wire_lt_2_64 hwf_st hsess hstdin_lt hmod
  have hinner_lt : innerMsg.serialized.length < 2 ^ 64 := by
    have := Symbolic.Swarm.CREF.Cli.Slots.messageEncrypt_pq_serialized_lt_for hstdin_lt henc; omega
  have hreach_pure := reachPqInvPure_of_wfPqFor hwf_st hsess
  have h_ver4 : g_st.session.sessionVersion = 4#32 := hreach_pure.1.1
  have hkyb_len := hreach_pure.1.2.2.2.2.2.2.2.2.2.2
  have hca_of_pp : g_st.session.pendingPreKey = true → c.party = ks.alice := fun hppT => by
    obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
    exact (aliceInitPending_match_snd ((hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀).recCanon c.party rec₀ hrec₀)
      hrec₀_rb hrec₀_lt32 hcanon₀ hppT).1
  obtain ⟨hinner_std, haddrs_36⟩ := encryptAddresses_and_innerMsg_snd hwf hP hsess h_ver4 hinner_eq hca_of_pp
  have hsent_body : sentBodyKg wire = some innerMsg.serialized := by
    cases hpp : g_st.session.pendingPreKey with
    | false => rw [show wire = wireWhisperTag :: innerMsg.serialized by rw [hwire_eq]; simp [hpp]; rfl]; rfl
    | true =>
      obtain ⟨g₀, ss₀, vis₀, hE₀, hnrc₀⟩ := hInv.witness
      obtain ⟨_, _, kpk₀, _, _, _, _, _, ct₀, _, _, _, _, _, _, _, _, _, _, hxk_eq, _, _, _, hct_s,
        _, _, _⟩ := aliceInitPending_match_snd
        ((hInv.clean g₀ ss₀ vis₀ hE₀ hnrc₀).recCanon c.party rec₀ hrec₀) hrec₀_rb hrec₀_lt32 hcanon₀ hpp
      set addr := serializeAddresses ks.aliceAddr ks.bobAddr
      set ct := gamma interp (realOpaqueSem interp) g₀ ct₀
      have hct_lt : (kyberKey ct).length < 2 ^ 64 := by rw [← hct_s, hkyb_len kpk₀ hxk_eq]; omega
      rw [firstMessageBody_eq_preKeyWire_snd hwire_eq hpp h_ver4 hxk_eq rfl rfl hct_s hct_lt hinner_lt]
      have hinner_t : innerMsg = sendSigMsg 4#8 sc salt? (some addr) g_st.session.previousCounter
          c.stdin g_st.session.localIdentity remote pqMsg := by simpa [hpp, addr] using hinner_std
      have htry : ∃ m_in, SignalMessage.tryFrom protoSignalCodec innerMsg.serialized = .ok m_in := by
        rw [hinner_t] at hinner_lt ⊢
        set mk := (sc.chainKey.messageKeys realCrypto.F).generateKeys realCrypto.F salt?
        set ctext := aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv c.stdin
        obtain ⟨hctext_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt_for realCrypto.F mk.macKey
          sc.ratchetKey.publicKey sc.chainKey.index g_st.session.previousCounter ctext pqMsg
          g_st.session.localIdentity remote (some addr) hinner_lt
        have haddr_len : addr.length = 36 := serializeAddresses_length_for hwf.2.1
        set mac := computeMac realCrypto.F g_st.session.localIdentity remote mk.macKey
          (serializeContent protoSignalCodec 4#8 sc.ratchetKey.publicKey sc.chainKey.index
            g_st.session.previousCounter ctext pqMsg (some addr))
        obtain ⟨m_in, hm_try, -⟩ := tryFrom_encodeWith (honestVar_kg addr pqMsg)
          ⟨4, sc.ratchetKey.publicKey.bytes.toList, sc.chainKey.index.toNat,
            g_st.session.previousCounter.toNat, ctext⟩ mac
          (by unfold mac computeMac CryptoGames.HMAC.hmacSha256Trunc8 macLength; simp [CryptoGames.HMAC.hmacWith])
          (honestWF_honestVar_kg addr pqMsg _ rfl sc.ratchetKey.publicKey.bytes.toList_length
            sc.chainKey.index.isLt g_st.session.previousCounter.isLt hctext_lt hpq_lt (by omega))
        rw [← trWireBytes_honestVar_kg,
          ← serializeContent_pendingFor_eq_trWireBytes _ _ _ _ _ addr haddr_len hctext_lt hpq_lt] at hm_try
        exact ⟨m_in, hm_try⟩
      obtain ⟨_, htry_ok⟩ := htry
      have hik_len : (ecKey g_st.session.localIdentity.publicKey.bytes.toList).length = 33 := by
        simp [ecKey, g_st.session.localIdentity.publicKey.bytes.toList_length]
      have hbk_len := x.pending.baseKey.bytes.toList_length
      exact Symbolic.Swarm.CREF.TR.SrHonestVer.sentBody_preKeyWire
        (preKeyId := x.pending.preKeyId) (spkId := x.pending.signedPreKeyId)
        (kpkId := kpk₀.preKeyId) (regId := x.localRegistrationId)
        (ik := ecKey g_st.session.localIdentity.publicKey.bytes.toList)
        (ek := x.pending.baseKey.bytes.toList) (ct := ct)
        (by omega) (by omega)
        (Symbolic.Swarm.CREF.TR.SrHonestVer.ecKeyParses_ecKey_of_32
          g_st.session.localIdentity.publicKey.bytes.toList_length)
        (by omega) (by simpa [kyberKey] using hct_lt) hinner_lt htry_ok
  have hsent_after : (t.after ks c 0 wire files).sent = t.sent ++ [innerMsg.serialized] := by
    unfold after; simp [hcmd, hsent_body]
  have hloc_ik_of_alice : c.party = ks.alice →
      g_st.session.localIdentity.serialize = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) := fun hca => by
    have hmeA := hP.me_eq; rw [hca] at hmeA
    simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, ↓reduceIte] at hmeA
    have hsl_len : (DY.Libsignal.Composed.Refinement.slice ks.coinsA 0 32).length = 32 := by
      unfold DY.Libsignal.Composed.Refinement.slice
      rw [List.length_take, List.length_drop, hwf.2.2.2.2.1]
      unfold DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen; omega
    unfold IdentityKey.serialize PublicKey.serialize ecKey
    rw [hreach_pure.1.2.2.2.1, hmeA]; dsimp only; unfold keygenIkSec
    rw [keyPairOf_pubKey_clamp_eq_pubBytes_snd hagree hsl_len]; rfl
  have ctx : SendStepCtx interp ks t evs accepted c peer wire files st x g_st sc remote newPq pqMsg
      salt? nextCk innerMsg s' :=
    ⟨hagree, hwf, hcmd, hcoins_len, hbo, hP, hdeq'_pair, hsc_eq, hrem_eq, hspqr_send,
     hnextCk, hinner_std, haddrs_36, hs'_eq, hwire_eq, hrec₀, hrec₁, hrec_ne, hrec₀_rb, hrec₁_rb,
     hrec₀_lt32, hrec₁_lt32, hcanon₀, hcanon₁, hinScope₁, hscope₁, hooo₁_pq, hinner_lt, h_ver4,
     hkyb_len, hloc_ik_of_alice, hsent_after, hids_snoc⟩
  exact
    { dirInv := hdirInv'
      oooAll := hoooAll'
      bobKyberNone := hbobKyberNone'
      bobActiveBk := hbobActiveBk'
      sendsFit := Symbolic.Proofs.Keygen.SlotEnv.sendsFitKg_snoc_run hInv.sendsFit fun _ out' _ hex => by
        have h : wire = out' := (Prod.mk.inj (Option.some.inj hex)).2
        exact h ▸ hwire_lt
      sentMatch := by
        rw [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg_append, ← hInv.sentMatch]
        unfold after
        simp only [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg, runEventOfKg, hcmd,
          List.append_nil, hsent_body]
      witness := send_step_witness hInv ctx hsent_lt
      clean := send_step_clean hInv ctx }

end Symbolic.Proofs.Keygen.SlotSend
