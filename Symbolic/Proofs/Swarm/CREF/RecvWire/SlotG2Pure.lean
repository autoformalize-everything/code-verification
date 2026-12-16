/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.RcvByPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.StoredRk -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.ByteChainReselect.C16
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpqrRkForgedMac
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainLeafA -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPure
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# Accepting Receive Raw Witnesses, Ratchet-Key Dispatch, and Shared Branch Cores

Defines `AuthenticDecryptRepB3AtSt`, `SaltFormConcl`, `NoRatchetPkDispatchAtSt`,
`RecvDecryptRawWitness` / `RecvWireRawWitness`, receive supply dischargers, and the shared
three-branch witness cores (`slotG2_skipped_witness_core`, `slotG2_noRatchet_witness_core`,
`slotG2_ratchetDH_witness_core`) used by both Whisper (`recvWireStepWitness_of_acceptCallBy₂K`)
and Promote (`BranchesPure`) receive proofs.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR hiding gamma_concat leValue_leBytes length_leBytes
  p25519_lt p25519_pos uOf_leBytes uOf_lt

cref_open

open DY DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvRep hiding gamma_trWireMsg gamma_litOf
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk (SkippedVarConcl)

/-- Salt-form authentic decrypt representation at a fixed provenance state `st_prov`. -/
@[expose] def AuthenticDecryptRepB3AtSt (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms₁ : List Move) (_body pt : HwBytes) (_t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (st_prov : TRState) (_salt seed : DY.Bytes) : Prop :=
  ∃ (st_s : TRState) (t_c coinsLen : Nat), st_s ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
    msg₀.pqRatchet = (DY.Spqr.spqrSend st_s.spqr (randTerm t_c coinsLen)).2.2 ∧
    DY.Spqr.spqrEmptyMsg msg₀.pqRatchet = false ∧
    ∃ (pqSalt ptTerm : DY.Bytes), pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      msg₀.mac = computeMac (trMsgKeys pqSalt seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg₀.ciphertext = some ptTerm ∧
      gamma interpretation S g ptTerm = pt

/-- Shared salt-form dispatch postcondition for Whisper/Promote receive supply predicates. -/
abbrev SaltFormConcl (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (body ptBytes : HwBytes) (m : SignalMessage) (st_prov : TRState)
    (pk seed k_own : DY.Bytes) (ctr : UInt32) : Prop :=
  ∃ (t₁ : DY.Bytes) (msg₁ : TRSignalMsg),
    t₁ ∈ recvRepresentations interpretation r₀ S g ms body ∧
    parseTrSignalMsg t₁ = some msg₁ ∧
    msg₁.version = messageVersion ∧ msg₁.ratchetKey = pk ∧ msg₁.counter = ctr ∧
    body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₁.wire) ∧
    (seed.AttackerKnows (runTraceMoves r₀ ms) ∨ ∃ salt ∈ honestSalts r₀ ms,
      AuthenticDecryptRepB3AtSt interpretation r₀ S g ms body ptBytes t₁ msg₁
        st_prov salt seed ∧
      gamma interpretation S g
        (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₁.wire) =
        gamma interpretation S g
          (computeMac (trMsgKeys salt seed).macKey st_prov.peerIk st_prov.myIk msg₁.wire) ∧
      interpretation aesCbcDecryptSymbol
        [m.ciphertext, gamma interpretation S g (trMsgKeys salt seed).cipherKey,
         (gamma interpretation S g (trMsgKeys salt seed).iv).take 16] = some ptBytes)

/-- No-ratchet ratchet-key dispatch hypothesis formulated with `AuthenticDecryptRepB3AtSt`. -/
@[expose] def NoRatchetPkDispatchAtSt (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms₁ : List Move) (_τ₁ : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx₀ : Nat) (body ptBytes : HwBytes) (m : SignalMessage) (st₀ : TRState)
    (c c' : RecvChain) (t₀ seed k_own : DY.Bytes) (msg₀ : TRSignalMsg),
    ModelRun r₀ ms₁ → (runTraceMoves r₀ ms₁).Reachable reachability →
    SignalMessage.tryFrom protoSignalCodec body = .ok m →
    t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body → parseTrSignalMsg t₀ = some msg₀ →
    msg₀.version = messageVersion → msg₀.counter = UInt32.ofBitVec m.counter →
    ¬RecvCollision interpretation r₀ S g ms₁ t₀ →
    ¬ReselectCollision interpretation r₀ S g ms₁ t₀ →
    ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀ →
    c ∈ st₀.recv → consumeMessageKey c msg₀.counter = some (seed, c') →
    (msg₀.ratchetKey = c.ratchetKey → recvSeed st₀ msg₀ = some seed) →
    k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀ msg₀ →
    Symbolic.Swarm.CREF.TR.G1.RecvHistInvTR interpretation S g r₀ ms₁ →
    Symbolic.Swarm.CREF.TR.G1.InstallWitnessTR r₀ (runTraceMoves r₀ ms₁) →
    RkKnownOrInit (runTraceMoves r₀ ms₁) c.ratchetKey →
    gamma interpretation S g c.ratchetKey = m.senderRatchetKey.bytes.toList →
    body.drop (body.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey
        st₀.peerIk st₀.myIk msg₀.wire) →
    st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) →
    st₀.myIk.AttackerKnows (runTraceMoves r₀ ms₁) →
    interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes →
    SaltFormConcl interpretation r₀ S g ms₁ body ptBytes m st₀ c.ratchetKey seed k_own msg₀.counter

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.TRPure (knows_setupPublic)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure hiding StEntry TREntry
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli)
open DY.Libsignal.PQXDH (serializedIk)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain recvChainFor consumeMessageKey computeMac
  messageVersion x25519LowOrder TRState TREvent TRSignalMsg parseTrSignalMsg
  isCurrentSnapshot skippedKeyUsedB receiverKeyUsedB trMsgKeys hmac trHonestWireMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (sha256CompressFunction aesCbcDecryptSymbol ExternCryptoLawsHold)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG
open Proofs.libsignal.RngG.R3 (dhRatchetStep_ok_inv ratchetStateOf)
open Proofs.libsignal.RngG.CliPure.R3 (takeSkippedKey_ok_some_inv RecordChainsWF3)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf saltToBytes)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (gamma_trMsgKeys_eq_generateKeys
  stateRel_sessionToRecordRec_extract_TR gamma_computeMac_tr)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry
  isCurrentSnapshot_append_non_st at?_eq_none_of_le at?_append_of_lt
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR.FreshSigma hiding TREntry StEntry
open Symbolic.Swarm.CREF.TR.G1 Symbolic.Swarm.CREF.CliPure.TR.G1
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk (SkippedVarConcl)

/-! ## Private Ratchet-Key Dispatch & Witness Disjunction Helpers -/

private theorem svk_recvChainFor_false' {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    (h : recvChainFor st.toDRState pk = some (c, false)) :
    c ∈ st.recv ∧ c.ratchetKey = pk := by
  unfold recvChainFor at h; split at h
  · next c' hf =>
    injection h with h; injection h with hc _; subst c'
    unfold DY.Libsignal.TripleRatchet.findRecvChain at hf
    exact ⟨List.mem_of_find?_eq_some hf, eq_of_beq (by simpa using List.find?_some hf)⟩
  · split at h <;> cases h

private theorem g1_disj_to_salt_form_at
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms₁ : List Move} {body ptBytes : HwBytes} {m : SignalMessage}
    {st_prov : TRState} {t₁ pk seed k_own : DY.Bytes} {msg₁ : TRSignalMsg}
    (hreach : (runTraceMoves r₀ ms₁).Reachable reachability)
    (hseed_kdf : ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2)
    (ht₁ : t₁ ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₁ : parseTrSignalMsg t₁ = some msg₁)
    (hver₁ : msg₁.version = messageVersion) (hrk₁ : msg₁.ratchetKey = pk)
    (hMacBytes₁ : body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₁.wire))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes)
    (hDisj : seed.AttackerKnows (runTraceMoves r₀ ms₁) ∨
      TR.G1.AuthenticDecryptRepB3_g1 interpretation r₀ S g ms₁ body ptBytes msg₁ st_prov seed k_own) :
    SaltFormConcl interpretation r₀ S g ms₁ body ptBytes m st_prov pk seed k_own msg₁.counter := by
  rcases hDisj with hSeedK | ⟨salt, hsalt_mem, ⟨hck_eq, hmk_eq, hiv_eq⟩, hAuth⟩
  · exact ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, rfl, hMacBytes₁, Or.inl hSeedK⟩
  · obtain ⟨t', msg', ptTerm, pqSalt, ht'_mem, ht'_kn, hpqSalt_kn, _, _,
      hparse', hver', hrk', hctr', _, hmac', hdec', hpt_gam⟩ := hAuth
    have hMacBytes' : body.drop (body.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg'.wire) := by
      have hw := (ht'_mem.2.2.2 msg' hparse').1.trans (ht₁.2.2.2 msg₁ hparse₁).1.symm
      rw [hMacBytes₁]; unfold DY.Libsignal.TripleRatchet.computeMac hmac
      rw [gamma_trunc8, gamma_trunc8, gamma_kdfExtract, gamma_kdfExtract,
        RecvRep.gamma_concat, RecvRep.gamma_concat, RecvRep.gamma_concat, RecvRep.gamma_concat, hw]
    rcases honest_encrypt_mac_pqRatchet_prov_or_keysKnown_tr hreach ht'_kn hparse' hmac' with
      ⟨st_s, t_c, coinsLen, hst_s, hpq_eq, hempty⟩ | ⟨_, hmk_kn, _⟩
    · refine ⟨t', msg', ht'_mem, hparse', hver'.trans hver₁, hrk'.trans hrk₁, hctr', hMacBytes',
        Or.inr ⟨salt, hsalt_mem,
          ⟨st_s, t_c, coinsLen, hst_s, hpq_eq, hempty, pqSalt, ptTerm, hpqSalt_kn, hmac',
            hdec', hpt_gam⟩, ?_, by rw [hck_eq, hiv_eq]; exact hDecOk⟩⟩
      unfold DY.Libsignal.TripleRatchet.computeMac hmac
      rw [gamma_trunc8, gamma_trunc8, gamma_kdfExtract, gamma_kdfExtract, hmk_eq]
    · obtain ⟨ck, rfl⟩ := hseed_kdf
      exact ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, rfl, hMacBytes₁,
        Or.inl (TR.G1.seed_known_of_macKey_known_tr hreach hmk_kn)⟩

private theorem exists_kdfCk_of_consumeMessageKey
    {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hcons : consumeMessageKey c counter = some (seed, c')) :
    ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2 := by
  unfold consumeMessageKey at hcons
  repeat (split at hcons; · cases hcons)
  simp only [Option.some.injEq, Prod.mk.injEq] at hcons
  exact ⟨_, hcons.1.symm⟩

private theorem exists_kdfCk_of_recvSeed
    {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes} (hseed : recvSeed st msg = some seed) :
    ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2 := by
  unfold recvSeed at hseed
  split at hseed
  · rcases hrcf : recvChainFor st.toDRState msg.ratchetKey with _ | ⟨c, fresh⟩
    · simp [hrcf] at hseed
    · rw [hrcf] at hseed; dsimp only [Option.map] at hseed
      rcases hcons : consumeMessageKey c msg.counter with _ | ⟨s', c'⟩
      · simp [hcons] at hseed
      · rw [hcons] at hseed; injection hseed with hs; subst hs
        exact exists_kdfCk_of_consumeMessageKey hcons
  · cases hseed

private theorem recvSeed_eq_some_of_fresh_sameBase'
    {st₀_src : TRState} {pk seed : DY.Bytes} {c₀ c₀' : RecvChain} {msg₀ : TRSignalMsg}
    {counter : UInt32} (hver₀ : msg₀.version = messageVersion) (hctr₀ : msg₀.counter = counter)
    (hrcf : recvChainFor st₀_src.toDRState pk = some (c₀, true))
    (hcons : consumeMessageKey c₀ counter = some (seed, c₀'))
    (hbase : DY.X25519.normalizeX25519Key msg₀.ratchetKey = DY.X25519.normalizeX25519Key pk)
    (hfind : findRecvChain st₀_src.recv msg₀.ratchetKey = none) :
    recvSeed st₀_src msg₀ = some seed ∧
    ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2 := by
  unfold recvChainFor at hrcf
  split at hrcf; · cases hrcf
  split at hrcf; · cases hrcf
  next hlow =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hrcf
  have hlow_msg : x25519LowOrder msg₀.ratchetKey = false := by
    unfold x25519LowOrder; rw [hbase]; exact Bool.eq_false_iff.mpr hlow
  have hcc : DY.Libsignal.TripleRatchet.createChain st₀_src.rk msg₀.ratchetKey st₀_src.dhs =
      DY.Libsignal.TripleRatchet.createChain st₀_src.rk pk st₀_src.dhs := by
    unfold DY.Libsignal.TripleRatchet.createChain DY.X25519.agree; rw [hbase]
  let c_msg : RecvChain :=
    { ratchetKey := msg₀.ratchetKey
      chainKey := (DY.Libsignal.TripleRatchet.createChain st₀_src.rk msg₀.ratchetKey st₀_src.dhs).2
      index := 0, rIdx := st₀_src.rIdx + 2 }
  have hck_eq : c₀.chainKey = c_msg.chainKey := by rw [← hrcf.1]; dsimp only [c_msg]; rw [hcc]
  have hidx_eq : c₀.index = c_msg.index := by rw [← hrcf.1]
  have hcons' : consumeMessageKey c₀ msg₀.counter = some (seed, c₀') := hctr₀ ▸ hcons
  have hcons_msg : ∃ c_msg', consumeMessageKey c_msg msg₀.counter = some (seed, c_msg') := by
    unfold consumeMessageKey at hcons' ⊢; rw [← hck_eq, ← hidx_eq]
    split at hcons'; · cases hcons'
    next h1 =>
    split at hcons'; · cases hcons'
    next h2 =>
    split at hcons'; · cases hcons'
    next h3 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hcons'
    simp only [h1, h2, h3, ↓reduceIte]
    exact ⟨_, congrArg (fun s => some (s, _)) hcons'.1⟩
  obtain ⟨c_msg', hcm⟩ := hcons_msg
  have hrcf_msg : recvChainFor st₀_src.toDRState msg₀.ratchetKey = some (c_msg, true) := by
    unfold recvChainFor
    have hfind' : findRecvChain st₀_src.toDRState.recv msg₀.ratchetKey = none := hfind
    simp [hfind', hlow_msg, c_msg]
  exact ⟨by unfold recvSeed; simp [hver₀, hrcf_msg, hcm], exists_kdfCk_of_consumeMessageKey hcons⟩

private theorem skippedVar_of_seedKnown'
    {interpretation : ExternInterpretation} (hEq : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g' : Ghost} {ms₁ : List Move}
    {body ptext : HwBytes} {m : SignalMessage} {st₀_src : TRState}
    {t₀ pk seed k_own : DY.Bytes} {msg₀ : TRSignalMsg}
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion) (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hrkK : pk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hSeedK : seed.AttackerKnows (runTraceMoves r₀ ms₁))
    (hγ_pk : gamma interpretation S g' pk = m.senderRatchetKey.bytes.toList)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g'
      (computeMac (trMsgKeys k_own seed).macKey st₀_src.peerIk st₀_src.myIk msg₀.wire))
    (hPeerK : st₀_src.peerIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hMyK : st₀_src.myIk.AttackerKnows (runTraceMoves r₀ ms₁)) :
    SkippedVarConcl interpretation r₀ S g' ms₁ body ptext m st₀_src pk seed k_own := by
  obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hver₁, hrk₁, hctr₁, hMacBytes₁⟩ :=
    Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk.svk_rk_switch_of_seedKnown
      interpretation hEq r₀ S g' ms₁ body m htry
      ht₀ hparse₀ hrkK hSeedK hMacBytes hPeerK hMyK hγ_pk
  exact ⟨t₁, msg₁, ht₁_rep, hparse₁, hver₁.trans hver₀, hrk₁, hctr₁.trans hctr₀, hMacBytes₁,
    Or.inl hSeedK⟩

private theorem skippedVar_of_litJunk'
    {interpretation : ExternInterpretation} (hEq : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g' : Ghost} {ms₁ : List Move}
    {body ptext : HwBytes} {m : SignalMessage} {st₀_src : TRState}
    {t₀ pk seed k_own : DY.Bytes} {msg₀ : TRSignalMsg}
    {ses : DY.Libsignal.TripleRatchet.SessionInfo} {rIdx srcIdx skIdx : Nat}
    (hreach : (runTraceMoves r₀ ms₁).Reachable reachability)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion) (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hlog : (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored ses pk (UInt32.ofBitVec m.counter) seed rIdx srcIdx) skIdx)
    (hj : TR.G1.LitJunk pk) (hγ_pk : gamma interpretation S g' pk = m.senderRatchetKey.bytes.toList)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g'
      (computeMac (trMsgKeys k_own seed).macKey st₀_src.peerIk st₀_src.myIk msg₀.wire))
    (hPeerK : st₀_src.peerIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hMyK : st₀_src.myIk.AttackerKnows (runTraceMoves r₀ ms₁)) :
    SkippedVarConcl interpretation r₀ S g' ms₁ body ptext m st₀_src pk seed k_own := by
  obtain ⟨hrkK, hSeedK⟩ :=
    TR.G1.skippedSeedKnownTR_of_sinv (TR.G1.sinvTR_reachable TR.G1.ckKnownCasesTR hreach) hlog hj
  exact skippedVar_of_seedKnown' hEq htry ht₀ hparse₀ hver₀ hctr₀ hrkK hSeedK hγ_pk
    hMacBytes hPeerK hMyK

private theorem rk_attackerKnows_of_rkKnownOrInit_variant {tr : ExecTrace} {pk : DY.Bytes}
    {x : DY.X25519.Variant.SubF DY.Bytes}
    (hrk_oi : RkKnownOrInit tr pk) (hVar : pk.view? DY.X25519.Variant.SubF = some x) :
    pk.AttackerKnows tr := by
  rcases hrk_oi with hak | rfl; · exact hak
  rw [show (DY.DiffieHellman.dhPk (randTerm 2 32)).view? DY.X25519.Variant.SubF = none from
    DY.BytesView.view?_pack_eq_none _ _] at hVar
  cases hVar

private theorem rk_attackerKnows_of_rkKnownOrInit_litJunk {tr : ExecTrace} {pk : DY.Bytes}
    (hrk_oi : RkKnownOrInit tr pk) (hj : TR.G1.LitJunk pk) :
    pk.AttackerKnows tr := by
  rcases hrk_oi with hak | rfl; · exact hak
  refine absurd ?_ (hj 2)
  unfold DY.X25519.normalizeX25519Key
  dsimp only [DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

private theorem decryptWitness_of_g1_disj_at
    {interpretation : ExternInterpretation} (hCrypto : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {g : Ghost} {p : Participant} {stateIdx : Nat} {ms₁ : List Move} {evs : List MachineEvent}
    {sent : List HwBytes} {recBytes body pt : HwBytes} {rec : RecordRec}
    {st st_in st_prov : TRState} {g_rw : RecvWireGhost} {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    {m : SignalMessage} {rk seed k_own : DY.Bytes} {newPqrState : HwBytes} {pqrKey : HKDF.Salt}
    {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ evs) (hfit : SrHonestVer.SendsFit evs)
    (hsent : sent = sentBodies evs) (hrecBytes : recBytes = recordBytes rec)
    (hrel : StateRel interpretation S g st rec) (hspqr_eq : st_in.spqr = st.spqr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes g_rw.sess)
    (hpq : PqFromHonest sent body) (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hrk₀ : msg₀.ratchetKey = rk)
    (hIkEq : st_prov.peerIk = st_in.peerIk ∧ st_prov.myIk = st_in.myIk)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire))
    (hPeerK : st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hMyK : st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some pt)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hDisj : seed.AttackerKnows (runTraceMoves r₀ ms₁) ∨ ∃ salt ∈ honestSalts r₀ ms₁,
      AuthenticDecryptRepB3AtSt interpretation r₀ S g ms₁ body pt t₀ msg₀ st_prov salt seed ∧
      gamma interpretation S g
          (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) =
        gamma interpretation S g
          (computeMac (trMsgKeys salt seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) ∧
      interpretation aesCbcDecryptSymbol
        [m.ciphertext, gamma interpretation S g (trMsgKeys salt seed).cipherKey,
         (gamma interpretation S g (trMsgKeys salt seed).iv).take 16] = some pt) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm spqr' key : DY.Bytes)
      (spqrMsgIdx : UInt32),
      t' ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧ t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = messageVersion ∧
      msg'.ratchetKey = rk ∧ msg'.counter = msg₀.counter ∧
      Spqr.spqrRecv st_in.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      gamma interpretation S g spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st_in.peerIk st_in.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t' = body ∧ gamma interpretation S g ptTerm = pt := by
  suffices ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm : DY.Bytes),
      t' ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧ t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = messageVersion ∧
      msg'.ratchetKey = rk ∧ msg'.counter = msg₀.counter ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st_prov.peerIk st_prov.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg'.ciphertext = some ptTerm ∧ gamma interpretation S g ptTerm = pt by
    obtain ⟨t', msg', pqSalt, ptTerm, ht', hpq', hkn', hparse', hver', hrk', hctr', hempty',
      hmac', hdec', hpt'⟩ := this
    obtain ⟨_, hOut⟩ := PureRecvEval.spqrRecv_step_bridge_of_not_empty_pending_pure
      interpretation hCrypto r₀ S hS g ms₁ p stateIdx recBytes body rec st st_in g_rw
      t' msg' m newPqrState pqrKey hst hrecBytes hrel hspqr_eq hcanon_q ht' hparse' htry
      hempty' hrecv_spqr
    obtain ⟨spqrMsgIdx, spqr', key, hspqr_step, hspqr'_gam, _⟩ := hOut.exists_step
    rw [hIkEq.1, hIkEq.2] at hmac'
    exact ⟨t', msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx, ht', hpq', hkn', hparse', hver',
      hrk', hctr', hspqr_step, hspqr'_gam, hmac', hdec', ht'.2.1, hpt'⟩
  rcases hDisj with hseed_kn | ⟨salt, _, hAuth, _, _⟩
  · obtain ⟨t', msg', ptTerm, pqSalt, ht'_rep, ht'_kn, hpqSalt_kn, _, _, hparse', hver', hrk',
      hctr', _, hempty', hmac', hdec', hpt_gam⟩ :=
      forged_decrypt_rep_of_seedKnown_with_sendMsg_tr interpretation hCrypto r₀ S g ms₁ evs body
        pt m hmp hfit (hsent ▸ hpq) htry t₀ msg₀ ht₀ hparse₀ st_prov seed k_own hMacBytes hPeerK
        hMyK hDecOk hseed_kn
    exact ⟨t', msg', pqSalt, ptTerm, ht'_rep, hpqSalt_kn, ht'_kn, hparse', hver'.trans hver₀,
      hrk'.trans hrk₀, hctr', hempty', hmac', hdec', hpt_gam⟩
  · obtain ⟨_, _, _, _, _, hempty, pqSalt, ptTerm, hpqSalt_kn, hmac₀, hdec₀, hpt_gam⟩ := hAuth
    exact ⟨t₀, msg₀, pqSalt, ptTerm, ht₀, hpqSalt_kn, ht₀.1, hparse₀, hver₀, hrk₀, rfl, hempty,
      hmac₀, hdec₀, hpt_gam⟩

/-! ## Raw Accepting-Decrypt Witness (`RecvDecryptRawWitness` / `RecvWireRawWitness`) -/

/-- Tag-generic one-step accepting decrypt witness at `(g, ms)` before collision exclusion. -/
@[expose] def RecvDecryptRawWitness (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (g : Ghost) (ms : List Move)
    (acc mid : List MachineEvent) (p : Participant) (tag : BitVec 8)
    (body b pt : HwBytes) : Prop :=
  ∃ (g₁ : Ghost) (stateIdx : Nat) (spqrMsgIdx : UInt32) (pqSalt t_m : DY.Bytes) (m : Move),
    CBadSigmaFrame g g₁ (runTraceMoves r ms).length ∧
    t_m ∈ recvRepresentations interpretation r S g ms b ∧
    pqSalt.AttackerKnows (runTraceMoves r ms) ∧
    DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) stateIdx = true ∧
    (m = Move.decrypt p stateIdx ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
          spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
      ∃ skIdx, m = Move.decryptSkipped p stateIdx ((runTraceMoves r ms).length + 1) skIdx
        (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag))) ∧
    MatchedPrefix interpretation r S who g₁
      (ms ++ ([.attackerSend pqSalt, .attackerSend t_m] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt]))

/-- Whisper specialization (`tag = wireWhisperTag`, `b = body`) of `RecvDecryptRawWitness`. -/
abbrev RecvWireRawWitness (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (g : Ghost) (ms : List Move)
    (acc mid : List MachineEvent) (p : Participant) (body pt : HwBytes) : Prop :=
  RecvDecryptRawWitness interpretation r S who g ms acc mid p wireWhisperTag body body pt

/-! ## Whisper/Promote Receive Supply Predicates and Dischargers -/

/-- Skipped-key public-key dispatch supply predicate. -/
@[expose] def SkippedPkDispatchAtKPure (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms₁ : List Move)
    (_τ₁ : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx₀ : Nat) (body ptBytes : HwBytes) (m : SignalMessage)
    (st₀ st_prov : TRState) (t₀ pk seed k_own : DY.Bytes) (msg₀ : TRSignalMsg)
    (rIdx srcIdx skIdx : Nat),
    SignalMessage.tryFrom protoSignalCodec body = .ok m →
    t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body →
    parseTrSignalMsg t₀ = some msg₀ →
    msg₀.version = messageVersion →
    msg₀.counter = UInt32.ofBitVec m.counter →
    ¬RecvCollision interpretation r₀ S g ms₁ t₀ →
    ¬ReselectCollision interpretation r₀ S g ms₁ t₀ →
    ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀ →
    st_prov ∈ availableStates r₀ (runTraceMoves r₀ ms₁) →
    (st_prov.peerIk = st₀.peerIk ∧ st_prov.myIk = st₀.myIk) →
    (∀ (msg : TRSignalMsg), msg.version = messageVersion → msg.ratchetKey = pk →
      msg.counter = msg₀.counter → recvSeed st_prov msg = some seed) →
    k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st_prov msg₀ →
    k_own = ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack →
    (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter)
        seed rIdx srcIdx) skIdx →
    TR.G1.RecvHistInvTR interpretation S g r₀ ms₁ →
    TR.G1.InstallWitnessTR r₀ (runTraceMoves r₀ ms₁) →
    (TR.G1.JunkTR pk → ∀ x, pk.view? DY.X25519.Variant.SubF = some x →
      seed.AttackerKnows (runTraceMoves r₀ ms₁)) →
    gamma interpretation S g pk = m.senderRatchetKey.bytes.toList →
    body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) →
    st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) →
    st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁) →
    interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes →
    SaltFormConcl interpretation r₀ S g ms₁ body ptBytes m st_prov pk seed k_own msg₀.counter

/-- Byte-chain reselection obligation at `(r₀, S, g, ms₁, τ₁)`. -/
@[expose] def RcvByteChainReselectAt
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms₁ : List Move) (_τ₁ : List MachineEvent) : Prop :=
  ∀ (body : HwBytes) (m : SignalMessage) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (st₀ : TRState)
    (c c' : RecvChain) (seed k_own : DY.Bytes),
    TR.G1.RecvHistInvTR interpretation S g r₀ ms₁ →
    TR.G1.InstallWitnessTR r₀ (runTraceMoves r₀ ms₁) →
    SignalMessage.tryFrom protoSignalCodec body = .ok m →
    t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body →
    parseTrSignalMsg t₀ = some msg₀ →
    msg₀.version = messageVersion →
    ¬RecvCollision interpretation r₀ S g ms₁ t₀ →
    ¬ReselectCollision interpretation r₀ S g ms₁ t₀ →
    st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms₁) →
    c ∈ st₀.recv →
    gamma interpretation S g c.ratchetKey = m.senderRatchetKey.bytes.toList →
    c.ratchetKey.AttackerKnows (runTraceMoves r₀ ms₁) →
    consumeMessageKey c msg₀.counter = some (seed, c') →
    k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀ msg₀ →
    body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st₀.peerIk st₀.myIk msg₀.wire) →
    ∃ (t₁ : DY.Bytes) (msg₁ : TRSignalMsg),
      t₁ ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧
      parseTrSignalMsg t₁ = some msg₁ ∧ msg₁.version = messageVersion ∧
      msg₁.ratchetKey = c.ratchetKey ∧ msg₁.counter = msg₀.counter ∧
      recvSeed st₀ msg₁ = some seed ∧
      k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀ msg₁ ∧
      body.drop (body.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own seed).macKey st₀.peerIk st₀.myIk msg₁.wire) ∧
      ¬RecvCollision interpretation r₀ S g ms₁ t₁

theorem rcv_byteChainReselectAt_of_c16
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms₁ : List Move) (τ₁ : List MachineEvent) :
    RcvByteChainReselectAt interpretation r₀ S g ms₁ τ₁ := by
  intro body m t₀ msg₀ st₀ c c' seed k_own hHist _hIW htry ht₀ hparse₀ hver₀ hNotCol₀ hNotRS₀
    hst₀ hc_mem hγ_pk hrkK hcons₀ hk_own hMacBytes
  obtain ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, _, _, hseed₁, hk₁, hMac₁, hNC₁⟩ :=
    TR.reselect_of_not_reselectCollision hHist htry ht₀ hparse₀ hver₀ hNotCol₀ hNotRS₀ hst₀ hc_mem
      hγ_pk hrkK hcons₀ hk_own hMacBytes
  exact ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, hseed₁, hk₁, hMac₁, hNC₁⟩

/-- `RcvByteChainReselectAt` holds at every clean explanation. -/
theorem slot_reselect_pure (interpretation : ExternInterpretation)
    {r₀ : ProtocolSetup} (_hwf : ProtocolSetupWF r₀)
    {S : OpaqueSymbolSemantics} (_hS : S = compSemOf interpretation r₀)
    {who : List Participant} {ok : Nat → Bool}
    {acc : List MachineEvent} (g : Ghost) (ms : List Move)
    (_hc : CleanBy interpretation r₀ S who ok g ms acc) :
    RcvByteChainReselectAt interpretation r₀ S g ms acc :=
  rcv_byteChainReselectAt_of_c16 interpretation r₀ S g ms acc

/-- Non-junk `SkippedKeyStored` provenance and non-low-order ratchet-key supply. -/
@[expose] def RcvSkippedNotJunkSeedProvAt
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms₁ : List Move) : Prop :=
  ∀ (p : Participant) (st₀ st_prov : TRState) (m : SignalMessage) (pk seed : DY.Bytes)
    (rIdx srcIdx skIdx : Nat),
    st_prov ∈ availableStates r₀ (runTraceMoves r₀ ms₁) →
    (∀ msg, msg.version = messageVersion → msg.ratchetKey = pk →
      msg.counter = UInt32.ofBitVec m.counter → recvSeed st_prov msg = some seed) →
    (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter)
        seed rIdx srcIdx) skIdx →
    gamma interpretation S g pk = m.senderRatchetKey.bytes.toList →
    ¬TR.G1.JunkTR pk →
    TR.RkKnownOrInit (runTraceMoves r₀ ms₁) pk ∧
    (∀ c₀ : RecvChain, recvChainFor st_prov.toDRState pk = some (c₀, true) →
      ∃ (st₁_post : TRState) (c₁ : RecvChain),
        st₁_post ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
        c₁ ∈ st₁_post.recv ∧ c₁.ratchetKey = pk ∧
        DY.X25519.isLowOrderKey ((gamma interpretation S g pk).map BitVec.toNat) = false)

theorem rcv_skippedNotJunkSeedProvAt_of_notLowAll
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms₁ : List Move} (hreach : (runTraceMoves r₀ ms₁).Reachable reachability)
    (hlow : TR.RecvRkNotLowAll interpretation S g r₀ ms₁) :
    RcvSkippedNotJunkSeedProvAt interpretation r₀ S g ms₁ := by
  intro p st₀ _st_prov m pk seed rIdx srcIdx skIdx _hst_prov _hseed_m hlog _hγ_pk _hJunk
  obtain ⟨hrkK, ⟨_, st₁_post, _, c₁, hst₁_at, hc₁_mem, hc₁_rk, _, _⟩, _⟩ :=
    provEvTR_reachable hreach (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter)
      seed rIdx srcIdx skIdx hlog
  have hst₁_avail := TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms₁ hst₁_at
  have hNotLow : DY.X25519.isLowOrderKey ((gamma interpretation S g pk).map BitVec.toNat) = false := by
    rw [← hc₁_rk]; exact hlow st₁_post hst₁_avail c₁ hc₁_mem
  exact ⟨Or.inl hrkK, fun _ _ => ⟨st₁_post, c₁, hst₁_avail, hc₁_mem, hc₁_rk, hNotLow⟩⟩

private theorem rcv_g1_authentic_or_seed_known
    {interpretation : ExternInterpretation} (hEq : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {b ptext : HwBytes} {parsed : SignalMessage}
    (hSkel : TR.G1.HonestSkelUniq interpretation r₀ S g ms)
    (hABS' : TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    {st₀ : TRState} (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    {mkSeed : DY.Bytes} (hseed : recvSeed st₀ msg₀ = some mkSeed)
    {k_own : DY.Bytes} (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interpretation aesCbcDecryptSymbol [parsed.ciphertext,
       gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    TR.G1.AuthenticDecryptRepB3_g1 interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed k_own := by
  have hIk := TR.G1.Ik.availableIkShapeId_all r₀ ms
  rcases TR.G1.g1a_case_split interpretation r₀ S g ms b t₀ msg₀ hreach ht₀ hparse₀
      hNotCol st₀ hst₀ mkSeed hseed k_own hk_own hMacBytes with
    hSeedKnows | hCaseB | hCaseC
  · exact Or.inl hSeedKnows
  · obtain ⟨salt₁, hsalt₁, hTripleEq, pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s,
      ns_s, pn_s, hmac_eq, htrunc_ak, hsh_inp⟩ := hCaseB
    let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk a_s) ns_s pn_s
      (DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey
        (trMsgKeys pqSalt_s seed_s).iv m_s) pqMsg_s
    let inp₀ := hmac (trMsgKeys pqSalt_s seed_s).macKey
      (DY.Concat.concat myIk_s (DY.Concat.concat peerIk_s wire_s))
    have hDecOk_salt₁ : interpretation aesCbcDecryptSymbol [parsed.ciphertext,
         gamma interpretation S g (trMsgKeys salt₁ mkSeed).cipherKey,
         (gamma interpretation S g (trMsgKeys salt₁ mkSeed).iv).take 16] = some ptext := by
      rw [hTripleEq.1, hTripleEq.2.2]; exact hDecOk
    rcases TR.G1.g1b_honest_send_branch_strong interpretation hEq r₀ S g ms b ptext parsed
        hSkel hIk hreach hTryFrom t₀ msg₀ ht₀ hparse₀ st₀ hst₀ mkSeed hseed salt₁
        hDecOk_salt₁ salt₁ inp₀ rfl hmac_eq htrunc_ak hsh_inp with
      hinp_ak | hAuth
    · exact TR.G1.g1c_own_key_branch' interpretation r₀ S g ms b ptext hABS' hreach
        t₀ msg₀ ht₀ hparse₀ hNotCol st₀ hst₀ mkSeed hseed k_own
        ⟨salt₁, inp₀, hsalt₁, hTripleEq, hmac_eq, hinp_ak, hsh_inp⟩
    · exact Or.inr ⟨salt₁, hsalt₁, hTripleEq, hAuth⟩
  · exact TR.G1.g1c_own_key_branch' interpretation r₀ S g ms b ptext hABS' hreach
      t₀ msg₀ ht₀ hparse₀ hNotCol st₀ hst₀ mkSeed hseed k_own hCaseC

private theorem rcv_skippedVar_of_rk_eq {interpretation : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {body ptBytes : HwBytes} {m : SignalMessage} {st₀ : TRState}
    {t₀ pk seed k_own : DY.Bytes} {msg₀ : TRSignalMsg}
    (hSkel : TR.G1.HonestSkelUniq interpretation r₀ S g ms)
    (hABS' : TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hrk₀ : msg₀.ratchetKey = pk) (hseed : recvSeed st₀ msg₀ = some seed)
    (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes) :
    SkippedVarConcl interpretation r₀ S g ms body ptBytes m st₀ pk seed k_own :=
  ⟨t₀, msg₀, ht₀, hparse₀, hver₀, hrk₀, hctr₀, hMacBytes,
    rcv_g1_authentic_or_seed_known hEq hSkel hABS' hreach htry ht₀ hparse₀ hNotCol
      hst₀ hseed hk_own hMacBytes hDecOk⟩

private theorem skippedVarConcl_to_salt_form
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {body ptBytes : HwBytes} {m : SignalMessage}
    {st₀ : TRState} {pk seed k_own : DY.Bytes} {ctr : UInt32}
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hctr₀ : ctr = UInt32.ofBitVec m.counter)
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes)
    (hConcl : SkippedVarConcl interpretation r₀ S g ms body ptBytes m st₀ pk seed k_own)
    (hseed_kdf : ∀ (msg₁ : TRSignalMsg), msg₁.version = messageVersion → msg₁.ratchetKey = pk →
      msg₁.counter = UInt32.ofBitVec m.counter →
      ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2) :
    SaltFormConcl interpretation r₀ S g ms body ptBytes m st₀ pk seed k_own ctr := by
  obtain ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, hMacBytes₁, hDisj⟩ := hConcl
  obtain ⟨t₂, msg₂, ht₂, hparse₂, hver₂, hrk₂, hctr₂, hMacBytes₂, hOut⟩ :=
    g1_disj_to_salt_form_at hreach (hseed_kdf msg₁ hver₁ hrk₁ hctr₁) ht₁ hparse₁ hver₁ hrk₁
      hMacBytes₁ hDecOk hDisj
  exact ⟨t₂, msg₂, ht₂, hparse₂, hver₂, hrk₂, hctr₂.trans (hctr₁.trans hctr₀.symm),
    hMacBytes₂, hOut⟩

theorem rcv_hPkDNR_of_reselect
    {interpretation : ExternInterpretation} (hEq : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} (_hwf : ProtocolSetupWF r₀) {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {g' : Ghost} {ms₁ : List Move} {τ₁ : List MachineEvent}
    (_hc : CleanBy interpretation r₀ S who ok g' ms₁ τ₁)
    (hSkel : TR.G1.HonestSkelUniq interpretation r₀ S g' ms₁)
    (hABS' : TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g' ms₁)
    (hRes : RcvByteChainReselectAt interpretation r₀ S g' ms₁ τ₁) :
    TR.RecvDecStepAt.NoRatchetPkDispatchAtSt interpretation r₀ S g' ms₁ τ₁ := by
  intro p stateIdx₀ body ptBytes m st₀ c c' t₀ seed k_own msg₀
    _hRun hreach htry ht₀ hparse₀ hver₀ hctr₀ hNotCol hNotRS
    hst₀_get hc_mem hcons₀ hseed_c hk_own hHist hIW hrk_oi hγ_pk hMacBytes _hPeerK _hMyK hDecOk
  have hst₀ := TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms₁
    (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₀_get)
  have hResel : c.ratchetKey.AttackerKnows (runTraceMoves r₀ ms₁) →
      SkippedVarConcl interpretation r₀ S g' ms₁ body ptBytes m st₀ c.ratchetKey seed k_own := by
    intro hrkK
    obtain ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, hseed₁, hk_own₁, hMacBytes₁, hNotCol₁⟩ :=
      hRes body m t₀ msg₀ st₀ c c' seed k_own hHist hIW htry ht₀ hparse₀ hver₀ hNotCol
        hNotRS hst₀ hc_mem hγ_pk hrkK hcons₀ hk_own hMacBytes
    exact rcv_skippedVar_of_rk_eq hEq hSkel hABS' hreach htry ht₁ hparse₁
      hver₁ (hctr₁.trans hctr₀) hNotCol₁ hst₀ hrk₁ hseed₁ hk_own₁ hMacBytes₁ hDecOk
  refine skippedVarConcl_to_salt_form hreach hctr₀ hDecOk ?_
    (fun _ _ _ _ => exists_kdfCk_of_consumeMessageKey hcons₀)
  by_cases hrk₀ : msg₀.ratchetKey = c.ratchetKey
  · exact rcv_skippedVar_of_rk_eq hEq hSkel hABS' hreach htry ht₀ hparse₀ hver₀ hctr₀ hNotCol
      hst₀ hrk₀ (hseed_c hrk₀) hk_own hMacBytes hDecOk
  · have hγ_msg₀ : gamma interpretation S g' msg₀.ratchetKey =
        gamma interpretation S g' c.ratchetKey :=
      (((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1).trans hγ_pk.symm
    by_cases hCaseA' : TR.G1.CaseA' c.ratchetKey
    · rcases hVar : c.ratchetKey.view? DY.X25519.Variant.SubF with _ | _
      · exact absurd (TR.G1.rk_eq_of_noncolliding_caseA' interpretation hEq r₀ S g' ms₁ hHist hIW
          hst₀ hc_mem hCaseA' hVar hparse₀ hver₀ hγ_msg₀ hNotCol) hrk₀
      · exact hResel (rk_attackerKnows_of_rkKnownOrInit_variant hrk_oi hVar)
    · exact hResel (rk_attackerKnows_of_rkKnownOrInit_litJunk hrk_oi
        (TR.G1.junkTR_of_caseB' hCaseA'))

theorem rcv_hfresh_of_cleanBy (interpretation : ExternInterpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    (hc : CleanBy interpretation r₀ S who ok g ms acc) : TRRecvFreshAll r₀ ms :=
  trRecvFreshAll_of_matchedPrefix interpretation hc.matched

theorem rcv_honestSkelUniq_of_matchedPrefix
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms : List Move} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g ms τ) :
    TR.G1.HonestSkelUniq interpretation r S g ms := by
  intro st_s hst_s st₀ hst₀ msg₀ mkSeed _hrk hseed hshape
  have hT : TR.G1.ReachableTrace (runTraceMoves r ms) := hmp.2.1.2.2.1.1
  have hKem32 := TR.G1.Spine.aliceKemLen32_of_matchedPrefix hmp
  exact TR.G1.SkelLocal.seed_eq_of_holes interpretation r S g ms hst_s hst₀ hseed
    (fun d₁ d₂ hP hd₁ _ _ =>
      TR.G1.Spine.hdh_of_spineRk interpretation S g
        (TR.G1.Spine.ikAt_spkAt_false (runTraceMoves r ms))
        (TR.G1.Spine.ekAt_ikAt_false (runTraceMoves r ms))
        (TR.G1.Spine.ekAt_spkAt_false (runTraceMoves r ms))
        (TR.G1.Spine.ekAt_opkAt_false (runTraceMoves r ms))
        (fun _ _ h => TR.G1.Spine.loggedIkmRk_roleHoles h) rfl
        (TR.G1.Spine.spineRk_send_runTrace hst_s)
        (TR.G1.Spine.spineRk_recvSeed_runTrace hst₀ hseed) hshape d₁ d₂ hP hd₁)
    (TR.G1.Spine.kemCanonPeel_of_aliceKemLen32 interpretation S g hT hKem32 _ _) hshape

/-- Discharges `SkippedPkDispatchAtKPure` from `CleanBy`, non-junk skipped-key provenance,
and byte-chain reselection. -/
theorem skipped_pk_dispatch_atK'
    {interpretation : ExternInterpretation} (hext : ExternContractsHoldCli interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} (hc : CleanBy interpretation r S who ok g ms acc)
    (hNJ : RcvSkippedNotJunkSeedProvAt interpretation r S g ms)
    (hRes : RcvByteChainReselectAt interpretation r S g ms acc)
    (hbf : TR.SkippedInstallByteFresh interpretation S g r ms)
    (hAliasB : SkippedFreshAliasExclB interpretation r S g ms acc) :
    SkippedPkDispatchAtKPure interpretation r S g ms acc := by
  intro p stateIdx₀ body ptBytes m st₀ st_prov t₀ pk seed k_own msg₀ rIdx srcIdx skIdx
    htry ht₀ hparse₀ hver₀ hctr₀ hNotCol₀ hNotRS₀ hst₀ hst_prov hik_eq hseed_pk hk_own hk_def
    hlog hHist hIW _hSeedK_var hγ_pk hMacBytes hPeerK hMyK hDecOk
  have hEq : ExternCryptoLawsHold interpretation := hext.1
  have hRun : ModelRun r ms := hc.matched.2.1
  have hreach : (runTraceMoves r ms).Reachable reachability := hRun.2.2.1.1
  have hSkel := rcv_honestSkelUniq_of_matchedPrefix hc.matched
  have hABS' := rcv_abs_of_matchedPrefix hc.matched
  have hγ_msg₀ : gamma interpretation S g msg₀.ratchetKey = gamma interpretation S g pk :=
    (((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1).trans hγ_pk.symm
  have hsnjf : ∀ (st_c : TRState), st_c ∈ availableStates r (runTraceMoves r ms) →
      (∀ msg, msg.version = messageVersion → msg.ratchetKey = pk →
        msg.counter = msg₀.counter → recvSeed st_c msg = some seed) →
      k_own ∈ ownKeys r (runTraceMoves r ms) st_c msg₀ →
      body.drop (body.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own seed).macKey st_c.peerIk st_c.myIk msg₀.wire) →
      st_c.peerIk.AttackerKnows (runTraceMoves r ms) →
      st_c.myIk.AttackerKnows (runTraceMoves r ms) →
      (∀ (c₀ c_ex : RecvChain), recvChainFor st_c.toDRState pk = some (c₀, true) →
        findRecvChain st_c.recv msg₀.ratchetKey = some c_ex → msg₀.ratchetKey ≠ pk →
        ¬TR.G1.JunkTR pk → (∃ x, pk.view? DY.X25519.Variant.SubF = some x) →
        pk.AttackerKnows (runTraceMoves r ms) → ¬seed.AttackerKnows (runTraceMoves r ms) → False) →
      SkippedVarConcl interpretation r S g ms body ptBytes m st_c pk seed k_own := by
    intro st_c hst_c hseed_c hk_c hMac_c hPeer_c hMy_c hAliasLoc
    by_cases hJunk : TR.G1.JunkTR pk
    · exact skippedVar_of_litJunk' hEq hreach htry ht₀ hparse₀ hver₀ hctr₀ hlog hJunk hγ_pk
        hMac_c hPeer_c hMy_c
    have hCaseA' : TR.G1.CaseA' pk :=
      Classical.byContradiction fun hNotA => hJunk (TR.G1.junkTR_of_caseB' hNotA)
    obtain ⟨hrk_oi, hFresh⟩ := hNJ p st₀ st_c m pk seed rIdx srcIdx skIdx hst_c
      (fun msg hv hr hcn => hseed_c msg hv hr (hcn.trans hctr₀.symm)) hlog hγ_pk hJunk
    obtain ⟨c₀, b, c₀', hrcf, hcons⟩ :=
      snjf_recvChainFor_of_recvSeed (hseed_c { msg₀ with ratchetKey := pk } hver₀ rfl rfl)
    change recvChainFor st_c.toDRState pk = some (c₀, b) at hrcf
    change consumeMessageKey c₀ msg₀.counter = some (seed, c₀') at hcons
    by_cases hrk_eq : msg₀.ratchetKey = pk
    · exact rcv_skippedVar_of_rk_eq hEq hSkel hABS' hreach htry ht₀ hparse₀ hver₀ hctr₀ hNotCol₀
        hst_c hrk_eq (hseed_c msg₀ hver₀ hrk_eq rfl) hk_c hMac_c hDecOk
    cases b with
    | false =>
      obtain ⟨hc₀_mem, hc₀_rk⟩ := svk_recvChainFor_false' hrcf; subst hc₀_rk
      cases hVar : c₀.ratchetKey.view? DY.X25519.Variant.SubF with
      | none =>
        exact absurd (TR.G1.rk_eq_of_noncolliding_caseA' interpretation hEq r S g ms hHist hIW
          hst_c hc₀_mem hCaseA' hVar hparse₀ hver₀ hγ_msg₀ hNotCol₀) hrk_eq
      | some _ =>
        have hrkK := rk_attackerKnows_of_rkKnownOrInit_variant hrk_oi hVar
        obtain ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, hseed₁, hk_own₁, hMacBytes₁, hNotCol₁⟩ :=
          hRes body m t₀ msg₀ st_c c₀ c₀' seed k_own hHist hIW htry ht₀ hparse₀ hver₀ hNotCol₀
            hNotRS₀ hst_c hc₀_mem hγ_pk hrkK hcons hk_c hMac_c
        exact rcv_skippedVar_of_rk_eq hEq hSkel hABS' hreach htry ht₁ hparse₁
          hver₁ (hctr₁.trans hctr₀) hNotCol₁ hst_c hrk₁ hseed₁ hk_own₁ hMacBytes₁ hDecOk
    | true =>
      have hcons' : consumeMessageKey c₀ (UInt32.ofBitVec m.counter) = some (seed, c₀') :=
        hctr₀ ▸ hcons
      obtain ⟨st₁_post, c₁, hst₁_post, hc₁, hcpk, hNotLow⟩ := hFresh c₀ hrcf
      cases hVar : pk.view? DY.X25519.Variant.SubF with
      | none =>
        exact absurd ((TR.G1.rk_eq_of_noncolliding_caseA' interpretation hEq r S g ms hHist hIW
          hst₁_post hc₁ (hcpk.symm ▸ hCaseA') (hcpk.symm ▸ hVar) hparse₀ hver₀
          (hcpk ▸ hγ_msg₀) hNotCol₀).trans hcpk) hrk_eq
      | some x =>
        have hrkK := rk_attackerKnows_of_rkKnownOrInit_variant hrk_oi hVar
        cases hfind : findRecvChain st_c.recv msg₀.ratchetKey with
        | some c_ex =>
          by_cases hSeedK : seed.AttackerKnows (runTraceMoves r ms)
          · exact skippedVar_of_seedKnown' hEq htry ht₀ hparse₀ hver₀ hctr₀ hrkK hSeedK hγ_pk
              hMac_c hPeer_c hMy_c
          · exact (hAliasLoc c₀ c_ex hrcf hfind hrk_eq hJunk ⟨x, hVar⟩ hrkK hSeedK).elim
        | none =>
          by_cases hbase : DY.X25519.normalizeX25519Key msg₀.ratchetKey =
              DY.X25519.normalizeX25519Key pk
          · cases hVar₀ : msg₀.ratchetKey.view? DY.X25519.Variant.SubF with
            | some _ =>
              obtain ⟨hseed₀, _, hseed_kdf⟩ :=
                recvSeed_eq_some_of_fresh_sameBase' hver₀ hctr₀ hrcf hcons' hbase hfind
              have hSeedK : seed.AttackerKnows (runTraceMoves r ms) := by
                rcases rcv_g1_authentic_or_seed_known hEq hSkel hABS' hreach htry ht₀ hparse₀
                    hNotCol₀ hst_c hseed₀ hk_c hMac_c hDecOk with
                  hSK | ⟨_, _, _, _, _, _, _, _, ht'_ak, _, _, _, hparse', _, hrk', _, _, hmac', _, _⟩
                · exact hSK
                · rw [hseed_kdf] at hmac' ⊢
                  exact TR.G1.seed_known_of_forgedMac_variant_tr hreach ht'_ak hparse' hmac'
                    (hrk'.symm ▸ hVar₀)
              exact skippedVar_of_seedKnown' hEq htry ht₀ hparse₀ hver₀ hctr₀ hrkK hSeedK hγ_pk
                hMac_c hPeer_c hMy_c
            | none =>
              exact Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarFresh.skippedVar_of_fresh_dhPk
                interpretation hEq r hwf S g ms body ptBytes m
                st_c st₁_post c₁ c₀ c₀' t₀ pk seed k_own msg₀ x hRun hreach htry ht₀ hparse₀
                hver₀ hctr₀ hNotCol₀ hst_c hst₁_post hc₁ hcpk hCaseA' hVar hJunk hrk_eq hrcf hcons'
                hk_c hHist hIW hrkK hγ_pk hMac_c hPeer_c hMy_c hDecOk hbase hVar₀
          · exact (Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarLit.false_of_skippedVar_diffBase
              interpretation hEq r S g ms body m
              st₁_post c₁ t₀ pk msg₀ ht₀ hparse₀ hver₀ htry hNotCol₀ hst₁_post hc₁ hcpk hCaseA'
              hrk_eq hHist hIW hγ_pk hbase hNotLow).elim
  have hst₀_at := TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₀
  have hst₀_avail := TR.G1.mem_availableStates_of_trStateStoredAt r ms hst₀_at
  have hik₀ := ikShapeTR_of_trStateStoredAt hRun hst₀_at
  obtain ⟨_, _, hProvMB⟩ := provEvTR_reachable hreach (st₀.sessionInfo p) pk
    (UInt32.ofBitVec m.counter) seed rIdx srcIdx skIdx hlog
  refine skippedVarConcl_to_salt_form hreach hctr₀ hDecOk ?_
    (fun msg₁ hver₁ hrk₁ hctr₁ =>
      exists_kdfCk_of_recvSeed (hseed_pk msg₁ hver₁ hrk₁ (hctr₁.trans hctr₀.symm)))
  rcases hProvMB with
    ⟨p₀, st₀_src, c₀, fresh, c₀', hst₀_src_at, hsinfo_src, hrc₀, hcons₀⟩ |
    ⟨p₀, st₀_src, c_src, hst₀_src_at, hsinfo_src, hinit_false, hc_src, hc_src_rk,
      hc_src_rIdx, hlt⟩
  · have hst₀_src_avail := TR.G1.mem_availableStates_of_trStateStoredAt r ms hst₀_src_at
    have hik_src := ikShapeTR_of_trStateStoredAt hRun hst₀_src_at
    obtain ⟨hIkEq, _, _⟩ := ik_eq_and_known_of_ikShapeTR r (runTraceMoves r ms)
      hwf hik_src hik₀ hsinfo_src
    have hpeer : st₀_src.peerIk = st_prov.peerIk := hIkEq.1.trans hik_eq.1.symm
    have hmy : st₀_src.myIk = st_prov.myIk := hIkEq.2.1.trans hik_eq.2.symm
    have hseed_src : ∀ msg, msg.version = messageVersion → msg.ratchetKey = pk →
        msg.counter = msg₀.counter → recvSeed st₀_src msg = some seed := fun msg hv hr hc => by
      unfold recvSeed; simp only [hv, ↓reduceIte, hr, hrc₀, hc.trans hctr₀, hcons₀, Option.map]
    have hk_src : k_own ∈ ownKeys r (runTraceMoves r ms) st₀_src msg₀ := by
      subst hk_def; unfold ownKeys
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hst₀_avail, hIkEq.2.2 ▸ beq_self_eq_true _⟩)
    exact snjf_skippedVarConcl_congr_ik hpeer hmy <|
      hsnjf st₀_src hst₀_src_avail hseed_src hk_src (by rw [hpeer, hmy]; exact hMacBytes)
        (hpeer ▸ hPeerK) (hmy ▸ hMyK) (fun c₁ c_ex hrcf hfind _ _ _ _ _ =>
          hbf (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed rIdx srcIdx skIdx
            p₀ st₀_src c₁ hlog hst₀_src_at hrcf c_ex (List.mem_of_find?_eq_some hfind)
            (by rw [beq_iff_eq.mp (List.find?_some (p := fun c : RecvChain => c.ratchetKey == msg₀.ratchetKey) hfind)]
                exact hγ_msg₀))
  · exact hsnjf st_prov hst_prov hseed_pk hk_own hMacBytes hPeerK hMyK
      (fun c₁ c_ex hrcf hfind hrk_ne hJunk hVar hrkK hSeedNK =>
        hAliasB p stateIdx₀ body m st₀ st_prov t₀ pk seed k_own msg₀ rIdx srcIdx skIdx c₁ c_ex
          htry ht₀ hparse₀ hver₀ hctr₀ hNotCol₀ hst₀ hst_prov hik_eq hseed_pk hk_def hlog hγ_pk
          hMacBytes hrcf hfind hrk_ne hJunk hVar hrkK hSeedNK
          ⟨p₀, st₀_src, c_src, hst₀_src_at, hsinfo_src, hinit_false, hc_src, hc_src_rk,
            hc_src_rIdx, hlt⟩)

/-! ## Shared Branch Unpacking & Three-Branch Witness Cores -/

/-- Transfers receiver-chain well-formedness and ratchet-key nodup across `normPending`. -/
theorem slotG2_unpack_chains {rec₀ : RecordRec} {sess : Session HwBytes}
    (hnorm_eq : normPending rec₀ = normPending (RecvDecStep.sessionToRecordRecPending sess))
    (hnd₀ : RecordChainsWF3 rec₀) :
    rec₀.current.receiverChains = (sessionToRecordRec sess).current.receiverChains ∧
    RecordChainsWF3 (sessionToRecordRec sess) ∧
    (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup := by
  have hrc_rec₀ : rec₀.current.receiverChains = (sessionToRecordRec sess).current.receiverChains :=
    congrArg (fun r => r.current.receiverChains) hnorm_eq
  have hnd₀_sess : RecordChainsWF3 (sessionToRecordRec sess) :=
    ⟨hrc_rec₀ ▸ hnd₀.1, hrc_rec₀ ▸ hnd₀.2.1, hrc_rec₀ ▸ hnd₀.2.2⟩
  have hnodup_rc : (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup := by
    have hmap : (sessionToRecordRec sess).current.receiverChains.map ChainRec.senderRatchetKey =
        (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).map PublicKey.serialize := by
      dsimp only [sessionToRecordRec, sessionToSessionRec]; rw [List.map_map, List.map_map]; rfl
    exact List.Nodup.of_map PublicKey.serialize (hmap ▸ hnd₀_sess.1)
  exact ⟨hrc_rec₀, hnd₀_sess, hnodup_rc⟩

private theorem slotG2_msg_ctr_ver {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₁ : List Move} {body : HwBytes} {t : DY.Bytes}
    {msg₀ : TRSignalMsg} {m : SignalMessage}
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t = some msg₀)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hver_m : m.messageVersion.toNat = 4) :
    msg₀.counter = UInt32.ofBitVec m.counter ∧ msg₀.version = messageVersion := by
  have hp := (ht.2.2.2 msg₀ hparse₀).2.2.2 m htry
  exact ⟨UInt32.ext hp.2.2.2.1, UInt8.ext (hp.2.2.2.2.trans hver_m)⟩

private theorem slotG2_ik_knows {r₀ : ProtocolSetup} {ms₁ : List Move} {st₀ : TRState}
    (hwf : ProtocolSetupWF r₀) (hst₀_rci : TrStateRkCkIk r₀ st₀) :
    st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      st₀.myIk.AttackerKnows (runTraceMoves r₀ ms₁) := by
  have hik : ∀ i, (i = 0 ∨ i = 2) →
      (serializedIk (setupPublic r₀ i)).AttackerKnows (runTraceMoves r₀ ms₁) := fun i hi =>
    Concat.attacker_knows_concat _ _ _ (Literal.attacker_knows_literalToBytes _ _)
      (knows_setupPublic r₀ hwf.1 ms₁ i hi)
  exact ⟨hst₀_rci.peerIk.elim (· ▸ hik 0 (Or.inl rfl)) (· ▸ hik 2 (Or.inr rfl)),
    hst₀_rci.myIk.elim (· ▸ hik 0 (Or.inl rfl)) (· ▸ hik 2 (Or.inr rfl))⟩

private theorem slotG2_ownKey_mem {r₀ : ProtocolSetup} {tr : ExecTrace}
    {st₀ : TRState} {msg₀ : TRSignalMsg} (hst_avail : st₀ ∈ availableStates r₀ tr) :
    (({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) ∈
      ownKeys r₀ tr st₀ msg₀ :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨hst_avail, beq_self_eq_true _⟩)

private theorem slotG2_skipped_provB_dispatch_at {interpretation : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ₁ : List MachineEvent}
    (p p_src : Participant) (body ptBytes : HwBytes) (m : SignalMessage) (st₀ st_src : TRState)
    (c₀ : RecvChain) (t₀ pk seed k_own : DY.Bytes) (msg₀ : TRSignalMsg)
    (rIdx srcIdx skIdx : Nat)
    (hmp : MatchedPrefix interpretation r S who g ms τ₁)
    (hat : RecvAtFacts interpretation r S g ms)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r S g ms body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hNotCol : ¬RecvCollision interpretation r S g ms t₀)
    (_hst_src_at : TR.G1.TRStateStoredAt p_src st_src srcIdx (runTraceMoves r ms))
    (hst_src : st_src ∈ availableStates r (runTraceMoves r ms))
    (hsinfo_eq : st_src.sessionInfo p_src = st₀.sessionInfo p) (_hinit : st_src.initiator = false)
    (hc₀_mem : c₀ ∈ st_src.recv) (hc₀_rk : c₀.ratchetKey = pk) (_hc₀_rIdx : c₀.rIdx = rIdx)
    (_hlt : msg₀.counter < c₀.index)
    (hk_own : k_own ∈ ownKeys r (runTraceMoves r ms) st_src msg₀)
    (hlog : (runTraceMoves r ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter)
        seed rIdx srcIdx) skIdx)
    (hIW : TR.G1.InstallWitnessTR r (runTraceMoves r ms))
    (hγ_pk : gamma interpretation S g pk = m.senderRatchetKey.bytes.toList)
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_src.peerIk st_src.myIk msg₀.wire))
    (hPeerK : st_src.peerIk.AttackerKnows (runTraceMoves r ms))
    (hMyK : st_src.myIk.AttackerKnows (runTraceMoves r ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes) :
    SaltFormConcl interpretation r S g ms body ptBytes m st_src pk seed k_own msg₀.counter := by
  have hreach : (runTraceMoves r ms).Reachable reachability := hmp.2.1.2.2.1.1
  have hKem32 := TR.G1.Spine.aliceKemLen32_of_matchedPrefix hmp
  have hIk : TR.G1.AvailableIkShapeId r ms := TR.G1.Ik.availableIkShapeId_all r ms
  have hNotLow : DY.X25519.isLowOrderKey ((gamma interpretation S g pk).map BitVec.toNat) = false := by
    rw [← hc₀_rk]; exact hat.notLow st_src hst_src c₀ hc₀_mem
  have hrkK := pk_attackerKnows_of_skippedKeyStored hreach hlog
  have hγ_msg₀ : gamma interpretation S g msg₀.ratchetKey = gamma interpretation S g pk :=
    (((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1).trans hγ_pk.symm
  have hlog_src : (runTraceMoves r ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st_src.sessionInfo p_src) pk msg₀.counter
        seed rIdx srcIdx) skIdx := by
    rw [hsinfo_eq, hctr₀]; exact hlog
  have hfind_src : (TripleRatchet.findRecvChain st_src.toDRState.recv pk).isSome = true :=
    List.find?_isSome.mpr ⟨c₀, hc₀_mem, beq_iff_eq.mpr hc₀_rk⟩
  refine skippedVarConcl_to_salt_form hreach hctr₀ hDecOk ?_
    (fun _ _ _ _ => exists_kdfCk_of_skippedKeyStored hreach hlog)
  by_cases hJunk : TR.G1.JunkTR pk
  · exact skippedVar_of_litJunk' hEq hreach htry ht₀ hparse₀ hver₀ hctr₀ hlog hJunk hγ_pk
      hMacBytes hPeerK hMyK
  have hCaseA' : TR.G1.CaseA' pk :=
    Classical.byContradiction fun hNotA => hJunk (TR.G1.junkTR_of_caseB' hNotA)
  by_cases hrk_eq : msg₀.ratchetKey = pk
  · have hlog_rk : (runTraceMoves r ms).EventLoggedAt
        (TREvent.SkippedKeyStored (st_src.sessionInfo p_src) msg₀.ratchetKey msg₀.counter
          seed rIdx srcIdx) skIdx := hrk_eq.symm ▸ hlog_src
    exact ⟨t₀, msg₀, ht₀, hparse₀, hver₀, hrk_eq, hctr₀, hMacBytes,
      recv_mac_authentic_or_seed_known_skipped_stage1 interpretation hEq r S g ms body ptBytes m
        p_src st_src t₀ seed k_own msg₀ rIdx srcIdx skIdx hIk hreach hKem32 htry ht₀ hparse₀
        hver₀ hNotCol hst_src (hrk_eq.symm ▸ hfind_src) hlog_rk hk_own hMacBytes hDecOk⟩
  · cases hVar : pk.view? DY.X25519.Variant.SubF with
    | none =>
      exact absurd ((TR.G1.rk_eq_of_noncolliding_caseA' interpretation hEq r S g ms hat.hist hIW
        hst_src hc₀_mem (hc₀_rk.symm ▸ hCaseA') (hc₀_rk.symm ▸ hVar) hparse₀ hver₀
        (hc₀_rk.symm ▸ hγ_msg₀) hNotCol).trans hc₀_rk) hrk_eq
    | some x =>
      by_cases hbase : DY.X25519.normalizeX25519Key msg₀.ratchetKey =
          DY.X25519.normalizeX25519Key pk
      · cases hVar₀ : msg₀.ratchetKey.view? DY.X25519.Variant.SubF with
        | none =>
          exact absurd (⟨hc₀_rk.symm ▸ hbase, hVar₀⟩ :
              DY.X25519.normalizeX25519Key msg₀.ratchetKey =
                DY.X25519.normalizeX25519Key c₀.ratchetKey ∧
              msg₀.ratchetKey.view? DY.X25519.Variant.SubF = none) fun hPB =>
            RecvPrekeyProm.HxplG2W.false_of_noRatchet_sameBase_dhPk_pkd interpretation hEq r S g ms
              body m st_src c₀ t₀ msg₀ x htry ht₀ hparse₀ hNotCol hst_src hc₀_mem
              (hc₀_rk.symm ▸ hCaseA') (hc₀_rk.symm ▸ hVar) (hc₀_rk.symm ▸ hrk_eq)
              (hc₀_rk.symm ▸ hγ_pk) hPB.1 hPB.2
        | some y =>
          have hSeedK := slotG2_seed_known_of_provB_variant_stage1 interpretation r S g ms body t₀
            msg₀ p_src st_src pk seed k_own rIdx srcIdx skIdx y hreach hKem32 ht₀ hparse₀ hver₀
            hNotCol hst_src hfind_src hlog_src hγ_msg₀.symm hk_own hMacBytes hVar₀
          exact skippedVar_of_seedKnown' hEq htry ht₀ hparse₀ hver₀ hctr₀ hrkK hSeedK hγ_pk
            hMacBytes hPeerK hMyK
      · exact (Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarLit.false_of_skippedVar_diffBase
          interpretation hEq r S g ms body m st_src c₀ t₀ pk msg₀ ht₀ hparse₀ hver₀ htry hNotCol
          hst_src hc₀_mem hc₀_rk hCaseA' hrk_eq hat.hist hIW hγ_pk hbase hNotLow).elim

/-- Shared skipped-key branch witness core for Whisper and Promote receives. -/
theorem slotG2_skipped_witness_core
    {interpretation : ExternInterpretation} (hExt : ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀)
    {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {who : List Participant} {g : Ghost} {ms₁ : List Move} {acc : List MachineEvent}
    {p : Participant} {stateIdx₀ : Nat} {rec body pt : HwBytes} {rec₀ : RecordRec} {st₀ : TRState}
    {g_rw : RecvWireGhost} {t : DY.Bytes} {m : SignalMessage} {remIk : IdentityKey}
    {addr : Option HwBytes} {mkGen : MessageKeyGenerator} {r_take : RatchetState}
    {newPqrState : HwBytes} {pqrKey : HKDF.Salt}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ acc)
    (hfit : SrHonestVer.SendsFit acc)
    (hat : RecvAtFacts interpretation r₀ S g ms₁)
    (hPkDSk : SkippedPkDispatchAtKPure interpretation r₀ S g ms₁ acc)
    (hrecBytes₀ : rec = recordBytes rec₀)
    (hst₀ : ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀)
    (hrel₀ : StateRel interpretation S g st₀ rec₀)
    (hrel₀_sess : StateRel interpretation S g st₀ (sessionToRecordRec g_rw.sess))
    (hks₀ : TRKeyShape interpretation S g st₀)
    (hsk_pre₀_sess : ∀ c ∈ (sessionToRecordRec g_rw.sess).current.receiverChains,
      ∀ k ∈ c.messageKeys, ∃ pk rIdx srcIdx skIdx seed,
        (runTraceMoves r₀ ms₁).EventLoggedAt
          (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec k.1)
            seed rIdx srcIdx) skIdx ∧
        (!skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx) = true ∧
        (!receiverKeyUsedB (runTraceMoves r₀ ms₁) (st₀.sessionInfo p) seed
          (UInt32.ofBitVec k.1) rIdx) = true ∧
        gamma interpretation S g seed = k.2 ∧
        c.senderRatchetKey = serializedKey (gamma interpretation S g pk) ∧
        (findRecvChain st₀.toDRState.recv pk).isSome = true)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (hpq_sess : g_rw.sess.state.pqRatchetState = gamma interpretation S g st₀.spqr)
    (hpq : PqFromHonest (sentBodies acc) body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hver_m : m.messageVersion.toNat = 4)
    (hnocol : ¬ RecvCollision interpretation r₀ S g ms₁ t)
    (hnors : ¬ ReselectCollision interpretation r₀ S g ms₁ t)
    (hRem : g_rw.sess.state.remoteIdentity = some remIk)
    (hTake : Mut.exec (RatchetState.takeSkippedKey m.senderRatchetKey m.counter)
      (ratchetStateOf g_rw.sess.state) = (.ok (some mkGen), r_take))
    (hMac : m.verifyMacWithAddresses (cryptoOf' interpretation).F addr remIk
      g_rw.sess.state.localIdentity (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey =
      true)
    (hDec : (Proofs.libsignal.SR.interpW interpretation).dec
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some pt)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    ∃ (rIdx srcIdx skIdx : Nat) (seed t_m : DY.Bytes) (msg' : TRSignalMsg)
      (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t_m ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      t_m.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t_m = some msg' ∧ msg'.version = messageVersion ∧
      ((runTraceMoves r₀ ms₁).at? skIdx : Option RecvDec.TREntry) =
        some ⟨TREvent.SkippedKeyStored (st₀.sessionInfo p) msg'.ratchetKey msg'.counter
          seed rIdx srcIdx⟩ ∧
      skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx = false ∧
      Spqr.spqrRecv st₀.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t_m = body ∧ gamma interpretation S g ptTerm = pt ∧
      (findRecvChain st₀.toDRState.recv msg'.ratchetKey).isSome = true := by
  have hmp_nil : MatchedPrefix interpretation r₀ S who g ms₁ (acc ++ []) := by simpa using hmp
  have hfit_nil : SrHonestVer.SendsFit (acc ++ []) := by simpa using hfit
  have hpq_nil : PqFromHonest (sentBodies (acc ++ [])) body := by simpa using hpq
  have hreach := hmp.2.1.2.2.1.1
  have hIW := installWitnessTR_of_reachable r₀ ms₁ hreach
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht.2.2.1
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsk_at, hunused, _, hseed_gam, hlink, hfind_pk⟩ :=
    extract_skippedKeyStored_of_takeSkippedKey_g1 interpretation r₀ S g ms₁ rfl hsk_pre₀_sess hTake
  have hγ_pk : gamma interpretation S g pk = m.senderRatchetKey.bytes.toList := (List.cons.inj hlink).2
  obtain ⟨hctr₀, hver₀⟩ := slotG2_msg_ctr_ver ht hparse₀ htry hver_m
  have hSeedK_var : TR.G1.JunkTR pk → ∀ x, pk.view? DY.X25519.Variant.SubF = some x →
      seed.AttackerKnows (runTraceMoves r₀ ms₁) :=
    fun hJunk _ _ => (TR.G1.skippedSeedKnownTR_of_litJunk hreach hlog hJunk).2
  have hk_own_gam_g := (spqrRecv_step_gamma_state_and_key interpretation hExt.1 r₀ S hS g ms₁ body
    st₀ g_rw t msg₀ m newPqrState pqrKey hpq_sess ht hparse₀ htry hrecv_spqr).2
  have hmkGen_eq : mkGen = ⟨gamma interpretation S g seed, m.counter⟩ := by
    obtain ⟨_, _, _, _, _, _, _, _, hmk_ctr, _, _, _⟩ := takeSkippedKey_ok_some_inv hTake
    rcases mkGen with ⟨sd, ct⟩; dsimp only at hseed_gam hmk_ctr; subst hseed_gam hmk_ctr; rfl
  obtain ⟨st_prov, k_own', hst_prov, hIkEq, hk_own_eq, hk_own', hPeerK, hMyK, hProvMB⟩ :
      ∃ (st_prov : TRState) (k_own : DY.Bytes),
        st_prov ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
        (st_prov.peerIk = st₀.peerIk ∧ st_prov.myIk = st₀.myIk) ∧
        k_own = ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∧
        k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st_prov msg₀ ∧
        st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) ∧
        st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁) ∧
        ((∀ msg, msg.version = messageVersion → msg.ratchetKey = pk →
            msg.counter = msg₀.counter → recvSeed st_prov msg = some seed) ∨
         (∃ (p_src : Participant) (c₀ : RecvChain),
            TR.G1.TRStateStoredAt p_src st_prov srcIdx (runTraceMoves r₀ ms₁) ∧
            st_prov.sessionInfo p_src = st₀.sessionInfo p ∧ st_prov.initiator = false ∧
            c₀ ∈ st_prov.recv ∧ c₀.ratchetKey = pk ∧ c₀.rIdx = rIdx ∧ msg₀.counter < c₀.index)) :=
    (provEvTR_st_prov_or_bobStart r₀ hwf ms₁ p st₀ stateIdx₀ m msg₀ pk seed rIdx srcIdx skIdx
        hmp.2.1 hst₀ hlog hctr₀).elim
      (fun ⟨st_p, k, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨st_p, k, h1, h2, h4, h5, h6, h7, Or.inl h3⟩)
      (fun ⟨ps, st_s, c₀, k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
        ⟨st_s, k, h2, h3, h10, h11, h12, h13, Or.inr ⟨ps, c₀, h1, h4, h5, h6, h7, h8, h9⟩⟩)
  have hDecOk := TR.PureRecvEval.decOk_of_interpW (hk_own_eq ▸ hk_own_gam_g) hmkGen_eq hDec
  have hMacBytes := TR.PureRecvEval.macBytes_of_stateRel hrel₀_sess hks₀ hIkEq hRem ht hparse₀
    htry (hk_own_eq ▸ hk_own_gam_g) hmkGen_eq hMac
  obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hver₁, hrk₁, hctr₁, hMacBytes₁, hDisj⟩ := hProvMB.elim
    (fun hseed_pk => hPkDSk p stateIdx₀ body pt m st₀ st_prov t pk seed k_own' msg₀ rIdx
      srcIdx skIdx htry ht hparse₀ hver₀ hctr₀ hnocol hnors hst₀ hst_prov hIkEq hseed_pk hk_own'
      hk_own_eq hlog hat.hist hIW hSeedK_var hγ_pk hMacBytes hPeerK hMyK hDecOk)
    (fun ⟨p_src, c₀, hst_at, hsinfo_eq, hinit_f, hc₀, hc₀_rk, hc₀_rIdx, hlt⟩ =>
      slotG2_skipped_provB_dispatch_at hExt.1 p p_src body pt m st₀ st_prov
        c₀ t pk seed k_own' msg₀ rIdx srcIdx skIdx hmp_nil hat htry ht hparse₀ hver₀ hctr₀
        hnocol hst_at hst_prov hsinfo_eq hinit_f hc₀ hc₀_rk hc₀_rIdx hlt hk_own' hlog
        hIW hγ_pk hMacBytes hPeerK hMyK hDecOk)
  obtain ⟨t_m, msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx, ht_m_rep, hpqSalt_kn, ht_m_kn,
      hparse', hver', hrk', hctr'_msg₁, hspqr_step, _, hmac', hdec', ht_m_gam, hpt_gam⟩ :=
    decryptWitness_of_g1_disj_at hExt.1 hS hmp_nil hfit_nil rfl hrecBytes₀ hrel₀ rfl hst₀ hcanon_q
      hpq_nil htry ht₁_rep hparse₁ hver₁ hrk₁ hIkEq hMacBytes₁ hPeerK hMyK hDecOk hrecv_spqr hDisj
  have hsk_at' : ((runTraceMoves r₀ ms₁).at? skIdx : Option RecvDec.TREntry) =
      some ⟨TREvent.SkippedKeyStored (st₀.sessionInfo p) msg'.ratchetKey msg'.counter
        seed rIdx srcIdx⟩ := by
    rw [hrk', hctr'_msg₁.trans (hctr₁.trans hctr₀)]; exact hsk_at
  exact ⟨rIdx, srcIdx, skIdx, seed, t_m, msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx,
    ht_m_rep, hpqSalt_kn, ht_m_kn, hparse', hver', hsk_at', hunused, hspqr_step, hmac', hdec',
    ht_m_gam, hpt_gam, hrk' ▸ hfind_pk⟩

/-- Shared existing-chain (no-ratchet) branch witness core for Whisper and Promote receives. -/
theorem slotG2_noRatchet_witness_core
    {interpretation : ExternInterpretation} (hExt : ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀)
    {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {who : List Participant} {g : Ghost} {ms₁ : List Move} {acc : List MachineEvent}
    {p : Participant} {stateIdx₀ : Nat} {rec body pt : HwBytes} {rec₀ : RecordRec} {st₀ : TRState}
    {g_rw : RecvWireGhost} {t : DY.Bytes} {m : SignalMessage} {remIk : IdentityKey}
    {addr : Option HwBytes} {ck ck_adv ck_next : ChainKey} {r_adv r2 : RatchetState}
    {mkGen : MessageKeyGenerator} {newPqrState : HwBytes} {pqrKey : HKDF.Salt}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ acc)
    (hfit : SrHonestVer.SendsFit acc)
    (hat : RecvAtFacts interpretation r₀ S g ms₁)
    (hPkDNR : NoRatchetPkDispatchAtSt interpretation r₀ S g ms₁ acc)
    (hrecBytes₀ : rec = recordBytes rec₀)
    (hst₀ : ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀)
    (hrel₀ : StateRel interpretation S g st₀ rec₀)
    (hrel₀_sess : StateRel interpretation S g st₀ (sessionToRecordRec g_rw.sess))
    (hks₀ : TRKeyShape interpretation S g st₀)
    (hnd₀_sess : RecordChainsWF3 (sessionToRecordRec g_rw.sess))
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (hpq_sess : g_rw.sess.state.pqRatchetState = gamma interpretation S g st₀.spqr)
    (hpq : PqFromHonest (sentBodies acc) body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hver_m : m.messageVersion.toNat = 4)
    (hnocol : ¬ RecvCollision interpretation r₀ S g ms₁ t)
    (hnors : ¬ ReselectCollision interpretation r₀ S g ms₁ t)
    (hRem : g_rw.sess.state.remoteIdentity = some remIk)
    (hFind : (ratchetStateOf g_rw.sess.state).findReceiverChainKey m.senderRatchetKey = .ok (some ck))
    (hNotLt : ¬ (m.counter < ck.index))
    (hJump : (m.counter - ck.index).toNat ≤ (ratchetStateOf g_rw.sess.state).maxForwardJumps)
    (hAdv : Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey
      m.counter (m.counter - ck.index).toNat ck) (ratchetStateOf g_rw.sess.state) = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv = (.ok (), r2))
    (hMkGen : mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F)
    (hMac : m.verifyMacWithAddresses (cryptoOf' interpretation).F addr remIk
      g_rw.sess.state.localIdentity (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey =
      true)
    (hDec : (Proofs.libsignal.SR.interpW interpretation).dec
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some pt)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    ∃ (c c' : RecvChain) (seed t_m : DY.Bytes) (msg' : TRSignalMsg)
      (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t_m ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      t_m.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t_m = some msg' ∧ msg'.version = messageVersion ∧
      findRecvChain st₀.recv msg'.ratchetKey = some c ∧
      consumeMessageKey c msg'.counter = some (seed, c') ∧
      Spqr.spqrRecv st₀.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t_m = body ∧ gamma interpretation S g ptTerm = pt := by
  have hmp_nil : MatchedPrefix interpretation r₀ S who g ms₁ (acc ++ []) := by simpa using hmp
  have hfit_nil : SrHonestVer.SendsFit (acc ++ []) := by simpa using hfit
  have hpq_nil : PqFromHonest (sentBodies (acc ++ [])) body := by simpa using hpq
  have hIW := installWitnessTR_of_reachable r₀ ms₁ hmp.2.1.2.2.1.1
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht.2.2.1
  have hst₀_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ ms₁
    (at?_eq_some_of_getLocalState_some hst₀)
  let k_own : DY.Bytes :=
    ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  have hk_own_gam_g := (spqrRecv_step_gamma_state_and_key interpretation hExt.1 r₀ S hS g ms₁ body
    st₀ g_rw t msg₀ m newPqrState pqrKey hpq_sess ht hparse₀ htry hrecv_spqr).2
  have hst₀_rci := trStateRkCkIk_of_getLocalState hmp.2.1 hst₀
  obtain ⟨_, _, c, _, seed, c', _, hc0, hfind₀, _, htheir, _, _, hcons₀_bv, hSeedEq, hCntEq,
      _, _, _, _, _⟩ :=
    stateRel_and_consumeMessageKey_of_existing_tr interpretation S g hrel₀_sess
      (nodup_ratchetKey_of_stateRel_tr hrel₀_sess hnd₀_sess.1)
      (hst₀_rci.recv_ck_len interpretation S g hwf hmp.1)
      (gamma_litOf interpretation S g newPqrState) hFind hNotLt hJump hAdv hNext hSet
  have hc_mem : c ∈ st₀.recv := List.mem_of_getElem? hc0
  obtain ⟨hctr₀, hver₀⟩ := slotG2_msg_ctr_ver ht hparse₀ htry hver_m
  have hcons₀ : consumeMessageKey c msg₀.counter = some (seed, c') := hctr₀ ▸ hcons₀_bv
  have hγ_c_rk : gamma interpretation S g c.ratchetKey = m.senderRatchetKey.bytes.toList := by
    rw [htheir]; simp [vec32, hat.lens st₀ hst₀_avail c hc_mem]
  have hrk_oi : RkKnownOrInit (runTraceMoves r₀ ms₁) c.ratchetKey :=
    (storedRkKnown_of_modelRun hmp.2.1 st₀ hst₀_avail).ratchetKey hc_mem
  have hseed_c : msg₀.ratchetKey = c.ratchetKey → recvSeed st₀ msg₀ = some seed := fun hrk₀ => by
    unfold recvSeed; simp only [hver₀, ↓reduceIte, recvChainFor, hrk₀, hfind₀]
    change Option.map Prod.fst (consumeMessageKey c msg₀.counter) = some seed; rw [hcons₀]; rfl
  have hmkGen_eq := TR.PureRecvEval.mkGen_eq_of_chainKey hMkGen hSeedEq hCntEq
  have hDecOk := TR.PureRecvEval.decOk_of_interpW hk_own_gam_g hmkGen_eq hDec
  have hMacBytes := TR.PureRecvEval.macBytes_of_stateRel hrel₀_sess hks₀ ⟨rfl, rfl⟩ hRem ht
    hparse₀ htry hk_own_gam_g hmkGen_eq hMac
  obtain ⟨hPeerK, hMyK⟩ := slotG2_ik_knows (ms₁ := ms₁) hwf hst₀_rci
  obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hver₁, hrk₁, hctr₁, hMacBytes₁, hDisj⟩ :=
    hPkDNR p stateIdx₀ body pt m st₀ c c' t seed k_own msg₀ hmp.2.1 hmp.2.1.2.2.1.1 htry ht
      hparse₀ hver₀ hctr₀ hnocol hnors hst₀ hc_mem hcons₀ hseed_c (slotG2_ownKey_mem hst₀_avail)
      hat.hist hIW hrk_oi hγ_c_rk hMacBytes hPeerK hMyK hDecOk
  obtain ⟨t_m, msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx,
      ht_m_rep, hpqSalt_kn, ht_m_kn, hparse', hver', hrk', hctr',
      hspqr_step, _, hmac', hdec', ht_m_gam, hpt_gam⟩ :=
    decryptWitness_of_g1_disj_at hExt.1 hS hmp_nil hfit_nil rfl hrecBytes₀ hrel₀ rfl hst₀ hcanon_q
      hpq_nil htry ht₁_rep hparse₁ hver₁ hrk₁ ⟨rfl, rfl⟩ hMacBytes₁ hPeerK hMyK hDecOk hrecv_spqr hDisj
  exact ⟨c, c', seed, t_m, msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx,
    ht_m_rep, hpqSalt_kn, ht_m_kn, hparse', hver', hrk' ▸ hfind₀, (hctr'.trans hctr₁) ▸ hcons₀,
    hspqr_step, hmac', hdec', ht_m_gam, hpt_gam⟩

/-- Shared DH-ratchet branch witness core for Whisper and Promote receives. -/
theorem slotG2_ratchetDH_witness_core
    {interpretation : ExternInterpretation} (hExt : ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀)
    {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {who : List Participant} {ok : Nat → Bool} {slots : PureTRSlots}
    {rmap : Participant → Option HwBytes} {g : Ghost} {ms₁ : List Move} {acc : List MachineEvent}
    {p : Participant} {stateIdx₀ : Nat} {rec body pt rngBytes : HwBytes} {rec₀ : RecordRec}
    {st₀ : TRState} {g_rw : RecvWireGhost} {t : DY.Bytes} {m : SignalMessage}
    {remIk : IdentityKey} {addr : Option HwBytes} {ck ck_adv ck_next : ChainKey}
    {r1 r_adv r2 : RatchetState} {mkGen : MessageKeyGenerator}
    {newPqrState : HwBytes} {pqrKey : HKDF.Salt}
    (hEx : ExplainsMoves interpretation r₀ S who ok g ms₁ acc)
    (hfit : SrHonestVer.SendsFit acc)
    (_hrsi : PureTRRecordStateInv interpretation r₀ S slots g ms₁ rmap)
    (hABS' : G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms₁)
    (hrecBytes₀ : rec = recordBytes rec₀)
    (hst₀ : ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀)
    (hrel₀ : StateRel interpretation S g st₀ rec₀)
    (hrel₀_sess : StateRel interpretation S g st₀ (sessionToRecordRec g_rw.sess))
    (hks₀ : TRKeyShape interpretation S g st₀)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (hpq : PqFromHonest (sentBodies acc) body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hver_m : m.messageVersion.toNat = 4)
    (hnocol : ¬ RecvCollision interpretation r₀ S g ms₁ t)
    (hrng_len : rngBytes.length = 32)
    (hRem : g_rw.sess.state.remoteIdentity = some remIk)
    (hFind : (ratchetStateOf g_rw.sess.state).findReceiverChainKey m.senderRatchetKey = .ok none)
    (hDh : Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) m.senderRatchetKey
      (purePinCoins (some rngBytes))) (ratchetStateOf g_rw.sess.state) = (.ok ck, r1))
    (hNotLt : ¬ (m.counter < ck.index))
    (hJump : (m.counter - ck.index).toNat ≤ r1.maxForwardJumps)
    (hAdv : Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey
      m.counter (m.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv = (.ok (), r2))
    (hMkGen : mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F)
    (hMac : m.verifyMacWithAddresses (cryptoOf' interpretation).F addr remIk
      g_rw.sess.state.localIdentity (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey =
      true)
    (hDec : (Proofs.libsignal.SR.interpW interpretation).dec
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some pt)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    let ts := (runTraceMoves r₀ ms₁).length + 2
    let g' : Ghost := { g with σ := updateFreshAt g.σ ts 32 rngBytes }
    ∃ (t_m : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm spqr' key : DY.Bytes)
      (spqrMsgIdx : UInt32) (seed_c : DY.Bytes) (c'_c : RecvChain),
      MatchedPrefix interpretation r₀ S who g' ms₁ acc ∧
      t_m ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧
      t_m ∈ recvRepresentations interpretation r₀ S g' ms₁ body ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      t_m.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t_m = some msg' ∧ msg'.version = messageVersion ∧
      findRecvChain st₀.recv msg'.ratchetKey = none ∧
      x25519LowOrder msg'.ratchetKey = false ∧
      consumeMessageKey (trDhRatchetState st₀ msg'.ratchetKey ts).2 msg'.counter =
        some (seed_c, c'_c) ∧
      Spqr.spqrRecv (trDhRatchetState st₀ msg'.ratchetKey ts).1.spqr msg'.pqRatchet spqrMsgIdx =
        some (spqr', key) ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed_c).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed_c).cipherKey (trMsgKeys pqSalt seed_c).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g' t_m = body ∧
      gamma interpretation S g' (randTerm ts 32) = rngBytes ∧
      gamma interpretation S g' ptTerm = pt := by
  have hceh := hExt.1
  have hmp_nil : MatchedPrefix interpretation r₀ S who g ms₁ (acc ++ []) := by simpa using hEx.1
  have hfit_nil : SrHonestVer.SendsFit (acc ++ []) := by simpa using hfit
  have hpq_nil : PqFromHonest (sentBodies (acc ++ [])) body := by simpa using hpq
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht.2.2.1
  have hst₀_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ ms₁
    (at?_eq_some_of_getLocalState_some hst₀)
  obtain ⟨hctr₀, hver₀⟩ := slotG2_msg_ctr_ver ht hparse₀ htry hver_m
  let ts := (runTraceMoves r₀ ms₁).length + 2
  let g' : Ghost := { g with σ := updateFreshAt g.σ ts 32 rngBytes }
  have hreach : (runTraceMoves r₀ ms₁).Reachable reachability := hEx.1.2.1.2.2.1.1
  have htr_lt := traceEntriesLt_of_reachable interpretation S g ts hreach (by omega)
  have hst₀_rci := trStateRkCkIk_of_getLocalState hEx.1.2.1 hst₀
  obtain ⟨seed, c', hRng, hmp', hmsg_lt, hRkSwap, hcons₀, hMacBytes₁, hDecFn⟩ :=
    TR.PureRecvEval.pureRatchetDH_step_core hceh hwf hS hmp_nil hst₀ hrel₀_sess hks₀
      ht hparse₀ htry hctr₀ hrng_len hRem hFind hDh hNotLt hJump hAdv hNext hSet hMkGen
      hMac hrecv_spqr
  obtain ⟨hfind₀, hlow₀⟩ := hRkSwap msg₀.ratchetKey rfl
  let k_own : DY.Bytes :=
    ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  have hseed : recvSeed st₀ msg₀ = some seed := by
    unfold recvSeed; simp only [hver₀, ↓reduceIte, recvChainFor, hfind₀, hlow₀, Bool.false_eq_true]
    change Option.map Prod.fst
      (consumeMessageKey (trDhRatchetState st₀ msg₀.ratchetKey ts).2 msg₀.counter) = some seed
    rw [hcons₀]; rfl
  have hDecOk₁ := hDecFn pt hDec
  obtain ⟨hPeerK, hMyK⟩ := slotG2_ik_knows (ms₁ := ms₁) hwf hst₀_rci
  let mkBridge (s : DY.Bytes) (hMac_s : _) (hDec_s : _) (hDisj_s : _) :=
    TR.PureRecvEval.spqrRecv_step_bridge_ratchetDH_rkSwap_nw_pure
      interpretation hceh r₀ S hS g p stateIdx₀ ms₁ (acc ++ []) rec body pt
      rec₀ st₀ g_rw t msg₀ m seed s c' newPqrState pqrKey
      hmp_nil hfit_nil hrecBytes₀ hrel₀ hst₀ hcanon_q hpq_nil
      htry ht hparse₀ hver₀ hctr₀ hcons₀ hMac_s hPeerK hMyK hDec_s hrecv_spqr hDisj_s
  obtain ⟨rk_c, seed_c, c'_c, t_m, msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx,
      _, hγ_rk_c₁, _, hcons_c, ht_m_rep, hpqSalt_kn, ht_m_kn,
      hparse', hver', hrk', _, hspqr_step, _, hmac', hdec', ht_m_gam₁, hpt_gam₁,
      _, _, _, _, _⟩ :=
    (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.recv_mac_authentic_or_rkSwap_seed_known_of_not_collision_explains'
      interpretation hceh r₀ S g ms₁ body pt m hEx hABS' hreach htry t msg₀ ht hparse₀
      hnocol st₀ hst₀_avail hfind₀ seed hseed k_own (slotG2_ownKey_mem hst₀_avail) hMacBytes₁
      hDecOk₁).elim
      (fun hRkSwap => mkBridge k_own hMacBytes₁ hDecOk₁ (Or.inl hRkSwap))
      (fun ⟨salt₁, _, hrk_sid, hAuth, hMacS, hDecS⟩ =>
        mkBridge salt₁ hMacS.symm hDecS (Or.inr ⟨hrk_sid, hAuth⟩))
  have ht_m_lt := traceEntriesLt_knows htr_lt ht_m_kn
  have hmsg'_lt := stampsLt_parseTrSignalMsg ht_m_lt hparse'
  have hpt_lt := stampsLt_symDec hdec' hmsg'_lt.2.2.2.1
  have hgam := gamma_updateFreshAt_of_stampsLt interpretation S g ts 32 rngBytes
  have hγ_rk_c : gamma interpretation S g' rk_c = gamma interpretation S g' msg₀.ratchetKey := by
    rw [hgam rk_c (hrk' ▸ hmsg'_lt.2.2.1), hgam msg₀.ratchetKey hmsg_lt.2.2.1]; exact hγ_rk_c₁
  have ht_m_gam : gamma interpretation S g' t_m = body := (hgam t_m ht_m_lt).trans ht_m_gam₁
  have hpt_gam : gamma interpretation S g' ptTerm = pt := (hgam ptTerm hpt_lt).trans hpt_gam₁
  have ht_m_rep' := TR.PureRecvEval.recvRep_update ht_m_rep hparse' (hgam t_m ht_m_lt)
    (hgam msg'.wire hmsg'_lt.1) (hgam msg'.mac hmsg'_lt.2.1) (hgam msg'.ciphertext hmsg'_lt.2.2.2.1)
    (hgam msg'.ratchetKey hmsg'_lt.2.2.1) (hgam msg'.pqRatchet hmsg'_lt.2.2.2.2)
  obtain ⟨hfind', hlow'⟩ := hRkSwap rk_c hγ_rk_c
  have hrng_gam : gamma interpretation S g' (randTerm ts 32) = rngBytes := by
    rw [Symbolic.Swarm.TRREF.SpqrSemOf.gamma_randTerm32]; exact hRng
  exact ⟨t_m, msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx, seed_c, c'_c,
    by simpa using hmp', ht_m_rep, ht_m_rep', hpqSalt_kn, ht_m_kn, hparse', hver',
    hrk' ▸ hfind', hrk' ▸ hlow', hrk' ▸ hcons_c, hrk' ▸ hspqr_step, hmac', hdec',
    ht_m_gam, hrng_gam, hpt_gam⟩

/-! ## Accepting Whisper Branch Assembly -/

/-- Constructs a `RecvWireRawWitness` for an accepting Whisper receive call across all three
ratchet branches. -/
theorem recvWireStepWitness_of_acceptCallBy₂K
    {interpretation : ExternInterpretation} (hExt : ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀)
    {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {who : List Participant} {ok : Nat → Bool} {j : Nat} {p : Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {mid acc : List MachineEvent} {rec body : HwBytes} {sm : StateAndMessage}
    (hC : PureRcvAcceptCall interpretation r₀ S who ok j p records sent accepted opkUsed
      acc mid rec body sm)
    (g : Ghost) (ms₁ : List Move) (t : DY.Bytes)
    (hc : CleanBy interpretation r₀ S who ok g ms₁ acc)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hnocol : ¬ RecvCollision interpretation r₀ S g ms₁ t)
    (hnors : ¬ ReselectCollision interpretation r₀ S g ms₁ t)
    (hfresh : TRRecvFreshAll r₀ ms₁) (hPkDNR : NoRatchetPkDispatchAtSt interpretation r₀ S g ms₁ acc)
    (hPkDSk : SkippedPkDispatchAtKPure interpretation r₀ S g ms₁ acc)
    (hABS' : G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms₁) :
    RecvWireRawWitness interpretation r₀ S who g ms₁ acc mid p body sm.message := by
  obtain ⟨g_rw, coins, _, hwire, hcanon_q, hmid_cases, _, heval⟩ := hC.heval
  obtain ⟨m, newPqrState, pqrKey, htry, hrecv_spqr, hbranch⟩ :=
    evalRecvWireWithCoinsW_branch_cases interpretation body mid sm g_rw coins hwire hmid_cases heval
  let rmap : Participant → Option HwBytes := fun q => if q = p then some rec else none
  have ⟨slots, hrsi⟩ : ∃ slots, PureTRRecordStateInv interpretation r₀ S slots g ms₁ rmap := by
    rcases pureCRecRelH_single (hC.hrel.recs hc p rec hC.hrec).2.2 hC.hss with hrsi | ⟨hp, hpend⟩
    · exact ⟨pureTrSlots r₀, hrsi⟩
    · exact ⟨pureTrSlotsPend r₀, trRecordStateInv_pend_of_aliceInitPending hp hpend⟩
  have hch := hC.hrel.hist hc
  have hat : RecvAtFacts interpretation r₀ S g ms₁ := ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2, hfresh⟩
  have hpq : PqFromHonest (sentBodies acc) body := (hC.hrel.book hc).1 ▸ hC.hpq
  have hmp_nil : MatchedPrefix interpretation r₀ S who g ms₁ (acc ++ []) := by simpa using hc.matched
  have hwho_vis : who[callCount (runVis r₀ ms₁)]? = some p := by
    rw [matchedPrefix_callCount_eq hc.matched, hC.hj]; exact hC.hwho
  obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀, _, hks₀, hnd₀⟩ :=
    hrsi p rec (by simp [rmap])
  obtain ⟨hnorm_eq, hrel₀_sess, hpq_sess, _, _, hver_sess, _⟩ :=
    TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure interpretation S g rec rec₀ st₀ st₀
      g_rw hrecBytes₀ hrel₀ hcanon_q rfl
  obtain ⟨hrc_rec₀, hnd₀_sess, hnodup_rc⟩ := slotG2_unpack_chains hnorm_eq hnd₀
  have hVer4 : ∀ {mv : BitVec 8}, g_rw.sess.state.version.toNat = mv.toNat → mv.toNat = 4 :=
    fun h => h.symm.trans (by unfold SessionState.version; rw [hver_sess]; rfl)
  rcases hbranch with
    ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hskip_idx⟩ |
    ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hstep_idx⟩ |
    ⟨rngBytes, rfl, hrng_len, rfl, hrc_none⟩
  · obtain ⟨_, remIk, _, mkGen, _, _, hVer, hRem, hTake, hMac, hDec, _, _⟩ :=
      evalRecvWireWithCoinsW_skipped_inv_g1 interpretation body sm g_rw m ci rc ck newPqrState
        pqrKey hwire htry hrc hrc_key hck hskip_idx hnodup_rc hrecv_spqr heval
    obtain ⟨_, _, skIdx, _, t_m, msg', pqSalt, ptTerm, _, _, spqrMsgIdx, ht_m_rep, hpqSalt_kn,
        ht_m_kn, hparse', hver', hsk_at', hunused, hspqr_step, hmac', hdec', ht_m_gam, hpt_gam,
        hfind_pk⟩ :=
      slotG2_skipped_witness_core hExt hwf hS hc.matched hC.hrel.sendsFit hat hPkDSk hrecBytes₀
        hst₀ hrel₀ hrel₀_sess hks₀ (hrc_rec₀ ▸ hsk_pre₀) hcanon_q hpq_sess hpq htry ht (hVer4 hVer)
        hnocol hnors hRem hTake hMac hDec hrecv_spqr
    have hmp₁ := matchedPrefix_decryptSkipped_two_attackerSend_g1
      hmp_nil hpqSalt_kn ht_m_kn hcur₀ hst₀ hparse' hver' hsk_at' hunused
      hspqr_step hmac' hdec' ht_m_gam hpt_gam hwho_vis ht_m_rep hfind_pk
    exact ⟨g, stateIdx₀, spqrMsgIdx, pqSalt, t_m,
      Move.decryptSkipped p stateIdx₀ ((runTraceMoves r₀ ms₁).length + 1) skIdx
        (runTraceMoves r₀ ms₁).length spqrMsgIdx false,
      cBadSigmaFrame_refl g (runTraceMoves r₀ ms₁).length, ht_m_rep, hpqSalt_kn, hcur₀,
      Or.inr ⟨skIdx, rfl⟩, by simpa using hmp₁⟩
  · obtain ⟨_, remIk, ck_adv, _, _, _, mkGen, _, _, hVer, hRem, hFind, hNotLt, hJump, hAdv, hNext,
        hSet, hMkGen, hMac, hDec, _, _⟩ :=
      evalRecvWireWithCoinsW_noRatchet_inv interpretation body sm g_rw m ci rc ck newPqrState
        pqrKey hwire htry hrc hrc_key hck hstep_idx hnodup_rc hrecv_spqr heval
    obtain ⟨_, _, _, t_m, msg', pqSalt, ptTerm, _, _, spqrMsgIdx, ht_m_rep, hpqSalt_kn, ht_m_kn,
        hparse', hver', hfind', hcons', hspqr_step, hmac', hdec', ht_m_gam, hpt_gam⟩ :=
      slotG2_noRatchet_witness_core hExt hwf hS hc.matched hC.hrel.sendsFit hat hPkDNR hrecBytes₀
        hst₀ hrel₀ hrel₀_sess hks₀ hnd₀_sess hcanon_q hpq_sess hpq htry ht (hVer4 hVer) hnocol
        hnors hRem hFind hNotLt hJump hAdv hNext hSet hMkGen hMac hDec hrecv_spqr
    have hmp₁ := matchedPrefix_decrypt_noRatchet_two_attackerSend
      hmp_nil hpqSalt_kn ht_m_kn hcur₀ hst₀ hparse' hver' hfind' hcons'
      hspqr_step hmac' hdec' ht_m_gam hpt_gam hwho_vis ht_m_rep
    exact ⟨g, stateIdx₀, spqrMsgIdx, pqSalt, t_m,
      Move.decrypt p stateIdx₀ ((runTraceMoves r₀ ms₁).length + 1)
        (runTraceMoves r₀ ms₁).length spqrMsgIdx false,
      cBadSigmaFrame_refl g (runTraceMoves r₀ ms₁).length, ht_m_rep, hpqSalt_kn, hcur₀,
      Or.inl rfl, by simpa using hmp₁⟩
  · obtain ⟨_, remIk, ck, ck_adv, _, _, _, _, mkGen, _, _, hVer, hRem, hFind, hDh, hNotLt, hJump,
        hAdv, hNext, hSet, hMkGen, hMac, hDec, _, _⟩ :=
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.evalRecvWireWithCoinsW_ratchetDH_inv_at
        interpretation body rngBytes sm g_rw m newPqrState pqrKey hwire htry hrc_none hrecv_spqr
        heval
    let ts := (runTraceMoves r₀ ms₁).length + 2
    let g' : Ghost := { g with σ := updateFreshAt g.σ ts 32 rngBytes }
    obtain ⟨t_m, msg', pqSalt, ptTerm, _, _, spqrMsgIdx, _, _, hmp', ht_m_rep, ht_m_rep',
        hpqSalt_kn, ht_m_kn, hparse', hver', hfind', hlow', hcons_c, hspqr_step, hmac', hdec',
        ht_m_gam, hrng_gam, hpt_gam⟩ :=
      slotG2_ratchetDH_witness_core hExt hwf hS hc.1 hC.hrel.sendsFit hrsi hABS' hrecBytes₀ hst₀
        hrel₀ hrel₀_sess hks₀ hcanon_q hpq htry ht (hVer4 hVer) hnocol hrng_len hRem hFind hDh
        hNotLt hJump hAdv hNext hSet hMkGen hMac hDec hrecv_spqr
    have hmp₁ := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.matchedPrefix_decrypt_ratchet_two_attackerSend_at
      (show MatchedPrefix interpretation r₀ S who g' ms₁ (acc ++ []) by simpa using hmp')
      hpqSalt_kn ht_m_kn hcur₀ hst₀ hparse' hver' hfind' hlow' hcons_c
      hspqr_step hmac' hdec' ht_m_gam hrng_gam hpt_gam hwho_vis ht_m_rep'
    exact ⟨g', stateIdx₀, spqrMsgIdx, pqSalt, t_m,
      Move.decrypt p stateIdx₀ ((runTraceMoves r₀ ms₁).length + 1)
        (runTraceMoves r₀ ms₁).length spqrMsgIdx false,
      cBadSigmaFrame_updateFreshAt g (n := (runTraceMoves r₀ ms₁).length) (ts := ts) (by omega)
        32 rngBytes,
      ht_m_rep, hpqSalt_kn, hcur₀, Or.inl rfl, by simpa using hmp₁⟩

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
