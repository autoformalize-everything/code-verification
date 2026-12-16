/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Keygen.SlotCommon
import Symbolic.Proofs.Keygen.SlotRecvW
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure

/-!
# Shared Direct-`ExplainsKeygen` Whisper & Promote `recv` Slots (`SlotRecvProm`)

Proves both top-level session-decrypt `recv` slots over `SlotEnv.StepInvKg` for arbitrary
`0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`:
1. `recv_prekey_prom_step_explained` (Bob matching-session pre-key promote `recv`);
2. `recv_whisper_step_explained` (Alice or Bob whisper `recv`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvProm

open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey MessageType Mut PublicKey RatchetState SessionState SignalMessage
  Spqr TripleRatchet aesCbcDecrypt
)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  RecordExtras encodeRecordUnderExtras pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address DirReadEquiv Inputs Outcome OutcomeDirReadEquiv PqParty filesOf observe realPEParams
  stdinCapBytes
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (
  PreKeyFields clamp ecKey parsePreKey parsePreKeyWire pubBytes vec32
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair peerOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen (
  ActiveBobBaseKeyMatchesKg BobCallAllowedKg CliCallKg CliEventKg CliTurnKg ExplainsKeygen
  ExternContractsHoldKeygen FilesBoundedKg InputsForKg KeygenBoot KeygenSetup KeygenSetupWF
  NextEventCollidesKeygen PqFromHonestKg PreKeyNoMatchKg RealPrimsMatchKg ValidCallKeygen
  activeBobBaseKeyKg keygenCoinsLen keygenIkSec nextBobBaseKeyKg realOpaqueSem runEventOfKg
  runInputKg scrubDir
)
open DY.Libsignal.PQXDH.Refinement (decodePreKey ecKeyParses wirePrekeyTag)
open DY.Libsignal.Rust (EligibleForSessionPromotion RecordRec recordBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.UntrustedSpecs.Cli (
  PqxdhPartyInSpecDomainFor ValidAddressPair addrOfParty pqRecvInputsFor pqRecvWhisperModelFor
  pqxdhExpectedOutcomeFor pqxdhSessionDecryptModelFor pqxdhSessionParamsFor
)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Proofs.DyWP.FsBootEnv (
  addrOfParty_eq_addrOfPair after_bobOff_of_not_preKeyNoMatchKg
  fsReadEquiv_pqRecvInputsFor_of_inputsForKg partyInvFor_update_session peerId_eq_of_trusts
  same_paths_of_session_update scrubDir_after_ok_noExtra scrubDir_after_reject_noExtra
  wfPqFor_of_partyInvFor_cap
)
open Symbolic.Proofs.DyWP.StepWP (
  caller_ctx_of_pqDirInvFor encodeRecordX_eq_recordBytesPending_of_wfPqFor
  pqDirInvFor_update_party pqxdhPartyInSpecDomainFor_update_session reachablePqxdhSessionFor_of_recv
  recordCanon_triple_of_wfPqFor
)
open Symbolic.Proofs.Keygen.BootBridge (toByteVec_toList_of_len)
open Symbolic.Proofs.Keygen.PqPartyInvN (encodeDirForAddrs peerIkSecOf_bob)
open Symbolic.Proofs.Keygen.SlotCommon (aliceBaseKey_and_kyberNone_of_rb_kg)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor PostBootCliCorrectFor PqDirInvFor SteadyRecordCanonKg StepInvKg
  activeBobBaseKeyKg_snoc_run dir_sessionPathOfPair_of_partyInvFor inputsFsValid_of_inputsForKg
  pqRecvMatchingFieldsModelFor records_of_partyInvFor sendsFitKg_snoc_run_nonSend sentBodiesKg
  sentBodiesKg_append stepInvKg_rejected_run
)
open Symbolic.Swarm.CREF (SpqrOooBounded)
open Symbolic.Swarm.CREF.Cli (
  encodeRecordX_eq_encodeRecord_pqSession interpOfParams keyToBytes32_bytesToKey32
  mut_exec_bind mut_exec_get mut_exec_liftE mut_exec_modify mut_exec_onRatchet mut_exec_pure
  mut_exec_throw pqSession pqSession_sessionVersion_of_wfPqFor
  pqSession_version_and_remote_of_wfPqFor pubBytes_length_of_modelAgree pureSpqrOf
  reachPqInvPure_of_wfPqFor recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
  sessionToRecordRecPending sessionToRecordRecPending_eq_sessionToRecordRec
  tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
)

/-! ## 1. Pure Pre-Key Parsing, `.preKey ↔ .whisper` Decrypt Independence, and Record Props -/

private theorem parsePreKey_props {body : HwBytes} {q : PreKeyFields} (hq : parsePreKey body = some q) :
    q.identityKey.head? = some 0x05#8 ∧ 33 ≤ q.identityKey.length ∧
    SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner ∧
    parsePreKeyWire (wirePrekeyTag :: body) = some q := by
  have hwire : parsePreKeyWire (wirePrekeyTag :: body) = some q := by
    unfold parsePreKeyWire; simp only [↓reduceIte]; exact hq
  unfold parsePreKey at hq
  rcases body with _ | ⟨vb, rest⟩
  · cases hq
  · dsimp only at hq
    split at hq; · cases hq
    cases hdec : decodePreKey rest with
    | none => simp [hdec] at hq
    | some m =>
      rw [hdec] at hq
      rcases hbk : m.baseKey with _ | bk <;> rcases hik : m.identityKey with _ | ik <;>
      rcases hmsg : m.message with _ | msg <;> rcases hsid : m.signedPreKeyId with _ | sid <;>
        simp only [hbk, hik, hmsg, hsid] at hq <;> try cases hq
      split at hq
      · rename_i hcond
        rcases htry : SignalMessage.tryFrom protoSignalCodec msg with _ | inner <;> rw [htry] at hq
        · cases hq
        · cases Option.some.inj hq
          simp only [Bool.and_eq_true, ecKeyParses, beq_iff_eq, decide_eq_true_eq] at hcond
          exact ⟨hcond.2.1, hcond.2.2, htry, hwire⟩
      · cases hq

/-- Any non-empty Bob session record matching `PqFieldsMatch x g_s q` is eligible for session
promotion and therefore satisfies `¬ PreKeyNoMatchKg ks t c`. -/
theorem not_preKeyNoMatchKg_of_pqFieldsMatch {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    {body rec_in : HwBytes} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hstdin : c.stdin = wirePrekeyTag :: body) (hq : parsePreKey body = some q)
    (hrec : t.records ks ks.bob = some rec_in) (hrec_eq : rec_in = encodeRecordUnderExtras (fun _ => x) g_s)
    (hlen31 : rec_in.length < 2 ^ 31) (hmatch : PqFieldsMatch x g_s q) :
    EligibleForSessionPromotion rec_in c.stdin ∧ ¬ PreKeyNoMatchKg ks t c := by
  let sx := pqSession x g_s
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx (by rw [← henc, ← hrec_eq]; omega)
  have helig : EligibleForSessionPromotion rec_in c.stdin :=
    ⟨sessionToRecordRecPending sx, q, by rw [hrec_eq, henc, ← hrb], rfl,
     by rw [hstdin]; exact (parsePreKey_props hq).2.2.2, hmatch.1⟩
  refine ⟨helig, fun ⟨_, _, _, _, hrec', hnelig⟩ => ?_⟩
  rw [hrec] at hrec'; cases Option.some.inj hrec'; exact hnelig helig

private theorem decrypt_ok_msgType_prom {PQ PQC : Type} (C : Crypto) (spqr : Spqr PQ PQC)
    (expected : Option HwBytes) (ct : SignalMessage) (m₁ m₂ : MessageType) (coins : BitVec 256)
    (s s' : TripleRatchet PQ) (pt : HwBytes)
    (h : Mut.exec (TripleRatchet.decrypt C spqr expected ct m₁ coins) s = (.ok pt, s')) :
    Mut.exec (TripleRatchet.decrypt C spqr expected ct m₂ coins) s = (.ok pt, s') := by
  have hcmk : ∀ their ck ctr st st' mkg,
      Mut.exec (RatchetState.consumeMessageKey C.F their ck ctr m₁) st = (.ok mkg, st') →
      Mut.exec (RatchetState.consumeMessageKey C.F their ck ctr m₂) st = (.ok mkg, st') := by
    intro their ck ctr st st' mkg hc; unfold RatchetState.consumeMessageKey at hc ⊢
    by_cases hlt : ctr < ck.index
    · simp only [hlt, ↓reduceIte, mut_exec_bind] at hc ⊢
      rcases hsk : Mut.exec (RatchetState.takeSkippedKey their ctr) st with ⟨_ | (_ | k), st1⟩ <;> rw [hsk] at hc
      · cases hc
      · simp only [mut_exec_bind, mut_exec_throw] at hc; cases hc
      · exact hc
    · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at hc ⊢
      by_cases hj : st.maxForwardJumps < (ctr - ck.index).toNat
      · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_throw] at hc; cases hc
      · simpa only [hj, ↓reduceIte, mut_exec_bind, mut_exec_pure] using hc
  unfold TripleRatchet.decrypt at h ⊢; simp only [mut_exec_bind, mut_exec_onRatchet] at h ⊢
  rcases hens : Mut.exec (RatchetState.ensureReceiverChain C ct.senderRatchetKey coins) s.ratchet with ⟨_ | ck, rat1⟩ <;>
    rw [hens] at h; · cases h
  dsimp only at h ⊢
  rcases hcm : Mut.exec (RatchetState.consumeMessageKey C.F ct.senderRatchetKey ck ct.counter m₁) rat1 with ⟨_ | mkg, rat2⟩ <;>
    rw [hcm] at h; · cases h
  rw [hcmk _ _ _ _ _ _ hcm]; dsimp only at h ⊢; simp only [mut_exec_get] at h ⊢
  cases hpan : spqr.recvPanics s.pqrState ct.pqRatchet <;> rw [hpan] at h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases hsp : spqr.recv s.pqrState ct.pqRatchet with b | ⟨newPqr, pqrKey⟩ <;> rw [hsp] at h
    · cases b <;> simp only [mut_exec_bind, mut_exec_throw] at h <;> cases h
    · simp only [mut_exec_bind, mut_exec_pure] at h ⊢
      cases hmac : ct.verifyMacWithAddresses C.F expected s.remoteIdentityKey s.localIdentityKey
          (mkg.generateKeys C.F pqrKey).macKey <;> rw [hmac] at h
      · simp only [Bool.not_false, ↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases haes : aesCbcDecrypt C.D (mkg.generateKeys C.F pqrKey).cipherKey
            (mkg.generateKeys C.F pqrKey).iv ct.ciphertext with _ | ptext <;> rw [haes] at h
        · simp only [mut_exec_throw] at h; cases h
        · exact h
  · simp only [↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h

private theorem tryDecryptFromRecord_ok_msgType_and_ppk {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option HwBytes)
    (ct : SignalMessage) (m₁ m₂ : MessageType) (coins : BitVec 256)
    (rec upd : SessionState PQ) (pt : HwBytes)
    (h : SessionState.tryDecryptFromRecord C spqr expected ct m₁ coins rec = (.ok pt, upd)) :
    SessionState.tryDecryptFromRecord C spqr expected ct m₂ coins rec = (.ok pt, upd) ∧
    upd.pendingPreKey = false := by
  unfold SessionState.tryDecryptFromRecord at h ⊢; split at h; · cases h
  rename_i hver; simp only [hver, ↓reduceIte]
  rcases hst : Mut.exec (SessionState.tryDecryptWithState C spqr expected ct m₁ coins) rec with ⟨_ | _, u⟩ <;>
    rw [hst] at h; · cases h
  cases h; unfold SessionState.tryDecryptWithState at hst; simp only [mut_exec_bind] at hst
  rcases hfrom : Mut.exec TripleRatchet.fromSessionState rec with ⟨_ | tr, sess⟩ <;> rw [hfrom] at hst; · cases hst
  dsimp only at hst
  rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected ct m₁ coins) tr with ⟨_ | ptext', tr'⟩ <;>
    rw [hdec] at hst; · cases hst
  rw [show Mut.exec (SessionState.tryDecryptWithState C spqr expected ct m₂ coins) rec = (.ok pt, upd) by
    unfold SessionState.tryDecryptWithState
    simp only [mut_exec_bind, hfrom, decrypt_ok_msgType_prom C spqr expected ct m₁ m₂ coins tr tr' ptext' hdec]; exact hst]
  simp only [mut_exec_liftE, mut_exec_modify, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at hst
  exact ⟨rfl, by rcases hst with ⟨_, rfl⟩; rfl⟩

private theorem recordRec_props_of_encodeRecord_pendingFalse {x : RecordExtras} {g : GhostState HwBytes}
    {rr : RecordRec} (hppk : g.session.pendingPreKey = false)
    (hlen63 : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 63)
    (hrr : recordBytes rr = encodeRecordUnderExtras (fun _ => x) g) :
    rr.current.aliceBaseKey = x.aliceBaseKey ∧ rr.current.pendingKyberPreKey = none := by
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g
  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g) (by rwa [← henc])
  exact aliceBaseKey_and_kyberNone_of_rb_kg (hrr.trans (henc.trans hrb.symm)) rfl
    (by simp [sessionToRecordRecPending, pqSession, hppk])

private theorem identityKey_take33_of_trusts_bob {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {body : HwBytes} {q : PreKeyFields}
    (hpeer : stB.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩)
    (hq : parsePreKey body = some q) (htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true) :
    q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) := by
  obtain ⟨hhd, hlen, _, _⟩ := parsePreKey_props hq
  have hvec : vec32 (q.identityKey.drop 1) = toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA)) := by
    have hid := peerId_eq_of_trusts hpeer htrust; injection hid with hpk; exact congrArg PublicKey.bytes hpk
  have hpub_len : (pubBytes interp (keygenIkSec ks.coinsA)).length = 32 :=
    pubBytes_length_of_modelAgree (P := realPEParams) hmatch (by
      have hca := hwf.2.2.2.2.1; unfold keygenCoinsLen at hca
      unfold keygenIkSec clamp DY.Libsignal.Composed.Refinement.slice; split <;> simp <;> omega)
  rcases hqik : q.identityKey with _ | ⟨b0, rest⟩
  · rw [hqik] at hhd; cases hhd
  · rw [hqik] at hhd hlen hvec; cases Option.some.inj hhd; simp only [List.length_cons] at hlen
    have htl := congrArg List.Vector.toList hvec
    rw [List.drop_succ_cons, List.drop_zero, toByteVec_toList_of_len hpub_len] at htl
    have hrest : (vec32 rest).toList = rest.take 32 := by
      unfold vec32; simp only [List.Vector.toList_mk, List.take_append_of_le_length (by omega : 32 ≤ rest.length)]
    rw [hrest] at htl; simp only [List.take_succ_cons, htl]; rfl

/-! ## 2. Shared Post-Decrypt Domain, Canonicality, SPQR-OOO, and `StepInvKg` Assembly -/

private theorem wfPqFor_of_decrypt {aA aB : Address} (hv : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {msgBody : HwBytes} {parsed : SignalMessage} {rc : BitVec 256} {pt : HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec msgBody = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) parsed .whisper rc g.session = (.ok pt, s')) :
    PqxdhPartyInSpecDomainFor realPEParams aA aB { st with session := some (x, { g with session := s' }) } :=
  pqxdhPartyInSpecDomainFor_update_session hv hwf hsess
    (reachablePqxdhSessionFor_of_recv hwf hsess htry hdec)

private theorem spqrOooBounded_of_tryDecrypt_realPEParams {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {expected : Option HwBytes} {parsed : SignalMessage}
    {msgType : MessageType} {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType rc st = (.ok pt, st'))
    (hooo : SpqrOooBounded st.pqRatchetState) (hlen : st.pqRatchetState.length < 2 ^ 32) :
    SpqrOooBounded st'.pqRatchetState := by
  let i' := interpOfParams interp realPEParams
  have hdecW : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW
      (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') (pureSpqrOf i')
      expected parsed msgType rc st = (.ok pt, st') := by
    rwa [← tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
      (Symbolic.Proofs.Keygen.SlotRecvW.realPEParams_modelHookBridge hmatch)]
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW at hdecW; split at hdecW
  · cases hdecW
  · rcases hst : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') (pureSpqrOf i')
        expected parsed msgType rc) st with ⟨r, upd⟩
    rw [hst] at hdecW; cases r with
    | error _ => cases hdecW
    | ok ptext =>
      cases (Prod.mk.inj hdecW).2
      exact (Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_tryDecryptWithStateW_pureSpqrOf
        (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') i'
        expected parsed msgType rc st st' ptext hst hooo hlen).1

section RecvSlotHelpers
variable {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
  {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs : List CliEventKg}
  {accepted : List HwBytes} {c : CliCallKg} {i : Inputs} {code : Nat}
  {out : HwBytes} {files : DirectorySnapshot} {st : PqParty}
  {x : RecordExtras} {g_s : GhostState HwBytes} {parsed : SignalMessage}

private theorem finish_signalMsg_accept
    (hext : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks)
    (hinv : StepInvKg interp ks kb t evs accepted) {peer : Address} {msgBody : HwBytes}
    {s' : SessionState HwBytes} {isPrekey : Bool}
    (hcmd : c.cmd = .recv peer) (hcoins : c.coins.length = 32) (hbo : BobCallAllowedKg ks t c)
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hP : PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party))
    (hsess : st.session = some (x, g_s))
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st)
    (hP' : PartyInvFor interp realPEParams ks accepted c.party
      { st with session := some (x, { g_s with session := s' }) } (scrubDir files))
    (hdirInv' : PqDirInvFor interp realPEParams ks (t.after ks c 0 out files) accepted)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec msgBody = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      parsed .whisper (bytesToKey32 c.coins) g_s.session = (.ok out, s'))
    (hHon : PqFromHonestKg t.sent msgBody)
    (hwrap : Symbolic.Proofs.Keygen.SlotRecvW.SignalMsgWrapSpecKg interp ks evs
      (runEventOfKg c (some (0, out))) msgBody isPrekey)
    (hact_eq : activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
      activeBobBaseKeyKg ks evs) :
    StepInvKg interp ks kb (t.after ks c 0 out files)
      (evs ++ [.run (runEventOfKg c (some (0, out)))]) accepted ∨
    ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (0, out))) := by
  let g' : GhostState HwBytes := { g_s with session := s' }
  let st' : PqParty := { st with session := some (x, g') }
  let t' := t.after ks c 0 out files
  have hwf_st' := wfPqFor_of_decrypt hwf.2.1 hwf_st hsess hTryFrom hdec
  let rec₀ : HwBytes := encodeRecordUnderExtras (fun _ => x) g_s
  let rec₁ : HwBytes := encodeRecordUnderExtras (fun _ => x) g'
  have hrec₀_raw : t.records ks c.party = some rec₀ := by rw [records_of_partyInvFor hwf hP, hsess]; rfl
  have hrec₁_raw : t'.records ks c.party = some rec₁ := by rw [records_of_partyInvFor hwf (by simpa [t', CliTurnKg.after] using hP')]; rfl
  have hrec_other : ∀ q, q ≠ c.party → t'.records ks q = t.records ks q := fun q hq => by simp [t', CliTurnKg.records, CliTurnKg.after, hq]
  have hlen₁_31 : rec₁.length < 2 ^ 31 := (reachPqInvPure_of_wfPqFor hwf_st' rfl).2.2
  have hrec₀_rb : rec₀ = recordBytes (sessionToRecordRecPending (pqSession x g_s)) :=
    encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st hsess
  have hppk_false : s'.pendingPreKey = false := (tryDecryptFromRecord_ok_msgType_and_ppk _ _ _ _ _ .whisper _ _ _ _ hdec).2
  let s_new : Session HwBytes := { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }
  have hs_new_eq : pqSession x g' = s_new := by simp [pqSession, s_new, g', hppk_false]
  have hrec₁_rb : rec₁ = recordBytes (sessionToRecordRec s_new) := by
    dsimp only [rec₁]
    rw [encodeRecordX_eq_recordBytesPending_of_wfPqFor hwf_st' rfl, hs_new_eq,
      sessionToRecordRecPending_eq_sessionToRecordRec s_new rfl rfl]
  have hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by rwa [← hrec₀_rb]
  have hrec_new : t'.records ks c.party = some (recordBytes (sessionToRecordRec s_new)) := by rwa [← hrec₁_rb]
  obtain ⟨hscope', hin', hcan'⟩ := recordCanon_triple_of_wfPqFor hwf_st' rfl
  have hooo₀ : SpqrOooBounded g_s.session.pqRatchetState := by
    have h0 := hinv.oooAll c.party rec₀ hrec₀_raw
    rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes] at h0
    simpa only [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, pqSession] using h0
  have hooo₁ : SpqrOooBounded s'.pqRatchetState :=
    spqrOooBounded_of_tryDecrypt_realPEParams hmatch hdec hooo₀ ((recordCanon_triple_of_wfPqFor hwf_st hsess).1 _ rfl)
  have hrem_isSome : s_new.state.remoteIdentity.isSome = true := by
    simpa [hs_new_eq] using (pqSession_version_and_remote_of_wfPqFor hwf_st' rfl).2
  have hsteady_new : (recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new)) := fun hlt32 => by
    rw [← hrec₁_rb] at hlt32 ⊢
    exact ⟨s_new, hs_new_eq ▸ hcan', hs_new_eq ▸ hin', hs_new_eq ▸ hscope', hrem_isSome, by omega, rfl, hlt32, hooo₁⟩
  rcases Symbolic.Proofs.Keygen.SlotRecvW.try_extend_signalMsg_witness_kg
      hmatch hext.1 hinv hcmd rfl hcoins hwrap hHon hrec_old hTryFrom hdec with hwit | hcol
  · exact Or.inl
      { dirInv := hdirInv'
        oooAll := fun q rec hq => by
          by_cases hqc : q = c.party
          · subst hqc; rw [hrec_new] at hq; cases Option.some.inj hq
            rw [Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
            simpa only [sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, s_new] using hooo₁
          · exact hinv.oooAll q rec (by rwa [hrec_other q hqc] at hq)
        bobKyberNone := fun rr hrr => by
          by_cases hcb : c.party = ks.bob
          · rw [← hcb, hrec₁_raw] at hrr
            exact (recordRec_props_of_encodeRecord_pendingFalse hppk_false (by omega : rec₁.length < 2 ^ 63)
              (Option.some.inj hrr).symm).2
          · exact hinv.bobKyberNone rr (by rwa [hrec_other ks.bob (Ne.symm hcb)] at hrr)
        bobActiveBk := by
          rw [hact_eq]
          by_cases hcb : c.party = ks.bob
          · exact ⟨fun hnone => (by rw [← hcb, hrec₁_raw] at hnone; cases hnone), fun rr hrr => by
              rw [← hcb, hrec₁_raw] at hrr
              rw [hinv.bobActiveBk.2 (sessionToRecordRecPending (pqSession x g_s)) (hcb ▸ hrec_old),
                (recordRec_props_of_encodeRecord_pendingFalse hppk_false (by dsimp only [rec₁] at hlen₁_31; omega)
                  (Option.some.inj hrr).symm).1]; rfl⟩
          · rw [hrec_other ks.bob (Ne.symm hcb)]; exact hinv.bobActiveBk
        sendsFit := sendsFitKg_snoc_run_nonSend (fun _ h => by simp [runEventOfKg, hcmd] at h) hinv.sendsFit
        sentMatch := by rw [sentBodiesKg_append, ← hinv.sentMatch]; simp [CliTurnKg.after, sentBodiesKg, runEventOfKg, hcmd]
        witness := hwit
        clean := fun g ss vis hE hnrc =>
          Symbolic.Proofs.Keygen.SlotRecvW.stepInvAtKg_of_signalMsg_decrypt_kg
            hmatch hext.1 hwf hinv hcmd hcoins hbo hnot_nm (fun hcb => hcb ▸ hP)
            (fun hcb => by
              have hst_pid : ({ st with peerId := st.peerId, session := some (x, g') } : PqParty) = st' := by cases st; rfl
              rw [hst_pid, ← hcb]; exact hP'.dir_read_equiv)
            hwrap hrec_old hrec_new hrec_other hsteady_new rfl hTryFrom hdec hE hnrc }
  · exact Or.inr hcol

private theorem recv_reject_of_odeq (hwf : KeygenSetupWF ks) {c₁ : Nat} {stdin : HwBytes}
    {k_lr : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)} (hstep : StepInvKg interp ks kb t evs accepted)
    (hparty : c.party = ks.alice ∨ c.party = ks.bob) (hbo : BobCallAllowedKg ks t c)
    (hbundle : c.bundle = []) (hin : InputsForKg c (t.dirs c.party) i)
    (hpr_v : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k_lr, seen)])
    (hdeq_d : DirReadEquiv (t.dirs c.party)
      (filesOf (encodeDirForAddrs realPEParams (addrOfParty ks.aliceAddr ks.bobAddr st.party)
        (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)))
    (hc₁ : c₁ ≠ 0)
    (ho : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st stdin (bytesToKey32 c.coins)).files)
      (filesOf i.files)
      (.exited c₁ [] (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st stdin (bytesToKey32 c.coins)).files))
      (.exited code out files)) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := by
  obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_noExtra realPEParams ks.aliceAddr ks.bobAddr
    (cmd := .recv (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (coins := keyToBytes32 (bytesToKey32 c.coins)) (stdin := stdin) hpr_v hklr hdeq_d hin hbundle ho
  exact stepInvKg_rejected_run hwf (hcode ▸ hc₁) hparty hbo hdeq_r hpub_r hstep

private theorem partyInvFor_of_decrypt_accept {p : DY.Participant} {pt stdin msgBody : HwBytes}
    {s : SessionState HwBytes} {k : IdentityKey}
    (hP : PartyInvFor interp realPEParams ks accepted p st (t.dirs p))
    (hsess : st.session = some (x, g_s))
    (hwfSt : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st)
    (hbundle : c.bundle = []) (hin : InputsForKg c (t.dirs p) i)
    (hmy_eq : addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
    (hpr_eq : addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerOfPair ks.alice ks.aliceAddr ks.bobAddr p)
    (hpr_v : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (htrust : st.trusts k = true)
    (htry : SignalMessage.tryFrom protoSignalCodec msgBody = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      parsed .whisper (bytesToKey32 c.coins) g_s.session = (.ok pt, s))
    (hodeq :
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st stdin (bytesToKey32 c.coins)).files)
        (filesOf i.files)
        (pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr
          (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st stdin (bytesToKey32 c.coins))
          (some (some ({ st with peerId := some k, session := some (x, { g_s with session := s }) }, pt))))
        (.exited code out files)) :
    code = 0 ∧ out = pt ∧
    PartyInvFor interp realPEParams ks accepted p
      { st with session := some (x, { g_s with session := s }) } (scrubDir files) := by
  let aA := ks.aliceAddr; let aB := ks.bobAddr
  let st' : PqParty := { st with session := some (x, { g_s with session := s }) }
  have hst'_eq : ({ st with peerId := some k, session := some (x, { g_s with session := s }) } : PqParty) = st' := by
    have hpe : st.peerId = some k := by rw [peerId_eq_of_trusts hP.peerId_eq htrust, hP.peerId_eq]
    cases st; dsimp only [st'] at hpe ⊢; rw [hpe]
  obtain ⟨seen, hklr, _, _⟩ := hP.kyberLastResort_inv
  obtain ⟨hcode, hout, hdeq, hpub⟩ := scrubDir_after_ok_noExtra realPEParams aA aB
    (st := st) (st' := st') (cmd := .recv (addrOfParty aA aB st.party.other))
    (coins := keyToBytes32 (bytesToKey32 c.coins)) (stdin := stdin) (expOut := pt)
    hpr_v rfl hklr (same_paths_of_session_update realPEParams aA aB st st' rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
    hin hbundle
    (by simpa only [hst'_eq, pqxdhExpectedOutcomeFor, pqRecvInputsFor, Option.map_some, observe] using hodeq)
  have hreach := reachablePqxdhSessionFor_of_recv hwfSt hsess htry hdec
  have hP' := partyInvFor_update_session hP htrust hreach
    (by rw [hst'_eq]; simpa only [aA, aB, st', hmy_eq, hpr_eq] using hdeq) hpub
  exact ⟨hcode, hout, by rwa [hst'_eq] at hP'⟩

end RecvSlotHelpers

/-! ## 3. Promote Directory Transitions and Top-Level `recv_prekey_prom_step_explained` -/

/-- Preserves `PartyInvFor` for Bob across a matching-session promote accept updating `stB.session`
from `(x, g_s)` to `(x, { g_s with session := s })`. -/
theorem partyInvFor_of_promote_accept {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg}
    {i : Inputs} {code : Nat} {out pt body : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {s : SessionState HwBytes} {q : PreKeyFields}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) (hbnd : FilesBoundedKg (t.dirs ks.bob)) (hbundle : c.bundle = [])
    (_hcoins : c.coins.length = 32) (hin : InputsForKg c (t.dirs ks.bob) i) (hq : parsePreKey body = some q)
    (htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      q.inner .preKey (bytesToKey32 c.coins) g_s.session = (.ok pt, s))
    (hodeq :
      let rc := bytesToKey32 c.coins
      let idA : IdentityKey := ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
      let st' : PqParty := { stB with peerId := some idA, session := some (x, { g_s with session := s }) }
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc).files)
        (filesOf i.files)
        (pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr
          (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc)
          (some (some (st', pt))))
        (.exited code out files)) :
    let st' : PqParty := { stB with session := some (x, { g_s with session := s }) }
    code = 0 ∧ out = pt ∧
    PartyInvFor interp realPEParams ks accepted ks.bob st' (scrubDir files) := by
  have hbp : stB.party = .B := by simpa [Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf, hwf.1.symm] using hB.party_eq
  exact partyInvFor_of_decrypt_accept hB hsess (wfPqFor_of_partyInvFor_cap hwf hB hbnd) hbundle hin
    (by simp [hbp, addrOfParty, addrOfPair, hwf.1.symm])
    (by simp [hbp, addrOfParty, peerOfPair, hwf.1.symm])
    (by simp [hbp, addrOfParty]; exact hwf.2.1.1) htrust (parsePreKey_props hq).2.2.1
    (tryDecryptFromRecord_ok_msgType_and_ppk _ _ _ _ _ .whisper _ _ _ _ hdec).1 hodeq

/-- Updates `PqDirInvFor` and projects `t'.records` across a Bob matching-session promote accept. -/
theorem pqDirInvFor_of_promote_accept {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg}
    {pt : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {s : SessionState HwBytes}
    (hdir : PqDirInvFor interp realPEParams ks t accepted) (hbob : c.party = ks.bob) (hbo_f : t.bobOff = false)
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c) (hB' : PartyInvFor interp realPEParams ks accepted ks.bob
      { stB with session := some (x, { g_s with session := s }) } (scrubDir files)) :
    let t' := t.after ks c 0 pt files
    PqDirInvFor interp realPEParams ks t' accepted ∧ t'.bobOff = false ∧
    t'.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) { g_s with session := s }) ∧
    ∀ p, p ≠ ks.bob → t'.records ks p = t.records ks p := by
  have hbo' : (t.after ks c 0 pt files).bobOff = false := by rw [after_bobOff_of_not_preKeyNoMatchKg hnot_nm, hbo_f]
  have hB'_t : PartyInvFor interp realPEParams ks accepted ks.bob
      { stB with session := some (x, { g_s with session := s }) } ((t.after ks c 0 pt files).dirs ks.bob) := by
    simpa [CliTurnKg.after, hbob] using hB'
  exact ⟨pqDirInvFor_update_party hwf hdir (fun h => by rw [hbo_f] at h; cases h) (Or.inr hbob)
    (hbo'.trans hbo_f.symm) (hbob.symm ▸ hB') (fun hca => absurd (hca.symm.trans hbob) hwf.1),
    hbo', by simpa using records_of_partyInvFor hwf hB'_t,
    fun p hp => by unfold CliTurnKg.records CliTurnKg.after; simp [hbob, hp]⟩

/-- Shared direct-`ExplainsKeygen` post-boot matching-session pre-key promote `recv` slot for
arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem recv_prekey_prom_step_explained {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hpost : PostBootCliCorrectFor Rel)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hstep : StepInvKg interp ks kb t evs accepted) (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wirePrekeyTag :: body)
    (hin : InputsForKg c (t.dirs c.party) i) (hrun : Rel i (some (.exited code out files)))
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) (hq : parsePreKey body = some q) (hmatch_q : PqFieldsMatch x g_s q) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp)
        g ss vis evs (runEventOfKg c (some (code, out))) := by
  let W := realPEParams; let aA := ks.aliceAddr; let aB := ks.bobAddr
  obtain ⟨hcoins_raw, hsb, hbnd, hbo, hvc_body⟩ := hvc
  rw [hcmd] at hcoins_raw hvc_body
  have hcoins : c.coins.length = 32 := hcoins_raw
  obtain ⟨_, hpeer_eq, hbundle, hvc_recv⟩ := hvc_body
  have hbndB : FilesBoundedKg (t.dirs ks.bob) := hbob ▸ hbnd
  have hbo_f : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hbob (hbo h)
  have hin_bob : InputsForKg c (t.dirs ks.bob) i := hbob ▸ hin
  have hwfSt := wfPqFor_of_partyInvFor_cap hwf hB hbndB
  obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair hB.party_eq
  have hpr_v : ValidCliAddress (addrOfParty aA aB stB.party.other) := by
    rw [hpr_eq]; simp [peerOfPair, hwf.1.symm]; exact hwf.2.1.1
  have hdeq_d : DirReadEquiv (t.dirs ks.bob)
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB stB.party) (addrOfParty aA aB stB.party.other) stB)) := by
    simpa only [W, aA, aB, hmy_eq, hpr_eq] using hB.dir_read_equiv
  obtain ⟨seen, hklr, _, _⟩ := hB.kyberLastResort_inv
  let rc : BitVec 256 := bytesToKey32 c.coins
  have hcmd_p : c.cmd = .recv (addrOfParty aA aB stB.party.other) := by rw [hcmd, hpeer_eq, hbob, hpr_eq]
  have hfs := (fsReadEquiv_pqRecvInputsFor_of_inputsForKg W aA aB
    hpr_v hklr hdeq_d hin_bob hcmd_p hbundle hstdin (keyToBytes32_bytesToKey32 hcoins).symm).2
  have hin_v := inputsFsValid_of_inputsForKg hin_bob (fun _ _ h => by rw [hcmd] at h; cases h)
  have hargv : i.argv = (pqRecvInputsFor W aA aB stB (wirePrekey :: body) rc).argv := by rw [hin_bob.1, hcmd_p]; rfl
  have hstdin_eq : i.stdin = (pqRecvInputsFor W aA aB stB (wirePrekey :: body) rc).stdin := by rw [hin_bob.2.2.1, hstdin]; rfl
  have hlen_stdin : (wirePrekey :: body).length < 2 ^ 32 := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb; rw [hcmd] at hsb
    exact hstdin ▸ hsb.2.1 (by rw [hstdin]; simp [wirePrekeyTag, wireWhisperTag])
  have hlen_body : body.length < 2 ^ 32 := by simp only [List.length_cons] at hlen_stdin; omega
  have hrej := fun {c₁} => recv_reject_of_odeq (c₁ := c₁) (out := out) (stdin := wirePrekey :: body)
    (code := code) (files := files) hwf hstep (Or.inr hbob) hbo hbundle hin hpr_v hklr (hbob.symm ▸ hdeq_d)
  by_cases hover : (wirePrekey :: body).length > stdinCapBytes
  · exact Or.inl (hrej (by omega) (hpost.recvOverStdinCap aA aB hwf.2.1 stB body rc
      i code out files hwfSt hlen_stdin hover hin_v hargv hstdin_eq hfs hrun))
  · have hodeq := hpost.recvPrekeyMatching aA aB hwf.2.1 stB x g_s body q rc
      i code out files hwfSt hsess hlen_body (Nat.le_of_not_lt hover) hq hmatch_q hin_v hargv hstdin_eq hfs hrun
    unfold pqRecvMatchingFieldsModelFor at hodeq; dsimp only at hodeq
    by_cases htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true
    · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
      by_cases hrem : g_s.session.remoteIdentity = some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
      · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte] at hodeq
        cases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParamsFor W aA aB).expectedAddrs g_s.party) q.inner .preKey rc g_s.session with
        | mk res s =>
          rw [hdec] at hodeq
          cases res with
          | error e => cases e with | panic => exact False.elim hodeq | _ => exact Or.inl (hrej (by omega) hodeq)
          | ok pt =>
            obtain ⟨hcode0, hout_pt, hB'⟩ := partyInvFor_of_promote_accept hwf hB hsess hbndB hbundle hcoins
              hin_bob hq htrust hdec hodeq
            subst hcode0; subst hout_pt
            have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
              simpa [hsess] using records_of_partyInvFor hwf hB
            have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 :=
              hbndB _ _ (by simpa [hsess] using dir_sessionPathOfPair_of_partyInvFor hwf hB)
            have hnot_nm := (not_preKeyNoMatchKg_of_pqFieldsMatch hstdin hq hrecB rfl hlen31 hmatch_q).2
            obtain ⟨hdir', _, _, _⟩ := pqDirInvFor_of_promote_accept hwf hstep.dirInv hbob hbo_f hnot_nm hB'
            have hdec_w := (tryDecryptFromRecord_ok_msgType_and_ppk _ _ _ _ _ .whisper _ _ _ _ hdec).1
            have habk_evs : activeBobBaseKeyKg ks evs = some (q.baseKey.take 33) := by
              rw [hstep.bobActiveBk.2 (sessionToRecordRecPending (pqSession x g_s))
                (by rw [hrecB, encodeRecordX_eq_recordBytesPending_of_wfPqFor hwfSt hsess])]
              exact congrArg some (by simpa [sessionToRecordRecPending,
                Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, pqSession] using hmatch_q.1)
            have hact_eq : activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
                activeBobBaseKeyKg ks evs := by
              rw [habk_evs]; unfold activeBobBaseKeyKg; rw [List.foldl_append]
              simp [nextBobBaseKeyKg, runEventOfKg, runInputKg, hbob, hcmd, hstdin, (parsePreKey_props hq).2.2.2]
            have hactive : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs) q :=
              ⟨habk_evs, (pqSession_sessionVersion_of_wfPqFor hwfSt hsess ▸ hmatch_q.2).symm⟩
            have hik_eq := identityKey_take33_of_trusts_bob hmatch hwf
              (by simpa [peerIkSecOf_bob hwf.1] using hB.peerId_eq) hq htrust
            have hpqh : PqFromHonestKg t.sent q.message := hvc_recv.elim
              (fun ⟨_, _, hwh, _⟩ => absurd (List.cons.inj (hstdin.symm.trans hwh)).1 (by decide))
              (fun ⟨_, _, hfor⟩ => hfor q (by rw [hstdin]; exact (parsePreKey_props hq).2.2.2))
            exact finish_signalMsg_accept hcontracts hmatch hwf hstep hcmd hcoins hbo hnot_nm
              (hbob.symm ▸ hB) hsess hwfSt (hbob.symm ▸ hB') hdir' (parsePreKey_props hq).2.2.1 hdec_w hpqh
              (Or.inr ⟨rfl, by simp [runEventOfKg, hbob], q,
                by simp only [runEventOfKg, runInputKg, hcmd, hstdin]; exact (parsePreKey_props hq).2.2.2,
                rfl, hactive, hik_eq⟩) hact_eq
      · simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte] at hodeq; exact Or.inl (hrej (by omega) hodeq)
    · simp only [Bool.eq_false_iff.mpr htrust, Bool.not_false, ↓reduceIte] at hodeq; exact Or.inl (hrej (by omega) hodeq)

/-! ## 4. Top-Level Whisper `recv` Slot (`recv_whisper_step_explained`) -/

/-- Shared direct-`ExplainsKeygen` whisper `recv` slot for arbitrary `0 ≤ nA, nB ≤ 100` and
arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem recv_whisper_step_explained {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hext : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks) (hpost : PostBootCliCorrectFor Rel)
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hinv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wireWhisperTag :: body) (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out))) := by
  let W := realPEParams; let aA := ks.aliceAddr; let aB := ks.bobAddr
  obtain ⟨hcoins_raw, hsb, hbnd, hbo, hvc_body⟩ := hvc
  rw [hcmd] at hcoins_raw hvc_body
  have hcoins : c.coins.length = 32 := hcoins_raw
  have hlen_body : body.length < 2 ^ 32 := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb; rw [hcmd] at hsb; exact hsb.1 body hstdin
  obtain ⟨hparty, hpeer_eq, hbundle, hvc_case⟩ := hvc_body
  obtain ⟨st, hP, hmy_eq, hpr_eq, hpr_v, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
    caller_ctx_of_pqDirInvFor hwf hinv.dirInv hbnd hbo hparty
  let rc : BitVec 256 := bytesToKey32 c.coins
  have hcmd_p : c.cmd = .recv (addrOfParty aA aB st.party.other) := by rw [hcmd, hpeer_eq, hpr_eq]
  have hfs := (fsReadEquiv_pqRecvInputsFor_of_inputsForKg W aA aB
    hpr_v hklr hdeq_d hin hcmd_p hbundle hstdin (keyToBytes32_bytesToKey32 hcoins).symm).2
  have hodeq := hpost.recvWhisper aA aB hwf.2.1 st body rc i code out files hwf_st hlen_body
    (inputsFsValid_of_inputsForKg hin (fun _ _ h => by rw [hcmd] at h; cases h))
    (by rw [hin.1, hcmd_p]; rfl) (by rw [hin.2.2.1, hstdin]; rfl) hfs hrun
  have hrej := fun {c₁} => recv_reject_of_odeq (c₁ := c₁) (out := out) (stdin := wireWhisper :: body)
    (code := code) (files := files) hwf hinv hparty hbo hbundle hin hpr_v hklr hdeq_d
  by_cases hover : (wireWhisper :: body).length > stdinCapBytes
  · simp only [hover, ↓reduceIte] at hodeq; exact Or.inl (hrej (by omega) hodeq)
  · simp only [hover, ↓reduceIte] at hodeq; unfold pqRecvWhisperModelFor at hodeq
    rcases hsess : st.session with _ | ⟨x, g_s⟩ <;> rw [hsess] at hodeq; · exact Or.inl (hrej (by omega) hodeq)
    dsimp only at hodeq
    rcases hTryFrom : SignalMessage.tryFrom protoSignalCodec body with _ | parsed <;> rw [hTryFrom] at hodeq
    · exact Or.inl (hrej (by omega) hodeq)
    dsimp only at hodeq; unfold pqxdhSessionDecryptModelFor at hodeq
    rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFor W aA aB).expectedAddrs g_s.party) parsed .whisper rc g_s.session with
      ⟨e | pt, s'⟩ <;> rw [hdec] at hodeq
    · cases e with | panic => exact False.elim hodeq | _ => exact Or.inl (hrej (by omega) hodeq)
    dsimp only at hodeq
    rcases hrem : s'.remoteIdentity with _ | k <;> rw [hrem] at hodeq; · exact Or.inl (hrej (by omega) hodeq)
    dsimp only at hodeq
    by_cases htrust : st.trusts k = true
    · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
      obtain ⟨hcode0, hout_pt, hP'⟩ := partyInvFor_of_decrypt_accept hP hsess hwf_st hbundle hin
        hmy_eq hpr_eq hpr_v htrust hTryFrom hdec hodeq
      subst hcode0; subst hout_pt
      have hnot_nm : ¬ PreKeyNoMatchKg ks t c := fun ⟨_, _, hnw, _⟩ => hnw (by simp [hstdin])
      have hdirInv' := pqDirInvFor_update_party hwf hinv.dirInv hbo hparty
        (after_bobOff_of_not_preKeyNoMatchKg hnot_nm 0 out files) hP' (fun _ => rfl)
      have hHon : PqFromHonestKg t.sent body := by
        rcases hvc_case with ⟨_, _, hwh, hhon⟩ | ⟨hcb, hnw | hnone, _⟩
        · rw [hstdin] at hwh; cases (List.cons.inj hwh).2; exact hhon
        · exact absurd (by simp [hstdin]) hnw
        · rw [← hcb, records_of_partyInvFor hwf hP, hsess] at hnone; cases hnone
      have hact_eq : activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
          activeBobBaseKeyKg ks evs := by
        rw [activeBobBaseKeyKg_snoc_run]; unfold nextBobBaseKeyKg
        have hpw : parsePreKeyWire (wireWhisperTag :: body) = none := by
          unfold parsePreKeyWire; simp [show wireWhisperTag ≠ wirePrekeyTag by decide]
        simp only [runEventOfKg, hcmd, show runInputKg c = wireWhisperTag :: body by simp [runInputKg, hcmd, hstdin], hpw]
        split <;> rfl
      exact finish_signalMsg_accept hext hmatch hwf hinv hcmd hcoins hbo hnot_nm hP hsess hwf_st hP' hdirInv'
        hTryFrom hdec hHon (Or.inl ⟨rfl, by simp [runEventOfKg, runInputKg, hcmd, hstdin]⟩) hact_eq
    · simp only [Bool.eq_false_iff.mpr htrust, Bool.not_false, ↓reduceIte] at hodeq; exact Or.inl (hrej (by omega) hodeq)

end Symbolic.Proofs.Keygen.SlotRecvProm
