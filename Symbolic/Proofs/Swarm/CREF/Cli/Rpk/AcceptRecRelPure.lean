/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac

/-!
# Trace Lemmas for Bob's Pre-Key Session Start

Expresses `bobStartTr` as `decTailTr` over `bobStartPreSkipTr`, establishes skipped-key and
receiver-key freshness properties across `bobStartTr`, and reduces `PureTRRecordStateInv` for a
`bobStart` move to `RpkRecRel` and `TRKeyShape`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi

/-- Every `.send m` event in `acc` has length `< 2 ^ 64`. -/
@[expose] def TR.SendsFit (acc : List DY.Libsignal.HwEvents.MachineEvent) : Prop :=
  ∀ m : HwBytes, .send m ∈ acc → m.length < 2 ^ 64

theorem TR.sendsFit_nil : TR.SendsFit [] := fun _ h => nomatch h

theorem TR.sendsFit_append {acc₁ acc₂ : List DY.Libsignal.HwEvents.MachineEvent}
    (h₁ : TR.SendsFit acc₁) (h₂ : TR.SendsFit acc₂) : TR.SendsFit (acc₁ ++ acc₂) :=
  fun m hm => (List.mem_append.mp hm).elim (h₁ m) (h₂ m)

/-- Hardware-independent counterpart of `AliceInitPending` for an unacknowledged initiator pre-key
session. -/
@[expose] def PureAliceInitPending (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (rec : HwBytes) : Prop :=
  ∃ (sess : Session (List (BitVec 8))) (sc : SenderChain) (remote : IdentityKey)
    (items : PendingPreKey) (kpk : PendingKyberPreKey) (st : TripleRatchet.TRState)
    (stateIdx ekIdx ctIdx : Nat) (ek ct : DY.Bytes),
    TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec sess ∧
    TR.Pure.slots_RecordInScopeP ⟨some sess⟩ ∧
    TR.Pure.slots_RecordScopeP TR.Pure.slots_NonEmptyV1Q ⟨some sess⟩ ∧
    ((PersistentLocalState.getLocalState r.alice stateIdx : Traceful TripleRatchet.TRState).run
      (runTraceMoves r ms)).1 = some st ∧
    TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) stateIdx = true ∧
    st.initiator = true ∧ st.peer = r.bob ∧
    (runTraceMoves r ms).getMessageSentAt ekIdx = some ek ∧
    (runTraceMoves r ms).getMessageSentAt ctIdx = some ct ∧
    sess.localRegistrationId = r.regIdA ∧
    sess.state.sessionVersion = 4#32 ∧
    sess.state.previousCounter = st.pn.toBitVec ∧
    sess.state.localIdentity.serialize = gamma interpretation S g st.myIk ∧
    sess.state.remoteIdentity = some remote ∧
    remote.serialize = gamma interpretation S g st.peerIk ∧
    sess.state.senderChain = some sc ∧
    sc.ratchetKey.publicKey.bytes.toList = gamma interpretation S g (DY.DiffieHellman.dhPk st.dhs) ∧
    CryptoGames.HMAC.keyToBytes32 sc.chainKey.key = gamma interpretation S g st.cks ∧
    sc.chainKey.index = st.ns.toBitVec ∧
    sess.pendingPreKey = some items ∧
    items.timestamp = 0#64 ∧
    items.baseKey.serialize = ecKey (gamma interpretation S g ek) ∧
    sess.pendingKyberPreKey = some kpk ∧
    kpk.ciphertext = kyberKey (gamma interpretation S g ct) ∧
    sess.state.pqRatchetState = gamma interpretation S g st.spqr ∧
    ∃ recR : RecordRec, rec = recordBytes recR ∧ TR.StateRel interpretation S g st recR ∧
      TR.TRKeyShape interpretation S g st ∧
      (∀ c ∈ recR.current.receiverChains, c.messageKeys = []) ∧
      (recR.current.receiverChains.map ChainRec.senderRatchetKey).Nodup

/-- Every `RecordRec` encoding of Bob's stored session record has `pendingKyberPreKey = none`. -/
@[expose] def PureBobKyberNone (r : ProtocolSetup) (records : Participant → Option HwBytes) : Prop :=
  ∀ rr : RecordRec, records r.bob = some (recordBytes rr) → rr.current.pendingKyberPreKey = none

/-- Parameter bundle of canonicality, receive-simulation, and token predicates for
`PureTRRecordStateInv`. -/
structure TR.PureTRSlots where
  canon : Participant → HwBytes → Prop
  recvSim : Ghost → List Move → Prop
  tok : Unit → Prop

/-- Hardware-independent Triple Ratchet session-record invariant over `TR.PureTRSlots`. -/
@[expose] def TR.PureTRRecordStateInv (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (Z : TR.PureTRSlots) (g : Ghost) (ms : List Move) (records : Participant → Option HwBytes) : Prop :=
  ∀ p b, records p = some b → (p = r₀.alice ∨ p = r₀.bob) ∧
    ∃ (rec : RecordRec) (st : TripleRatchet.TRState) (stateIdx : Nat), b = recordBytes rec ∧
      ((PersistentLocalState.getLocalState p stateIdx : Traceful TripleRatchet.TRState).run
        (runTraceMoves r₀ ms)).1 = some st ∧
      TripleRatchet.isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true ∧
      TR.StateRel interpretation S g st rec ∧
      (∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ pk rIdx srcIdx skIdx seed,
          (runTraceMoves r₀ ms).EventLoggedAt
            (TripleRatchet.TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed
              rIdx srcIdx) skIdx ∧
          !TripleRatchet.skippedKeyUsedB (runTraceMoves r₀ ms) skIdx ∧
          !TripleRatchet.receiverKeyUsedB (runTraceMoves r₀ ms) (st.sessionInfo p) seed (UInt32.ofBitVec k.1) rIdx ∧
          gamma interpretation S g seed = k.2 ∧
          c.senderRatchetKey = TR.serializedKey (gamma interpretation S g pk) ∧
          (TripleRatchet.findRecvChain st.toDRState.recv pk).isSome = true) ∧
      (b.length < 2 ^ 32 - 2 ^ 20 → Z.canon p b) ∧
      TR.TRKeyShape interpretation S g st ∧
      ((rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
        (∀ c ∈ rec.current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
        ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1)

@[expose] def pureTrSlots (r : ProtocolSetup) : TR.PureTRSlots where
  canon := TR.PureTRRecordCanon r
  recvSim := fun _ _ => True
  tok := fun _ => True

/-- Active-session record relation: either steady-state `PureTRRecordStateInv` or Alice's pending
pre-key session. -/
@[expose] def PureCRecRel (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (p : Participant) (b : HwBytes) : Prop :=
  TR.PureTRRecordStateInv interp r S (pureTrSlots r) g ms (fun q => if q = p then some b else none) ∨
    (p = r.alice ∧ PureAliceInitPending interp r S g ms b)

/-- Archived-session record relation: non-empty `previous` sessions with a valid active `current`
session. -/
@[expose] def PureCPrevRel (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (p : Participant) (b : HwBytes) : Prop :=
  ∃ rr : RecordRec, b = recordBytes rr ∧ rr.previous ≠ [] ∧
    PureCRecRel interp r S g ms p (recordBytes { rr with previous := [] })

@[expose] def PureCRecRelH (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (p : Participant) (b : HwBytes) : Prop :=
  PureCRecRel interp r S g ms p b ∨ PureCPrevRel interp r S g ms p b

/-- Per-explanation invariant combining `PureCRecRelH`, `CBook`, `CHist`, and `RoleSnapshots`. -/
@[expose] def PureCRelAt (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (records : Participant → Option HwBytes)
    (sent accepted : List HwBytes) (acc : List MachineEvent) : Prop :=
  (∀ p b, records p = some b → (p = r.alice ∨ p = r.bob) ∧ b ≠ [] ∧ PureCRecRelH interp r S g ms p b) ∧
  CBook interp r S g ms sent accepted acc ∧
  CHist interp r S g ms ∧
  RoleSnapshots r (runTraceMoves r ms)

/-- Trace and record invariant over `(records, sent, accepted, acc)` quantified over all `Clean`
explanations. -/
structure PureCRel (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (records : Participant → Option HwBytes)
    (sent accepted : List HwBytes) (acc : List MachineEvent) : Prop where
  oooAll   : COooAll records
  sendsFit : TR.SendsFit acc
  bka      : BobRecordBaseKeyInAccepted r records accepted
  bkn      : PureBobKyberNone r records
  clean    : ∀ g ms, Clean interp r S who ok g ms acc → PureCRelAt interp r S g ms records sent accepted acc ∧
    BobRecordBaseKeyInSession interp r S g ms records

end

section

open DY.Libsignal.TripleRatchet (TRState RecvChain SessionInfo TRSignalMsg chainKeyAt
  isCurrentSnapshot skippedKeyUsedB receiverKeyUsedB)
open DY.Libsignal.TripleRatchet.TREvent (SkippedKeyStored)
open CryptoProofLib.Refinement (ExternInterpretation)

cref_open

/-- After `Move.bobStart`, `rpkR_finalSt w` is stored as Bob's current local state snapshot. -/
theorem rpkR_final_current {r : ProtocolSetup} {ms : List Move} {b a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {shown : Nat}
    (w : BobStartOk (runTraceMoves r ms) b a kh regA mh pqIdx spqrMsgIdx) :
    ∃ stateIdx, ((PersistentLocalState.getLocalState b stateIdx : Traceful TRState).run
        (runTraceMoves r (ms ++ [.bobStart b a kh regA mh pqIdx spqrMsgIdx shown]))).1 =
        some (rpkR_finalSt w) ∧
      isCurrentSnapshot (runTraceMoves r (ms ++ [.bobStart b a kh regA mh pqIdx spqrMsgIdx shown]))
        stateIdx = true := by
  obtain ⟨tr₀, htr⟩ := rpkR_bobStartTr_last w
  exact ⟨tr₀.length,
    by rw [TR.runTrace_snoc, w.next_eq, htr]; exact TR.RecvDec.getLocalState_append_stEntry_at_length _ _ _,
    by rw [TR.runTrace_snoc, w.next_eq, htr]; exact TR.RecvDec.isCurrentSnapshot_append_stEntry_at_length _ _ _⟩

/-- Per-record relation between an encoded `RecordRec` `bytes` and `TRState` `st` on `tr`:
`TR.StateRel`, logged and unused skipped message keys, and `Nodup` receiver chains. -/
@[expose] def RpkRecRel (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (p : Participant) (st : TRState) (bytes : HwBytes) : Prop :=
  ∃ rec : RecordRec, bytes = recordBytes rec ∧ TR.StateRel interpretation S g st rec ∧
    (∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ pk rIdx srcIdx skIdx seed,
      tr.EventLoggedAt (SkippedKeyStored (st.sessionInfo p) pk
          (UInt32.ofBitVec k.1) seed rIdx srcIdx) skIdx ∧
        !skippedKeyUsedB tr skIdx ∧
        !receiverKeyUsedB tr (st.sessionInfo p) seed (UInt32.ofBitVec k.1) rIdx ∧
        gamma interpretation S g seed = k.2 ∧
        c.senderRatchetKey = TR.serializedKey (gamma interpretation S g pk) ∧
        (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome = true) ∧
    ((rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c ∈ rec.current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1)

namespace CliPure

open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (decTailTr)

/-- Reduces `PureTRRecordStateInv` for Bob's singleton record after a `bobStart` move to
`RpkRecRel` and `TRKeyShape` on `rpkR_finalSt`. -/
theorem rpkR_pureTieRec_reduce {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {Z : TR.PureTRSlots} {g : Ghost} {ms : List Move} {m : Move}
    {bytes : HwBytes} (hbs : BobStartBy r.bob m)
    (hcanon : bytes.length < 2 ^ 32 - 2 ^ 20 → Z.canon r.bob bytes)
    (hcore : ∀ a kh regA mh pqIdx spqrMsgIdx shown,
      m = .bobStart r.bob a kh regA mh pqIdx spqrMsgIdx shown →
      ∃ w : BobStartOk (runTraceMoves r ms) r.bob a kh regA mh pqIdx spqrMsgIdx,
        RpkRecRel interpretation S g (runTraceMoves r (ms ++ [m])) r.bob (rpkR_finalSt w) bytes ∧
        TR.TRKeyShape interpretation S g (rpkR_finalSt w)) :
    TR.PureTRRecordStateInv interpretation r S Z g (ms ++ [m])
      (fun q => if q = r.bob then some bytes else none) := by
  cases m with
  | bobStart p a kh regA mh pqIdx spqrMsgIdx shown =>
    have hp : p = r.bob := hbs; subst hp
    obtain ⟨w, ⟨rec, hb, hrel, hsk, hnd⟩, hks⟩ := hcore a kh regA mh pqIdx spqrMsgIdx shown rfl
    intro q b' hq
    by_cases hqb : q = r.bob
    · subst hqb; simp only [ite_true] at hq; cases hq
      obtain ⟨stateIdx, hget, hcur⟩ := rpkR_final_current (shown := shown) w
      exact ⟨Or.inr rfl, rec, rpkR_finalSt w, stateIdx, hb, hget, hcur, hrel, hsk, hcanon, hks, hnd⟩
    · simp only [hqb, ite_false] at hq; cases hq
  | _ => exact False.elim hbs

private theorem rpkRR_logSkippedKeysTr_eq (s : SessionInfo) (pk : DY.Bytes)
    (rIdx sourceStateIdx : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) :
    TR.RecvDec.logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr =
      TR.RecvDecStep.logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr := by
  induction k generalizing ck n tr with
  | zero => rfl
  | succ k ih =>
    unfold TR.RecvDec.logSkippedKeysTr TR.RecvDecStep.logSkippedKeysTr; exact ih _ _ _

open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep in
theorem rpkRR_skipped_T3 (tr : ExecTrace) (hreach : tr.Reachable reachability)
    (b a : Participant) (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg)
    (c' : RecvChain) (spqr' key seed pqSalt m : DY.Bytes)
    {j : Nat} (hj : j < msg.counter.toNat) :
    let st := bobRatchetedSt a o.ikB o.ikA o.keys o.spkSk msg.ratchetKey (randTerm tr.length 32)
    let c := bobRatchetedChain o.keys msg.ratchetKey o.spkSk
    let tr_hs := bobStartPreSkipTr tr b a o msg key
    let seedj := (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt c.chainKey j)).2
    let trF := bobStartTr tr b a o msg c' spqr' key seed pqSalt m
    receiverKeyUsedB tr (st.sessionInfo b) seedj (UInt32.ofNat j) 2 = false →
    trF.EventLoggedAt (SkippedKeyStored (st.sessionInfo b) msg.ratchetKey
          (UInt32.ofNat j) seedj 2 (tr_hs.length + msg.counter.toNat + 2))
        (tr_hs.length + j) ∧
      skippedKeyUsedB trF (tr_hs.length + j) = false ∧
      receiverKeyUsedB trF (st.sessionInfo b) seedj (UInt32.ofNat j) 2 = false := by
  intro st c tr_hs seedj trF hfresh
  have htr_eq : trF = decTailTr tr_hs b (tr_hs.length + (msg.counter.toNat - c.index.toNat) + 2)
      st c c' msg.ratchetKey seed pqSalt m spqr' msg.counter := by
    unfold trF bobStartTr decTailTr; dsimp only
    rw [(TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2, rpkRR_logSkippedKeysTr_eq]
  have hlen : tr.length ≤ tr_hs.length := by
    unfold tr_hs bobStartPreSkipTr; dsimp only
    cases o.opk <;> (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [htr_eq]
    simpa [c, seedj, bobRatchetedChain] using hsk'_decTailTr_of_new_exact_tr tr_hs b
      (tr_hs.length + (msg.counter.toNat - c.index.toNat) + 2) st c c' msg.ratchetKey seed pqSalt m
      spqr' msg.counter (j := j) (by simpa [c, bobRatchetedChain] using hj)
  · rw [htr_eq, skippedKeyUsedB_decTailTr]
    have hpre : skippedKeyUsedB tr_hs (tr_hs.length + j) = skippedKeyUsedB tr (tr_hs.length + j) := by
      unfold tr_hs bobStartPreSkipTr; dsimp only
      rw [skippedKeyUsedB_append_non_tr_a2 _ _ rfl,
          skippedKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ h => by cases h),
          skippedKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ h => by cases h),
          skippedKeyUsedB_append_non_tr_a2 _ _ rfl]
      cases o.opk <;> dsimp only <;>
        repeat rw [skippedKeyUsedB_append_non_tr_a2 _ _ rfl]
    rw [hpre]
    exact TR.skippedKeyUsedB_of_ge_length_tr hreach (Nat.le_trans hlen (Nat.le_add_right _ _))
  · rw [htr_eq, receiverKeyUsedB_decTailTr]
    have hpre : receiverKeyUsedB tr_hs (st.sessionInfo b) seedj (UInt32.ofNat j) 2 =
        receiverKeyUsedB tr (st.sessionInfo b) seedj (UInt32.ofNat j) 2 := by
      unfold tr_hs bobStartPreSkipTr; dsimp only
      rw [receiverKeyUsedB_append_non_tr_a2 _ _ rfl,
          receiverKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ _ _ _ _ h => by cases h),
          receiverKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ _ _ _ _ h => by cases h),
          receiverKeyUsedB_append_non_tr_a2 _ _ rfl]
      cases o.opk <;> dsimp only <;>
        repeat rw [receiverKeyUsedB_append_non_tr_a2 _ _ rfl]
    rw [hpre, hfresh, Bool.false_or, decide_eq_false_iff_not]
    rintro ⟨-, -, hcnt, -⟩
    have h1 := congrArg UInt32.toNat hcnt
    have h2 : (UInt32.ofNat j).toNat = j % 2 ^ 32 := UInt32.toNat_ofNat
    have h3 := msg.counter.toNat_lt
    omega

theorem rpkRR_skipped_T3_run {r : ProtocolSetup} {ms : List Move} {b a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} (shown : Nat)
    (w : BobStartOk (runTraceMoves r ms) b a kh regA mh pqIdx spqrMsgIdx)
    (hreach : (runTraceMoves r ms).Reachable reachability) {j : Nat} (hj : j < w.msg.counter.toNat) :
    let seedj := (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
      (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
    let trF := runTraceMoves r (ms ++ [.bobStart b a kh regA mh pqIdx spqrMsgIdx shown])
    receiverKeyUsedB (runTraceMoves r ms) ((rpkR_finalSt w).sessionInfo b) seedj
      (UInt32.ofNat j) 2 = false →
    ∃ skIdx srcIdx, trF.EventLoggedAt (SkippedKeyStored ((rpkR_finalSt w).sessionInfo b)
            w.msg.ratchetKey (UInt32.ofNat j) seedj 2 srcIdx) skIdx ∧
        skippedKeyUsedB trF skIdx = false ∧
        receiverKeyUsedB trF ((rpkR_finalSt w).sessionInfo b) seedj (UInt32.ofNat j) 2 = false := by
  intro seedj trF hfresh
  have htr : trF = bobStartTr (runTraceMoves r ms) b a w.out w.msg w.c' w.spqr' w.key w.seed
      w.pqSalt w.m := by
    show runTraceMoves r (ms ++ [_]) = _; rw [TR.runTrace_snoc, w.next_eq]
  rw [htr]
  exact ⟨_, _, rpkRR_skipped_T3 (runTraceMoves r ms) hreach b a w.out w.msg w.c' w.spqr' w.key
    w.seed w.pqSalt w.m hj hfresh⟩

end CliPure

end

end Symbolic.Swarm.CREF
