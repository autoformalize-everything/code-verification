/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.TR.PureSessionBounds -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.RngG.R3ModelInv
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Swarm.CREF.Grow.Defs

/-!
# Returned Record and Message of Accepting Pre-Key Receive

Defines Bob's post-handshake session record `bobNewSession` and proves sender-key clamping
preservation and record canonicality for an accepting `session_recv_prekey` call.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

open CryptoVerification.E2E.Record (encSession encodeRecord lenField)
open DY.Libsignal.TripleRatchet.Refinement (clamp)

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet

/-- Bob's session record after an accepting `session_recv_prekey` call. -/
abbrev bobNewSession (st' : SessionState HwBytes) (aliceBaseBytes : HwBytes)
    (f248 regIdB : BitVec 32) : Session HwBytes :=
  { state := st', pendingPreKey := none, pendingKyberPreKey := none,
    aliceBaseKey := aliceBaseBytes, remoteRegistrationId := f248,
    localRegistrationId := regIdB }

section PureSenderClamp

@[local simp] private theorem rpk_exec_get {σ : Type} (s : σ) :
    Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
@[local simp] private theorem rpk_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
@[local simp] private theorem rpk_exec_pure {σ α : Type} (a : α) (s : σ) :
    Mut.exec (pure a) s = (.ok a, s) := rfl
@[local simp] private theorem rpk_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ PUnit) s = (.ok (), f s) := rfl
@[local simp] private theorem rpk_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r) s = (r, s) := by cases r <;> rfl
@[local simp] private theorem rpk_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; change (ExceptT.run (m >>= f)).run s = _
  rw [ExceptT.run_bind]; simp only [StateT.run_bind]
  rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl

private theorem rpk_takeSkippedKey_sc (their : PublicKey) (ctr : BitVec 32) (r : RatchetState) :
    (Mut.exec (RatchetState.takeSkippedKey their ctr) r).2.senderChain = r.senderChain := by
  unfold RatchetState.takeSkippedKey
  rcases h1 : r.findReceiverChainIndex their with _ | ci
  · simp [h1]
  · rcases h2 : r.receiverChains[ci]? with _ | c
    · simp [h1, h2]
    · rcases h3 : c.messageKeys.findIdx? (fun mk => mk.counter == ctr) with _ | pos
      · simp [h1, h2, h3]
      · rcases h4 : c.messageKeys[pos]? with _ | key <;> simp [h1, h2, h3, h4]

private theorem rpk_storeSkippedKey_sc (their : PublicKey) (key : MessageKeyGenerator)
    (r : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) r).2.senderChain = r.senderChain := by
  unfold RatchetState.storeSkippedKey
  rcases h1 : r.findReceiverChainIndex their with _ | ci
  · simp [h1]
  · rcases h2 : r.receiverChains[ci]? with _ | c <;> simp [h1, h2]

private theorem rpk_setReceiverChainKey_sc (their : PublicKey) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.senderChain = r.senderChain := by
  unfold RatchetState.setReceiverChainKey
  rcases h1 : r.findReceiverChainIndex their with _ | ci
  · simp [h1]
  · rcases h2 : r.receiverChains[ci]? with _ | c <;> simp [h1, h2]

private theorem rpk_advanceChain_sc (F : ShaCompress) (their : PublicKey) (ctr : BitVec 32)
    (fuel : Nat) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.advanceChain F their ctr fuel ck) r).2.senderChain = r.senderChain := by
  induction fuel generalizing ck r with
  | zero => rfl
  | succ fuel ih =>
    unfold RatchetState.advanceChain; split
    · rw [rpk_exec_bind]
      have h1 := rpk_storeSkippedKey_sc their (ck.messageKeys F) r
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | _, r1⟩
      · rw [hs] at h1; exact h1
      · rw [hs] at h1; simp only [rpk_exec_bind, rpk_exec_liftE]
        rcases ck.nextChainKey F with _ | ck'
        · exact h1
        · exact (ih ck' r1).trans h1
    · rfl

end PureSenderClamp

theorem e5_senderClamp_of_decrypt {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {W : Proofs.libsignal.SR.AesW} {spqr : Spqr PQ PQC}
    {expected : Option (List (BitVec 8))} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {st0 st' : SessionState PQ} {pt : List (BitVec 8)}
    (hcl0 : ∀ sc, st0.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)
    (hdec : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW C W spqr expected msg
      msgType coins) st0 = (.ok pt, st')) :
    (∀ sc, st'.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes) ∧
    st'.remoteIdentity = st0.remoteIdentity := by
  obtain ⟨_, _, _, htr, rfl⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec
  obtain ⟨ck, r1, r2, _, _, _, hens, hcons, _, _, _, htr_out⟩ :=
    Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv htr
  subst htr_out
  have hr2 : r2.senderChain = r1.senderChain := by
    rcases Proofs.libsignal.RngG.R3.consumeMessageKey_ok_inv hcons with ⟨_, ht⟩ |
      ⟨_, _, _, ck2, r_adv, ha, _, hs, _⟩
    · have := rpk_takeSkippedKey_sc msg.senderRatchetKey msg.counter r1; rwa [ht] at this
    · have h1 := rpk_advanceChain_sc C.F msg.senderRatchetKey msg.counter
        (msg.counter - ck.index).toNat ck r1
      have h2 := rpk_setReceiverChainKey_sc msg.senderRatchetKey ck2 r_adv
      rw [ha] at h1; rw [hs] at h2; exact h2.trans h1
  refine ⟨fun sc hsc => ?_, rfl⟩
  have hsc1 : r1.senderChain = some sc := hr2 ▸ hsc
  rcases Proofs.libsignal.RngG.R3.ensureReceiverChain_ok_inv hens with ⟨_, rfl⟩ | ⟨_, hdh⟩
  · exact hcl0 sc hsc1
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hdh
    cases Option.some.inj hsc1
    exact _root_.Proofs.libsignal.RngG.CliPure.DecCrypto.clampScalar_idem
      (Ratchet.keyToBytesVec32 coins)

structure RpkAcceptBin (pf : PreKeyFields) (sm : StateAndMessage) : Prop where
  record : ∃ (st' : SessionState HwBytes) (f248 regIdB : BitVec 32),
    let s := bobNewSession st' (pf.baseKey.take 33) f248 regIdB
    TR.Pure.slots_RecordInScopeP ⟨some s⟩ ∧
    TR.Pure.BinSessionInv s ∧
    (∀ sc, st'.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes) ∧
    sm.state = encodeRecord ⟨some s⟩
  kyberUsed : (sm.message[kyberUsedIdx]?).any (· != 0#8) = true
  baseKey : slice sm.message 9 33 = pf.baseKey.take 33

private theorem rpk_encReceiverChain_length_le_encSession (s : Session (List (BitVec 8)))
    (rc : ReceiverChain) (hrc : rc ∈ s.state.receiverChains) :
    (CryptoVerification.E2E.Record.encReceiverChain rc).length ≤ (encSession s).length := by
  have hflat : ∀ (l : List ReceiverChain), rc ∈ l →
      (CryptoVerification.E2E.Record.encReceiverChain rc).length ≤
        ((l.map fun c => lenField 7 (CryptoVerification.E2E.Record.encReceiverChain c)).flatten).length := by
    intro l hl; induction l with
    | nil => cases hl
    | cons y ys ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      rcases List.mem_cons.mp hl with rfl | hmem
      · unfold lenField; simp only [List.length_append]; omega
      · have := ih hmem; omega
  have h1 := hflat s.state.receiverChains hrc
  unfold encSession; simp only [List.length_append]; omega

theorem b2_encodeRecord_ne_nil (s : Session (List (BitVec 8))) : encodeRecord ⟨some s⟩ ≠ [] := by
  unfold encodeRecord CryptoVerification.E2E.Record.msgField lenField
  have hk : CryptoVerification.LibsignalProtoCodec.encodeKey 1 .lengthDelimited = [0x0a#8] := rfl
  rw [hk]; simp

theorem recordBytes_bobNewSession_of_binSessionInv
    {st' : SessionState HwBytes} {aliceBaseBytes : HwBytes} {f248 regIdB : BitVec 32}
    {smState : HwBytes} (hinv : TR.Pure.BinSessionInv (bobNewSession st' aliceBaseBytes f248 regIdB))
    (hsm : smState = encodeRecord ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩) :
    smState = DY.Libsignal.Composed.Refinement.recordBytes
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        (bobNewSession st' aliceBaseBytes f248 regIdB)) := by
  obtain ⟨_, _, hrc_mk, halice_lt, _, hpq_lt, henc_lt⟩ := hinv
  have hsess_lt : (encSession (bobNewSession st' aliceBaseBytes f248 regIdB)).length < 2 ^ 64 := by
    have : (encSession (bobNewSession st' aliceBaseBytes f248 regIdB)).length < 2 ^ 62 := henc_lt
    omega
  exact hsm.trans (Swarm.Phase0WholeFunctionBridge.recordBytes_sessionToRecordRec_eq_encodeRecord
    (bobNewSession st' aliceBaseBytes f248 regIdB) rfl rfl (by omega) (by omega)
    (fun rc hrc mk hmk => by have := (hrc_mk rc hrc).2 mk hmk; omega)
    (fun rc hrc' => Nat.lt_of_le_of_lt (rpk_encReceiverChain_length_le_encSession _ rc hrc') hsess_lt)
    hsess_lt).symm

theorem recvPrekey_accept_record
    {st' : SessionState HwBytes} {aliceBaseBytes : HwBytes} {f248 regIdB : BitVec 32}
    (_hscope : TR.Pure.slots_RecordInScopeP ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩)
    (hinv : TR.Pure.BinSessionInv (bobNewSession st' aliceBaseBytes f248 regIdB))
    (_halice : aliceBaseBytes.length = 33) (_hclamp : ∀ sc, st'.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)
    {smState : HwBytes}
    (hsm : smState = encodeRecord ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩) :
    ∃ rr : DY.Libsignal.Rust.RecordRec, smState = DY.Libsignal.Composed.Refinement.recordBytes rr ∧
      rr.previous = [] ∧
      rr.current = Swarm.Phase0WholeFunctionBridge.sessionToSessionRec
        (bobNewSession st' aliceBaseBytes f248 regIdB) ∧
      rr.current.pendingPreKey = none ∧ rr.current.pendingKyberPreKey = none :=
  ⟨Swarm.Phase0WholeFunctionBridge.sessionToRecordRec _,
    recordBytes_bobNewSession_of_binSessionInv hinv hsm, rfl, rfl, rfl, rfl⟩

theorem e5l_clamp_fix (k : List (BitVec 8)) (hk : k.length = 32) :
    Ratchet.clampScalar (List.Vector.ofFn (n := 32) (fun i => (clamp k).getD i.val 0#8)) =
      List.Vector.ofFn (n := 32) (fun i => (clamp k).getD i.val 0#8) := by
  have hcl : (clamp k).length = 32 := by unfold clamp; simp [hk]
  have hto : (List.Vector.ofFn (n := 32) (fun i => (clamp k).getD i.val 0#8)).toList = clamp k := by
    apply List.ext_getElem
    · simp [hcl]
    · intro n _ h2; simp only [List.Vector.toList_ofFn, List.getElem_ofFn]; simp [List.getD_eq_getElem?_getD, h2]
  apply Subtype.ext
  change (Ratchet.clampScalar _).toList = (List.Vector.ofFn _).toList
  rw [Proofs.libsignal.RngG.CliPure.DecCrypto.clampScalar_toList_eq_clamp_toList,
    hto, DY.Libsignal.TripleRatchet.Refinement.clamp_clamp]

theorem recvPrekey_accept_canon (r₀ : ProtocolSetup) (p : DY.Participant)
    {st' : SessionState HwBytes} {aliceBaseBytes : HwBytes} {f248 regIdB : BitVec 32}
    {remIk : IdentityKey}
    (hscope : TR.Pure.slots_RecordInScopeP ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩)
    (hinv : TR.Pure.BinSessionInv (bobNewSession st' aliceBaseBytes f248 regIdB))
    (hrem : st'.remoteIdentity = some remIk) (halice : aliceBaseBytes.length = 33)
    (hclamp : ∀ sc, st'.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)
    (hooo : SpqrOooBounded st'.pqRatchetState) (hlen : (encodeRecord
      ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩).length < 2 ^ 32 - 2 ^ 20) :
    TR.PureTRRecordCanon r₀ p (encodeRecord ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩) := by
  have ⟨hwf, hrc_len, hrc_mk, halice_lt, _, hpq, _⟩ := hinv
  let s := bobNewSession st' aliceBaseBytes f248 regIdB
  have hq : TR.Pure.slots_RecordScopeP TR.Pure.slots_NonEmptyV1Q ⟨some s⟩ := by
    intro s' hs; cases hs; exact hpq
  have hc : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q (encodeRecord ⟨some s⟩) s :=
    ⟨rfl, ⟨⟨hscope, hq, fun s' hs => by cases hs; exact ⟨fun c hc => (hrc_mk c hc).1, hclamp, hwf, halice_lt⟩⟩,
      s, rfl, ⟨hrc_len, (fun _ h => by cases h), (fun _ h => by cases h), Or.inr halice⟩⟩, hinv⟩
  exact ⟨s, hc, hscope, hq, by show st'.remoteIdentity.isSome; rw [hrem]; rfl, by omega, rfl, hlen, hooo⟩

end Symbolic.Swarm.CREF.CliPure
