/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra

/-!
# Composed Triple Ratchet Invariant Preservation

Proves preservation of `SpqrInv` across the Triple Ratchet state-exposure (`exposeKey`,
`exposeSpqr`, `exposeSkipped`) and messaging (`messageEncrypt`, `messageEncryptAbort`,
`messageDecrypt`, `messageDecryptSkipped`) transitions of `DY.Libsignal.Composed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.COMPOSED.CompStep

open DY (Bytes Participant Trace Traceful ExecTrace ExecTraceTypes)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles
  PreKeyMsgHandles HandshakeKeys AliceHandshakeOut registerIdentity genSignedPrekey genPQPrekey
  genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK invertDH invertKEM
  encodeEC encodeKEM isCanonicalKey opkUsedB brokenDHB brokenKEMB serializedIk
  bobAgreement extractDhSecretKey)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo KeyDir KeyComponent RecvChain
  TRSignalMsg kdfCk chainKeyAt createChain consumeMessageKey findRecvChain setRecvChain
  maxReceiverChains logSkippedKeys logMessageKeyAndStore messageEncrypt messageDecrypt
  messageDecryptSkipped exposeKey exposeSpqr exposeSkipped receiveSignalMsg parseTrSignalMsg
  verifyMacAndDecrypt trMsgKeys trHonestWireMsg computeMac u32Max spqrA2B spqrB2A
  skippedKeyUsedB)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open scoped DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE TREntry
  mkRand NetMsgAt PQXDHStoredAt TRStateStoredAt aliceOut
  run_bind_snd run_bind_assoc_snd run_pure_bind_snd run_genRand_bind_snd
  bind_guardP_at bind_receiveMessage_at bind_getLocalState_tr_at bind_getKey_at
  bind_aliceHandshake_at bind_bobHandshake_at)
open Symbolic.Swarm.COMPOSED.CompTrace.CompRun (run_logEvent_bind_snd run_sendMessage_snd
  run_sendMessage_bind_snd run_storeLocalState_snd run_storeLocalState_bind_snd
  run_traceLength_bind_snd run_logMessageKeyAndStore_snd run_logMessageKeyAndStore_bind_snd
  bind_guardOnTrace_at bind_guardTrace_at bind_verifyMacAndDecrypt_at)
open Symbolic.Proofs.DyWP.CompStepWP (logSkippedKeys_run_fst_and_len)

/-! ## Compact State and Tail Abbreviations -/

abbrev aliceInitSt (b : Participant) (o : AliceHandshakeOut) (dhsA : Bytes) : TRState := {
  peer := b, myIk := serializedIk o.ikA, peerIk := serializedIk o.ikB,
  rk := (createChain o.keys.rk o.spk dhsA).1, dhs := dhsA,
  cks := (createChain o.keys.rk o.spk dhsA).2, ns := 0, pn := 0,
  sid := DY.Concat.concat (dhPk dhsA) o.keys.rk, initiator := true, rIdx := 1,
  recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
  spqr := DY.Spqr.spqrInit o.keys.pqr spqrA2B }

abbrev bobRecvChain (keys : HandshakeKeys) (pk spkSk : Bytes) : RecvChain :=
  { ratchetKey := pk, chainKey := (createChain keys.rk pk spkSk).2, index := 0, rIdx := 2 }

abbrev bobRatchetSt (a : Participant) (ikB ikA : Bytes) (keys : HandshakeKeys)
    (spkSk pk dhs' : Bytes) : TRState :=
  let rk1 := (createChain keys.rk pk spkSk).1
  { peer := a, myIk := serializedIk (dhPk ikB), peerIk := serializedIk ikA,
    rk := (createChain rk1 pk dhs').1, dhs := dhs',
    cks := (createChain rk1 pk dhs').2, ns := 0, pn := 0,
    sid := DY.Concat.concat (DY.X25519.normalizeX25519Key pk) keys.rk,
    initiator := false, rIdx := 2, recv := [bobRecvChain keys pk spkSk],
    spqr := DY.Spqr.spqrInit keys.pqr spqrB2A }

abbrev nextRecvChain (st : TRState) (pk : Bytes) : RecvChain :=
  { ratchetKey := pk, chainKey := (createChain st.rk pk st.dhs).2,
    index := 0, rIdx := st.rIdx + 2 }

abbrev ratchetNextSt (st : TRState) (pk dhs' : Bytes) : TRState :=
  let rk1 := (createChain st.rk pk st.dhs).1
  let c := nextRecvChain st pk
  { st with
    rk := (createChain rk1 pk dhs').1, dhs := dhs',
    cks := (createChain rk1 pk dhs').2, ns := 0,
    pn := if st.ns = 0 then 0 else st.ns - 1, rIdx := st.rIdx + 2,
    recv := (st.recv ++ [c]).drop ((st.recv.length + 1) - maxReceiverChains) }

abbrev decryptTailAct (me : Participant) (srcIdx : Nat) (st : TRState)
    (msg : TRSignalMsg) (c c' : RecvChain) (seed pqSalt m spqr' : Bytes) : Traceful Nat := do
  logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx srcIdx
    c.chainKey c.index (msg.counter.toNat - c.index.toNat)
  DY.ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
  logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx
    { st with recv := setRecvChain st.recv c', spqr := spqr' }

/-! ## Shared Subprogram Steppers -/

theorem run_logSkippedKeys_bind_snd {α : Type} (s : SessionInfo) (pk : Bytes)
    (rIdx src : Nat) (ck : Bytes) (idx : UInt32) (count : Nat)
    (f : Unit → Traceful α) (tr : ExecTrace) :
    ((logSkippedKeys s pk rIdx src ck idx count >>= f).run tr).2.val =
      ((f ()).run ((logSkippedKeys s pk rIdx src ck idx count).run tr).2.val).2.val := by
  rw [run_bind_snd, (logSkippedKeys_run_fst_and_len s pk rIdx src ck idx count tr).1]

theorem step_logSkippedKeys {P : ExecTrace → Prop} (s : SessionInfo) (pk : Bytes)
    (rIdx src : Nat) :
    ∀ (count : Nat) (ck : Bytes) (idx : UInt32) {tr : ExecTrace},
      idx.toNat + count < UInt32.size → P tr →
      (∀ (t' : ExecTrace) (k : Nat) (n : UInt32), k < count → n.toNat = idx.toNat + k →
        tr ≤ t' → P t' →
        P (t'.append (TREvE (.SkippedKeyStored s pk n (kdfCk (chainKeyAt ck k)).2 rIdx src)))) →
      P ((logSkippedKeys s pk rIdx src ck idx count).run tr).2.val
  | 0, _, _, _, _, hP, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    rw [DY.Traceful.run_pure]; exact hP
  | count + 1, ck, idx, tr, hlt, hP, hstep => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    rw [run_logEvent_bind_snd]
    have hP1 := hstep tr 0 idx (Nat.zero_lt_succ count) (Nat.add_zero _).symm (DY.Trace.le_refl tr) hP
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      have hs : UInt32.size = 4294967296 := rfl
      rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    exact step_logSkippedKeys s pk rIdx src count (kdfCk ck).1 (idx + 1) (by omega) hP1
      fun t' k n hk hn hle hPt =>
        hstep t' (k + 1) n (by omega) (by omega)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr _) hle) hPt

theorem consumeMessageKey_le {c c' : RecvChain} {counter : UInt32} {seed : Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) :
    c.index.toNat ≤ counter.toNat := by
  unfold DY.Libsignal.TripleRatchet.consumeMessageKey at h
  split at h
  · cases h
  · rename_i hlt; exact Nat.le_of_not_lt fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)

theorem bind_receiveSignalMsg_at {Inv : ExecTrace → Prop} {α : Type} (msgH : Nat)
    {f : TRSignalMsg → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ msg raw, NetMsgAt raw msgH tr → raw.AttackerKnows tr →
      parseTrSignalMsg raw = some msg → Inv ((f msg).run tr).2.val) :
    Inv (((receiveSignalMsg msgH >>= f).run tr).2.val) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  rw [run_bind_assoc_snd]
  refine bind_receiveMessage_at msgH tr hInv fun raw hnet hak => ?_
  cases hp : parseTrSignalMsg raw with
  | none => dsimp only; rw [run_bind_snd, DY.Traceful.run_failure]; exact hInv
  | some msg =>
    dsimp only; rw [run_bind_assoc_snd]
    refine bind_guardP_at _ tr hInv fun _ => ?_
    rw [run_pure_bind_snd]; exact hf msg raw hnet hak hp

theorem bind_getEntry_trAt_at {Inv : ExecTrace → Prop} {α : Type} (evH : Nat)
    {f : TREntry → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ ev, tr.EventLoggedAt ev evH → Inv ((f ⟨ev⟩).run tr).2.val) :
    Inv (((DY.getEntry evH : Traceful TREntry) >>= f).run tr).2.val := by
  rw [run_bind_snd, DY.getEntry_eq_1, DY.Traceful.run_mk]; dsimp only
  rcases he : (tr.at? evH : Option TREntry) with _ | ⟨⟨ev⟩⟩
  · exact hInv
  · exact hf ev ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr he)

/-- Unpacks `decryptTailAct` using a trace predicate `P` preserved across `SkippedKeyStored`. -/
theorem step_decryptTail {Inv P : ExecTrace → Prop} (me : Participant) (srcIdx : Nat)
    (st : TRState) (msg : TRSignalMsg) (c c' : RecvChain) (seed pqSalt m spqr' : Bytes)
    {tr : ExecTrace} (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hP0 : P tr)
    (hPstep : ∀ (t' : ExecTrace) (k : Nat) (n : UInt32),
      k < msg.counter.toNat - c.index.toNat → n.toNat = c.index.toNat + k →
      tr ≤ t' → P t' →
      P (t'.append (TREvE (.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey n
        (kdfCk (chainKeyAt c.chainKey k)).2 c.rIdx srcIdx))))
    (hFinal : ∀ tSkip : ExecTrace, tr ≤ tSkip →
      tSkip.length = tr.length + (msg.counter.toNat - c.index.toNat) → P tSkip →
      let tRcv := tSkip.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))
      let tMK := tRcv.append
        (TREvE (.MessageKey (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx))
      Inv (tMK.append (TRStE me { st with recv := setRecvChain st.recv c', spqr := spqr' }))) :
    Inv ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val := by
  let skipped := msg.counter.toNat - c.index.toNat
  have hle_idx := consumeMessageKey_le hcons
  have hlt_u32 : c.index.toNat + skipped < UInt32.size := by
    have := msg.counter.toNat_lt; have : UInt32.size = 4294967296 := rfl; omega
  unfold decryptTailAct
  rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd, run_logMessageKeyAndStore_snd]
  let act := logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx srcIdx
    c.chainKey c.index skipped
  have hPskip : P (act.run tr).2.val :=
    step_logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx srcIdx
      skipped c.chainKey c.index hlt_u32 hP0 hPstep
  have hlen := (logSkippedKeys_run_fst_and_len (st.sessionInfo me) msg.ratchetKey
    c.rIdx srcIdx c.chainKey c.index skipped tr).2
  exact hFinal (act.run tr).2.val (act.run tr).2.property hlen hPskip

/-! ## PQXDH Setup, Compromise, and Inversion Steppers -/

theorem step_registerIdentity {Inv : ExecTrace → Prop} {tr : ExecTrace} (p : Participant)
    (hInv : Inv tr)
    (hk :
      let sk := mkRand tr.length 32
      let tr4 := (((tr.append (RndE 32)).append
        (PQEvE (.IdentityRegistered p (dhPk sk) (DY.Signature.vk sk) true))).append
        (NetE (dhPk sk))).append (NetE (DY.Signature.vk sk))
      Inv (tr4.append (PQStE p { kind := .identity, sk }))) :
    Inv ((registerIdentity p).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine bind_guardOnTrace_at _ tr hInv fun _ => ?_
  rw [run_genRand_bind_snd, run_logEvent_bind_snd, run_sendMessage_bind_snd,
    run_sendMessage_bind_snd, run_storeLocalState_snd]
  exact hk

theorem step_genSignedPrekey {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b : Participant) (idStateIdx : Nat) (hInv : Inv tr)
    (hk : ∀ ikSk, PQXDHStoredAt tr b { kind := .identity, sk := ikSk } idStateIdx →
      let sk := mkRand tr.length 32
      let sig := DY.Signature.sign ikSk (mkRand (tr.append (RndE 32)).length 64) (encodeEC (dhPk sk))
      Inv ((((((tr.append (RndE 32)).append (RndE 64)).append
        (PQEvE (.SignedPrekeyPublished b (dhPk sk)))).append
        (PQStE b { kind := .signedPrekey, sk })).append (NetE (dhPk sk))).append (NetE sig))) :
    Inv ((genSignedPrekey b idStateIdx).run tr).2.val := by
  unfold genSignedPrekey
  refine bind_getKey_at b idStateIdx .identity tr hInv fun ikSk hst => ?_
  rw [run_genRand_bind_snd, run_genRand_bind_snd, run_logEvent_bind_snd,
    run_storeLocalState_bind_snd, run_sendMessage_bind_snd, run_sendMessage_bind_snd,
    DY.Traceful.run_pure]
  exact hk ikSk hst

theorem step_genPQPrekey {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b : Participant) (idStateIdx : Nat) (hInv : Inv tr)
    (hk : ∀ ikSk, PQXDHStoredAt tr b { kind := .identity, sk := ikSk } idStateIdx →
      let sk := mkRand tr.length 64
      let sig := DY.Signature.sign ikSk (mkRand (tr.append (RndE 64)).length 64) (encodeKEM (kemPk sk))
      Inv ((((((tr.append (RndE 64)).append (RndE 64)).append
        (PQEvE (.PQPrekeyPublished b (kemPk sk)))).append
        (PQStE b { kind := .pqPrekey, sk })).append (NetE (kemPk sk))).append (NetE sig))) :
    Inv ((genPQPrekey b idStateIdx).run tr).2.val := by
  unfold genPQPrekey
  refine bind_getKey_at b idStateIdx .identity tr hInv fun ikSk hst => ?_
  rw [run_genRand_bind_snd, run_genRand_bind_snd, run_logEvent_bind_snd,
    run_storeLocalState_bind_snd, run_sendMessage_bind_snd, run_sendMessage_bind_snd,
    DY.Traceful.run_pure]
  exact hk ikSk hst

theorem step_genOneTimePrekey {Inv : ExecTrace → Prop} {tr : ExecTrace} (b : Participant)
    (hk : let sk := mkRand tr.length 32
      Inv ((((tr.append (RndE 32)).append (PQEvE (.OneTimePrekeyPublished b (dhPk sk)))).append
        (PQStE b { kind := .oneTimePrekey, sk })).append (NetE (dhPk sk)))) :
    Inv ((genOneTimePrekey b).run tr).2.val := by
  unfold genOneTimePrekey
  rw [run_genRand_bind_snd, run_logEvent_bind_snd, run_storeLocalState_bind_snd,
    run_sendMessage_bind_snd, DY.Traceful.run_pure]
  exact hk

theorem step_compromiseIK {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (p : Participant) (stateIdx : Nat) (hInv : Inv tr)
    (hk : ∀ sk, PQXDHStoredAt tr p { kind := .identity, sk } stateIdx →
      Inv ((tr.append (PQEvE (.CompromisedIK p (dhPk sk)))).append (NetE sk))) :
    Inv ((compromiseIK p stateIdx).run tr).2.val := by
  unfold compromiseIK
  refine bind_getKey_at p stateIdx .identity tr hInv fun sk hst => ?_
  rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hk sk hst

theorem step_compromiseSPK {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b : Participant) (stateIdx : Nat) (hInv : Inv tr)
    (hk : ∀ sk, PQXDHStoredAt tr b { kind := .signedPrekey, sk } stateIdx →
      Inv ((tr.append (PQEvE (.CompromisedSPK b (dhPk sk)))).append (NetE sk))) :
    Inv ((compromiseSPK b stateIdx).run tr).2.val := by
  unfold compromiseSPK
  refine bind_getKey_at b stateIdx .signedPrekey tr hInv fun sk hst => ?_
  rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hk sk hst

theorem step_compromisePQSPK {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b : Participant) (stateIdx : Nat) (hInv : Inv tr)
    (hk : ∀ sk, PQXDHStoredAt tr b { kind := .pqPrekey, sk } stateIdx →
      Inv ((tr.append (PQEvE (.CompromisedPQSPK b (kemPk sk)))).append (NetE sk))) :
    Inv ((compromisePQSPK b stateIdx).run tr).2.val := by
  unfold compromisePQSPK
  refine bind_getKey_at b stateIdx .pqPrekey tr hInv fun sk hst => ?_
  rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hk sk hst

theorem step_compromiseOPK {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b : Participant) (stateIdx : Nat) (hInv : Inv tr)
    (hk : ∀ sk, PQXDHStoredAt tr b { kind := .oneTimePrekey, sk } stateIdx →
      opkUsedB tr b (dhPk sk) = false →
      Inv ((tr.append (PQEvE (.CompromisedOPK b (dhPk sk)))).append (NetE sk))) :
    Inv ((compromiseOPK b stateIdx).run tr).2.val := by
  unfold compromiseOPK
  refine bind_getKey_at b stateIdx .oneTimePrekey tr hInv fun sk hst =>
    bind_guardOnTrace_at _ tr hInv fun hopk => ?_
  rw [run_logEvent_bind_snd, run_sendMessage_snd]
  exact hk sk hst (by revert hopk; cases opkUsedB tr b (dhPk sk) <;> decide)

theorem step_invertDH {Inv : ExecTrace → Prop} {tr : ExecTrace} (pkIdx : Nat) (hInv : Inv tr)
    (hk : ∀ pk sk, brokenDHB tr = true → NetMsgAt pk pkIdx tr → pk.AttackerKnows tr →
      extractDhSecretKey (DY.X25519.normalizeX25519Key pk) = some sk →
      Inv (tr.append (NetE sk))) :
    Inv ((invertDH pkIdx).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine bind_guardOnTrace_at brokenDHB tr hInv fun hbrk =>
    bind_receiveMessage_at pkIdx tr hInv fun pk hnet hak => ?_
  rcases hdh : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with _ | sk
  · dsimp only; rw [DY.Traceful.run_failure]; exact hInv
  · dsimp only; rw [run_sendMessage_snd]; exact hk pk sk hbrk hnet hak hdh

theorem step_invertKEM {Inv : ExecTrace → Prop} {tr : ExecTrace} (pkIdx : Nat) (hInv : Inv tr)
    (hk : ∀ pk sk, brokenKEMB tr = true → NetMsgAt pk pkIdx tr → pk.AttackerKnows tr →
      DY.PQKem.invertKemPublicKey pk = some sk → Inv (tr.append (NetE sk))) :
    Inv ((invertKEM pkIdx).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.invertKEM
  refine bind_guardOnTrace_at brokenKEMB tr hInv fun hbrk =>
    bind_receiveMessage_at pkIdx tr hInv fun pk hnet hak => ?_
  rcases hkem : DY.PQKem.invertKemPublicKey pk with _ | sk <;>
    (dsimp only [liftM, monadLift, MonadLift.monadLift]
     rw [run_bind_snd, DY.Traceful.run_mk])
  · exact hInv
  · dsimp only; rw [run_sendMessage_snd]; exact hk pk sk hbrk hnet hak hkem

/-! ## Exposure Steppers -/

theorem step_exposeKey {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH : Nat) (kc : KeyComponent) (hInv : Inv tr)
    (hRk : ∀ st, TRStateStoredAt me st stH tr →
      Inv ((tr.append (TREvE (.ExposedRK (st.sessionInfo me) st.rk st.rIdx))).append
        (NetE st.rk)))
    (hDhs : ∀ st, TRStateStoredAt me st stH tr →
      Inv ((tr.append (TREvE (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx))).append
        (NetE st.dhs)))
    (hCks : ∀ st, TRStateStoredAt me st stH tr →
      Inv ((tr.append (TREvE (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx))).append
        (NetE st.cks)))
    (hCkr : ∀ st pk c, TRStateStoredAt me st stH tr → findRecvChain st.recv pk = some c →
      Inv ((tr.append (TREvE (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx))).append
        (NetE c.chainKey))) :
    Inv ((exposeKey me stH kc).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine bind_getLocalState_tr_at me stH tr hInv fun st hst => ?_
  cases kc with
  | rk => rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hRk st hst
  | dhs => rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hDhs st hst
  | cks => rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hCks st hst
  | ckr pk =>
    dsimp only
    rcases hfind : findRecvChain st.recv pk with _ | c
    · rw [DY.Traceful.run_failure]; exact hInv
    · rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hCkr st pk c hst hfind

theorem step_exposeSpqr {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH : Nat) (hInv : Inv tr)
    (hk : ∀ st, TRStateStoredAt me st stH tr →
      Inv ((tr.append (TREvE (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx))).append
        (NetE st.spqr))) :
    Inv ((exposeSpqr me stH).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.exposeSpqr
  refine bind_getLocalState_tr_at me stH tr hInv fun st hst => ?_
  rw [run_logEvent_bind_snd, run_sendMessage_snd]; exact hk st hst

theorem step_exposeSkipped {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (evH : Nat) (hInv : Inv tr)
    (hk : ∀ s pk n seed rIdx src,
      tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) evH →
      Inv ((tr.append (TREvE (.ExposedMK s seed n rIdx))).append (NetE seed))) :
    Inv ((exposeSkipped evH).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine bind_getEntry_trAt_at evH tr hInv fun ev hev => ?_
  cases ev with
  | SkippedKeyStored s pk n seed rIdx src =>
    dsimp only
    refine bind_guardTrace_at _ tr hInv fun _ => ?_
    rw [run_logEvent_bind_snd, run_sendMessage_snd]
    exact hk s pk n seed rIdx src hev
  | _ => rw [DY.Traceful.run_failure]; exact hInv

/-! ## Core Session and Ratchet Transition Steppers -/

theorem step_aliceStart {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    (hInv : Inv tr) (hRnd1 : Inv (tr.append (RndE 32)))
    (hk : ∀ (ikA ikB vkB spk spkSig pqpk pqpkSig : Bytes) (opk : Option Bytes) (honest : Bool),
      PQXDHStoredAt tr a { kind := .identity, sk := ikA } idStateIdx →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB →
      NetMsgAt spk bh.spk tr → NetMsgAt spkSig bh.spkSig tr →
      NetMsgAt pqpk bh.pqpk tr → NetMsgAt pqpkSig bh.pqpkSig tr →
      DY.Signature.verify vkB (encodeEC spk) spkSig = true →
      DY.Signature.verify vkB (encodeKEM pqpk) pqpkSig = true →
      (∀ o, opk = some o → ∃ idx, bh.opk = some idx ∧ NetMsgAt o idx tr) →
      DY.Libsignal.PQXDH.x25519LowOrder spk = false →
      (opk.all fun o => !DY.Libsignal.PQXDH.x25519LowOrder o) = true →
      let o := aliceOut tr ikA ikB spk pqpk opk
      let tr2 := (tr.append (RndE 32)).append (RndE 32)
      let dhsA := mkRand tr2.length 32
      let tr5 := ((tr2.append (RndE 32)).append (NetE o.ek)).append (NetE o.ct)
      let evDone := PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys
      let stA := aliceInitSt b o dhsA
      let tr8 := ((tr5.append (PQEvE evDone)).append
        (TREvE (.InitSession a b (dhPk dhsA) o.spk))).append
        (CEvE (.HandshakeSession (stA.sessionInfo a) tr5.length))
      Inv (tr8.append (TRStE a stA))) :
    Inv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val := by
  rw [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hInv hRnd1
    fun ikA ikB vkB spk spkSig pqpk pqpkSig opk honest hstA hregB hspk hspkSig hpq hpqSig
      hv1 hv2 hopk hlow1 hlow2 => ?_
  rw [run_genRand_bind_snd, run_sendMessage_bind_snd, run_sendMessage_bind_snd,
    run_traceLength_bind_snd, run_logEvent_bind_snd, run_logEvent_bind_snd,
    run_logEvent_bind_snd, run_storeLocalState_snd]
  exact hk ikA ikB vkB spk spkSig pqpk pqpkSig opk honest hstA hregB hspk hspkSig hpq hpqSig
    hv1 hv2 hopk hlow1 hlow2

theorem step_bobStart {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hInv : Inv tr) (hRnd : Inv (tr.append (RndE 32)))
    (hNetKey : ∀ (st : TRState) (msg : TRSignalMsg) (spqr' key : Bytes),
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv ((tr.append (RndE 32)).append (NetE key)))
    (hOpk : ∀ (st : TRState) (msg : TRSignalMsg) (spqr' key o : Bytes),
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (dhPk o) = false →
      Inv (((tr.append (RndE 32)).append (NetE key)).append (PQEvE (.OPKUsed b (dhPk o)))))
    (hk : ∀ (ikB spkSk pqsk : Bytes) (opkSk : Option Bytes)
      (ikA vkA ek ct : Bytes) (honest : Bool) (keys : HandshakeKeys)
      (msg : TRSignalMsg) (raw seed : Bytes) (c' : RecvChain)
      (spqr' key pqSalt m : Bytes) (t4 : ExecTrace),
      PQXDHStoredAt tr b { kind := .identity, sk := ikB } kh.ik →
      PQXDHStoredAt tr b { kind := .signedPrekey, sk := spkSk } kh.spk →
      PQXDHStoredAt tr b { kind := .pqPrekey, sk := pqsk } kh.pqspk →
      (kh.opk = none ∧ opkSk = none ∨ ∃ idx o, kh.opk = some idx ∧ opkSk = some o ∧
        PQXDHStoredAt tr b { kind := .oneTimePrekey, sk := o } idx) →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered a ikA vkA honest) regIdxA →
      NetMsgAt ek mh.ek tr → NetMsgAt ct mh.ct tr → isCanonicalKey ek = true →
      bobAgreement ikB spkSk pqsk opkSk ikA ek ct = some keys →
      NetMsgAt raw mh.msg tr → raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      DY.Libsignal.PQXDH.x25519LowOrder msg.ratchetKey = false →
      let dhs' := mkRand tr.length 32
      let c := bobRecvChain keys msg.ratchetKey spkSk
      let st := bobRatchetSt a ikB ikA keys spkSk msg.ratchetKey dhs'
      let tr3 := (tr.append (RndE 32)).append (NetE key)
      consumeMessageKey c msg.counter = some (seed, c') →
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      NetMsgAt pqSalt pqIdx tr3 → pqSalt.AttackerKnows tr3 →
      ((verifyMacAndDecrypt st msg pqSalt seed).run tr3).1 = some m →
      tr3 ≤ t4 → Inv t4 →
      ((opkSk = none ∧ t4 = tr3) ∨
        (∃ o, opkSk = some o ∧ opkUsedB tr3 b (dhPk o) = false ∧
          t4 = tr3.append (PQEvE (.OPKUsed b (dhPk o))))) →
      let evDone := PQXDHEvent.BobDone b a (dhPk ikB) ikA (dhPk spkSk) (kemPk pqsk)
        (opkSk.map dhPk) ek ct keys
      let t8 := (((t4.append (PQEvE evDone)).append
        (TREvE (.DHRatchet b a msg.ratchetKey (dhPk dhs')))).append
        (TREvE (.HonestDH (st.sessionInfo b) dhs' 0))).append
        (CEvE (.HandshakeSession (st.sessionInfo b) t4.length))
      let childIdx := t8.length + (msg.counter.toNat - c.index.toNat) + 2
      Inv ((decryptTailAct b childIdx st msg c c' seed pqSalt m spqr').run t8).2.val) :
    Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val := by
  rw [DY.Libsignal.Composed.bobStart_eq_inline]
  refine bind_bobHandshake_at b a kh regIdxA mh.ek mh.ct tr hInv
    fun ikB spkSk pqsk opkSk ikA vkA ek ct honest keys hikB hspk hpq hopk hregA
      hek hct hcan hagree => ?_
  refine bind_receiveSignalMsg_at mh.msg tr hInv fun msg raw hraw hrawAk hparse => ?_
  simp only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor,
    DY.Libsignal.TripleRatchet.recvChainFor, findRecvChain, List.find?_nil,
    DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  cases hlo : DY.Libsignal.PQXDH.x25519LowOrder msg.ratchetKey
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, _root_.guard,
      run_bind_assoc_snd, run_pure_bind_snd, run_genRand_bind_snd,
      List.length_nil, Nat.zero_add, maxReceiverChains, List.nil_append,
      Nat.reduceSub, List.drop_zero]
    let dhs' := mkRand tr.length 32
    let c := bobRecvChain keys msg.ratchetKey spkSk
    let st := bobRatchetSt a ikB ikA keys spkSk msg.ratchetKey dhs'
    rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
    · rw [DY.Traceful.run_failure]; exact hRnd
    · dsimp only
      rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
      · rw [DY.Traceful.run_failure]; exact hRnd
      · dsimp only; rw [run_sendMessage_bind_snd]
        have hInv3 : Inv ((tr.append (RndE 32)).append (NetE key)) :=
          hNetKey st msg spqr' key hspqr
        refine bind_receiveMessage_at pqIdx _ hInv3 fun pqSalt hpqNet hpqAk =>
          bind_verifyMacAndDecrypt_at st msg pqSalt seed _ hInv3 fun m hm => ?_
        cases opkSk with
        | none =>
          dsimp only [Option.map]
          simp only [run_traceLength_bind_snd, run_logEvent_bind_snd]
          exact hk ikB spkSk pqsk none ikA vkA ek ct honest keys msg raw seed c' spqr' key
            pqSalt m _ hikB hspk hpq hopk hregA hek hct hcan hagree hraw hrawAk hparse hlo
            hcons hspqr hpqNet hpqAk hm (DY.Trace.le_refl _) hInv3 (.inl ⟨rfl, rfl⟩)
        | some o =>
          dsimp only [Option.map]
          refine bind_guardOnTrace_at _ _ hInv3 fun hopkB => ?_
          have hopkF : opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (dhPk o) = false := by
            revert hopkB
            cases opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (dhPk o) <;> decide
          rw [run_logEvent_bind_snd (Ev := PQXDHEvent)]
          simp only [run_traceLength_bind_snd, run_logEvent_bind_snd]
          exact hk ikB spkSk pqsk (some o) ikA vkA ek ct honest keys msg raw seed c' spqr' key
            pqSalt m _ hikB hspk hpq hopk hregA hek hct hcan hagree hraw hrawAk hparse hlo
            hcons hspqr hpqNet hpqAk hm (DY.Trace.append_le _ _)
            (hOpk st msg spqr' key o hspqr hopkF) (.inr ⟨o, rfl, hopkF, rfl⟩)
  · simp only [↓reduceIte]; rw [run_bind_snd, DY.Traceful.run_failure]; exact hInv

theorem step_messageEncrypt {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH coinsLen pqIdx : Nat) (hInv : Inv tr)
    (hTr3 : ∀ st, TRStateStoredAt me st stH tr → st.ns ≠ u32Max →
      let tr1 := tr.append (RndE 32)
      let coins := mkRand tr1.length coinsLen
      let tr2 := tr1.append (RndE coinsLen)
      Inv (tr2.append (NetE (DY.Spqr.spqrSend st.spqr coins).2.1)))
    (hk : ∀ st pqSalt, TRStateStoredAt me st stH tr → st.ns ≠ u32Max →
      let m := mkRand tr.length 32
      let tr1 := tr.append (RndE 32)
      let coins := mkRand tr1.length coinsLen
      let tr2 := tr1.append (RndE coinsLen)
      let spqrOut := DY.Spqr.spqrSend st.spqr coins
      let tr3 := tr2.append (NetE spqrOut.2.1)
      NetMsgAt pqSalt pqIdx tr3 → pqSalt.AttackerKnows tr3 →
      let (ck', seed) := kdfCk st.cks
      let mk := trMsgKeys pqSalt seed
      let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc mk.cipherKey mk.iv m) spqrOut.2.2
      let fullMsg := DY.Concat.concat wire (computeMac mk.macKey st.myIk st.peerIk wire)
      let st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
      let tr6 := ((tr3.append (TREvE (.Sent me st.peer (dhPk st.dhs) st.ns m))).append
        (TREvE (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stH))).append
        (TRStE me st')
      Inv (tr6.append (NetE fullMsg))) :
    Inv ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine bind_getLocalState_tr_at me stH tr hInv fun st hst =>
    bind_guardP_at (st.ns ≠ u32Max) tr hInv fun hns => ?_
  rw [run_genRand_bind_snd, run_genRand_bind_snd, run_sendMessage_bind_snd]
  refine bind_receiveMessage_at pqIdx _ (hTr3 st hst hns) fun pqSalt hpqNet hpqAk => ?_
  rw [run_logEvent_bind_snd, run_logMessageKeyAndStore_bind_snd, run_sendMessage_snd]
  exact hk st pqSalt hst hns hpqNet hpqAk

theorem step_messageDecrypt {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hInv : Inv tr) (hRnd : Inv (tr.append (RndE 32)))
    (hNetKey : ∀ (t : ExecTrace) (st : TRState) (msg : TRSignalMsg) (spqr' key : Bytes),
      (t = tr ∨ t = tr.append (RndE 32)) →
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv (t.append (NetE key)))
    (hHit : ∀ (st : TRState) (msg : TRSignalMsg) (raw : Bytes) (c c' : RecvChain)
      (seed spqr' key pqSalt m : Bytes),
      TRStateStoredAt me st stH tr →
      NetMsgAt raw msgH tr → raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      findRecvChain st.recv msg.ratchetKey = some c →
      consumeMessageKey c msg.counter = some (seed, c') →
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      let tr1 := tr.append (NetE key)
      NetMsgAt pqSalt pqIdx tr1 → pqSalt.AttackerKnows tr1 →
      ((verifyMacAndDecrypt st msg pqSalt seed).run tr1).1 = some m →
      Inv ((decryptTailAct me stH st msg c c' seed pqSalt m spqr').run tr1).2.val)
    (hMiss : ∀ (st0 : TRState) (msg : TRSignalMsg) (raw : Bytes) (c' : RecvChain)
      (seed spqr' key pqSalt m : Bytes),
      TRStateStoredAt me st0 stH tr →
      NetMsgAt raw msgH tr → raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      findRecvChain st0.recv msg.ratchetKey = none →
      DY.Libsignal.PQXDH.x25519LowOrder msg.ratchetKey = false →
      let dhs' := mkRand tr.length 32
      let c := nextRecvChain st0 msg.ratchetKey
      let st := ratchetNextSt st0 msg.ratchetKey dhs'
      let tr2 := (tr.append (RndE 32)).append (NetE key)
      consumeMessageKey c msg.counter = some (seed, c') →
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      NetMsgAt pqSalt pqIdx tr2 → pqSalt.AttackerKnows tr2 →
      ((verifyMacAndDecrypt st msg pqSalt seed).run tr2).1 = some m →
      let tr4 := (tr2.append (TREvE (.DHRatchet me st.peer msg.ratchetKey (dhPk dhs')))).append
        (TREvE (.HonestDH (st.sessionInfo me) dhs' (st.rIdx - 2)))
      Inv ((decryptTailAct me stH st msg c c' seed pqSalt m spqr').run tr4).2.val) :
    Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val := by
  rw [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine bind_getLocalState_tr_at me stH tr hInv fun st0 hst0 =>
    bind_receiveSignalMsg_at msgH tr hInv fun msg raw hraw hrawAk hparse => ?_
  rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  unfold DY.Libsignal.TripleRatchet.recvChainFor
  cases hfind : findRecvChain st0.recv msg.ratchetKey with
  | some c =>
    dsimp only; rw [run_pure_bind_snd]; dsimp only
    rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
    · rw [DY.Traceful.run_failure]; exact hInv
    · dsimp only
      rcases hspqr : DY.Spqr.spqrRecv st0.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
      · rw [DY.Traceful.run_failure]; exact hInv
      · dsimp only; rw [run_sendMessage_bind_snd]
        have hInv1 := hNetKey tr st0 msg spqr' key (.inl rfl) hspqr
        refine bind_receiveMessage_at pqIdx _ hInv1 fun pqSalt hpqNet hpqAk =>
          bind_verifyMacAndDecrypt_at st0 msg pqSalt seed _ hInv1 fun m hm => ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hHit st0 msg raw c c' seed spqr' key pqSalt m hst0 hraw hrawAk hparse
          hfind hcons hspqr hpqNet hpqAk hm
  | none =>
    dsimp only
    cases hlo : DY.Libsignal.PQXDH.x25519LowOrder msg.ratchetKey
    · simp only [Bool.false_eq_true, ↓reduceIte, DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard,
        hlo, Bool.not_false, _root_.guard, run_bind_assoc_snd, run_pure_bind_snd,
        run_genRand_bind_snd]
      let dhs' := mkRand tr.length 32
      let c := nextRecvChain st0 msg.ratchetKey
      let st := ratchetNextSt st0 msg.ratchetKey dhs'
      rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
      · rw [DY.Traceful.run_failure]; exact hRnd
      · dsimp only
        rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · rw [DY.Traceful.run_failure]; exact hRnd
        · dsimp only; rw [run_sendMessage_bind_snd]
          have hInv2 := hNetKey (tr.append (RndE 32)) st msg spqr' key (.inr rfl) hspqr
          refine bind_receiveMessage_at pqIdx _ hInv2 fun pqSalt hpqNet hpqAk =>
            bind_verifyMacAndDecrypt_at st msg pqSalt seed _ hInv2 fun m hm => ?_
          simp only [run_logEvent_bind_snd]
          exact hMiss st0 msg raw c' seed spqr' key pqSalt m hst0 hraw hrawAk hparse
            hfind hlo hcons hspqr hpqNet hpqAk hm
    · simp only [↓reduceIte]; rw [run_bind_snd, DY.Traceful.run_failure]; exact hInv

theorem step_messageDecryptSkipped {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hInv : Inv tr)
    (hNetKey : ∀ (st : TRState) (msg : TRSignalMsg) (spqr' key : Bytes),
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv (tr.append (NetE key)))
    (hk : ∀ (st : TRState) (msg : TRSignalMsg) (raw : Bytes)
      (s : SessionInfo) (pk : Bytes) (n : UInt32) (seed : Bytes) (rIdx src : Nat)
      (spqr' key pqSalt m : Bytes),
      TRStateStoredAt me st stH tr →
      NetMsgAt raw msgH tr → raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) evH →
      s = st.sessionInfo me → pk = msg.ratchetKey → n = msg.counter →
      skippedKeyUsedB tr evH = false →
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      let tr1 := tr.append (NetE key)
      NetMsgAt pqSalt pqIdx tr1 → pqSalt.AttackerKnows tr1 →
      ((verifyMacAndDecrypt st msg pqSalt seed).run tr1).1 = some m →
      let tr4 := (((tr1.append (TREvE (.SkippedKeyUsed s evH))).append
        (TREvE (.Received me st.peer pk n m))).append
        (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stH)))
      Inv (tr4.append (TRStE me { st with spqr := spqr' }))) :
    Inv ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine bind_getLocalState_tr_at me stH tr hInv fun st hst =>
    bind_receiveSignalMsg_at msgH tr hInv fun msg raw hraw hrawAk hparse =>
    bind_getEntry_trAt_at evH tr hInv fun ev hev => ?_
  cases ev with
  | SkippedKeyStored s pk n seed rIdx src =>
    dsimp only
    refine bind_guardP_at _ tr hInv fun ⟨hs, hpk, hn, _⟩ =>
      bind_guardTrace_at _ tr hInv fun hnot => ?_
    have hnotF : skippedKeyUsedB tr evH = false := by
      revert hnot; cases skippedKeyUsedB tr evH <;> decide
    rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · rw [DY.Traceful.run_failure]; exact hInv
    · dsimp only; rw [run_sendMessage_bind_snd]
      have hInv1 := hNetKey st msg spqr' key hspqr
      refine bind_receiveMessage_at pqIdx _ hInv1 fun pqSalt hpqNet hpqAk =>
        bind_verifyMacAndDecrypt_at st msg pqSalt seed _ hInv1 fun m hm => ?_
      rw [run_logEvent_bind_snd, run_logEvent_bind_snd, run_logMessageKeyAndStore_snd]
      exact hk st msg raw s pk n seed rIdx src spqr' key pqSalt m hst hraw hrawAk hparse
        hev hs hpk hn hnotF hspqr hpqNet hpqAk hm
  | _ => rw [DY.Traceful.run_failure]; exact hInv

end Symbolic.Proofs.Swarm.COMPOSED.CompStep

namespace Symbolic.Swarm.COMPOSED.CompPresTRExp

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv
open Symbolic.Proofs.Swarm.COMPOSED.CompStep

/-! ## Single-Step Append Preservation and Monad Helpers -/

theorem append_net {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hpub : Pub (tr.append (NetE msg)) msg) : SpqrInv (tr.append (NetE msg)) := hinv.append_net hpub

theorem append_net_of_pub {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hpub : Pub tr msg) : SpqrInv (tr.append (NetE msg)) :=
  hinv.append_net (Pub.mono (Trace.append_le tr (NetE msg)) hpub)

theorem append_rnd {tr : ExecTrace} (n : Nat) (hinv : SpqrInv tr) :
    SpqrInv (tr.append (RndE n)) := hinv.append_rnd n

theorem append_trEv {tr : ExecTrace} {ev : TREvent} (hinv : SpqrInv tr)
    (hskip : ∀ s rPk ctr seed rIdx src,
      ev = .SkippedKeyStored s rPk ctr seed rIdx src → SkippedKeyOK tr seed) :
    SpqrInv (tr.append (TREvE ev)) := hinv.append_trEv hskip

theorem append_trEv_nonSkip {tr : ExecTrace} {ev : TREvent} (hinv : SpqrInv tr)
    (hnoSkip : ∀ s rPk ctr seed rIdx src, ev ≠ .SkippedKeyStored s rPk ctr seed rIdx src := by
      intro _ _ _ _ _ _ h; cases h) :
    SpqrInv (tr.append (TREvE ev)) :=
  hinv.append_trEv fun s rPk ctr seed rIdx src heq => (hnoSkip s rPk ctr seed rIdx src heq).elim

theorem append_trSt {tr : ExecTrace} {me : Participant} {st : TRState}
    (hinv : SpqrInv tr) (hok : TRStateOK tr me st) : SpqrInv (tr.append (TRStE me st)) :=
  hinv.append_trSt hok

theorem spqrSendKey_of {tr : ExecTrace} (st coins : Bytes) : Pub tr (Spqr.spqrSend st coins).2.1 :=
  Pub.spqrSendKey_of st coins

theorem spqrSendMsg_of {tr : ExecTrace} (st coins : Bytes) : Pub tr (Spqr.spqrSend st coins).2.2 :=
  .spqrSendMsg st coins

theorem spqrRecvKey_of {tr : ExecTrace} {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) : Pub tr r.2 := Pub.spqrRecvKey_of hrecv

theorem findRecvChain_mem {recv : List RecvChain} {pk : Bytes} {c : RecvChain}
    (h : findRecvChain recv pk = some c) : c ∈ recv := List.mem_of_find?_eq_some h

theorem bind_guardTrace_at {Inv : ExecTrace → Prop} {α : Type}
    (p : ExecTrace → Bool) {f : Unit → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : p tr = true → Inv ((f ()).run tr).2.val) : Inv (((guardTrace p >>= f).run tr).2.val) :=
  CompTrace.CompRun.bind_guardTrace_at p tr hInv hf

theorem run_logEvent_bind_snd {Ev α : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (f : Unit → Traceful α) (tr : ExecTrace) :
    ((ProtocolEvent.logEvent ev >>= f).run tr).2.val =
      ((f ()).run (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev))).2.val :=
  CompTrace.CompRun.run_logEvent_bind_snd ev f tr

theorem run_sendMessage_snd (msg : Bytes) (tr : ExecTrace) :
    ((Network.sendMessage msg).run tr).2.val = tr.append (NetE msg) :=
  CompTrace.CompRun.run_sendMessage_snd msg tr

theorem run_sendMessage_bind_snd {α : Type} (msg : Bytes) (f : Nat → Traceful α) (tr : ExecTrace) :
    ((Network.sendMessage msg >>= f).run tr).2.val =
      ((f tr.length).run (tr.append (NetE msg))).2.val :=
  CompTrace.CompRun.run_sendMessage_bind_snd msg f tr

theorem run_logMessageKeyAndStore_snd (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : Bytes) (n : UInt32) (rIdx parIdx : Nat) (st : TRState) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parIdx st).run tr).2.val =
      (tr.append (TREvE (.MessageKey s dir seed pqSalt n rIdx parIdx))).append (TRStE me st) :=
  CompTrace.CompRun.run_logMessageKeyAndStore_snd me s dir seed pqSalt n rIdx parIdx st tr

theorem bind_verifyMacAndDecrypt_at {Inv : ExecTrace → Prop} {α : Type}
    (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) {f : Bytes → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (hf : ∀ m : Bytes, Inv ((f m).run tr).2.val) :
    Inv (((verifyMacAndDecrypt st msg pqSalt seed >>= f).run tr).2.val) :=
  CompTrace.CompRun.bind_verifyMacAndDecrypt_at st msg pqSalt seed tr hInv fun m _ => hf m

theorem run_logMessageKeyAndStore_bind_snd {α : Type} (me : Participant) (s : SessionInfo)
    (dir : KeyDir) (seed pqSalt : Bytes) (n : UInt32) (rIdx parIdx : Nat) (st : TRState)
    (f : Nat → Traceful α) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parIdx st >>= f).run tr).2.val =
      ((f (tr.length + 1)).run ((tr.append
        (TREvE (.MessageKey s dir seed pqSalt n rIdx parIdx))).append (TRStE me st))).2.val := by
  rw [CompTrace.CompRun.run_logMessageKeyAndStore_bind_snd,
    show (tr.append (TREvE (.MessageKey s dir seed pqSalt n rIdx parIdx))).length = tr.length + 1 by
      rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]]

/-! ## Receiver-Chain Helpers -/

@[expose] def RecvChainInv (keys : HandshakeKeys) (c : RecvChain) : Prop :=
  (c.index = 0 ∧ c.rIdx = 1 ∧ c.chainKey = keys.ck) ∨
  (∃ n, c.index.toNat = n + 1 ∧ c.rIdx = 1 ∧ c.chainKey = chainKeyAt keys.ck (n + 1)) ∨
  (∃ rkChain pk sk n, (rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) ∧
    c.chainKey = chainKeyAt (createChain rkChain pk sk).2 n)

theorem chainKeyAt_add (ck : Bytes) :
    ∀ a b : Nat, chainKeyAt (chainKeyAt ck a) b = chainKeyAt ck (a + b)
  | 0, _ => by simp [chainKeyAt]
  | a + 1, b => by
    change chainKeyAt (chainKeyAt (kdfCk ck).1 a) b = chainKeyAt ck (a + 1 + b)
    rw [chainKeyAt_add (kdfCk ck).1 a b, Nat.add_right_comm]; rfl

end Symbolic.Swarm.COMPOSED.CompPresTRExp

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompPresTRExp
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.DyWP

/-! ## Private Receiver-Chain and Wire Helpers -/

private theorem pub_pqRatchet_of_parseTrSignalMsg {tr : ExecTrace} (hinv : SpqrInv tr)
    {raw : Bytes} {msg : TRSignalMsg} (hraw : Pub tr raw) (hparse : parseTrSignalMsg raw = some msg) :
    Pub tr msg.pqRatchet := by
  unfold DY.Libsignal.TripleRatchet.parseTrSignalMsg at hparse
  dsimp only [bind, Option.bind] at hparse
  rcases hsplit : Concat.split raw (raw.length - Trunc.trunc8Length) with _ | ⟨wire, mac⟩ <;>
    rw [hsplit] at hparse
  · cases hparse
  · dsimp only at hparse
    have hw := (Pub.inv_cat hinv
      ((Concat.concat_split raw (raw.length - Trunc.trunc8Length) wire mac hsplit).symm ▸ hraw)).1
    rcases hfields : TrWire.trWireMsgFields? wire with _ | x <;> rw [hfields] at hparse
    · cases hparse
    · dsimp only [pure] at hparse; injection hparse with hm; subst hm
      exact (Pub.inv_trWire hinv (TrWire.trWireMsg_of_fields? hfields ▸ hw)).2.2

private theorem skippedKeyOK_of_recvChainInv {tr : ExecTrace} {j : Nat} {keys : HandshakeKeys}
    {c : RecvChain} (hj : j < tr.length) (hkeys : HandshakeKeysAt tr j keys)
    (hc : RecvChainInv keys c) (m : Nat) : SkippedKeyOK tr (kdfCk (chainKeyAt c.chainKey m)).2 := by
  rcases hc with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨rkChain, pk, sk, n, hrk_c, hck⟩
  · exact ⟨j, keys, hj, hkeys, .inl ⟨m, hck ▸ rfl⟩⟩
  · exact ⟨j, keys, hj, hkeys, .inl ⟨n + 1 + m, by rw [hck, CompPresTRExp.chainKeyAt_add]⟩⟩
  · exact ⟨j, keys, hj, hkeys, .inr ⟨rkChain, pk, sk, n + m, hrk_c, by rw [hck, CompPresTRExp.chainKeyAt_add]⟩⟩

private theorem recvChainInv_of_consumeMessageKey {keys : HandshakeKeys}
    {c c' : RecvChain} {counter : UInt32} {seed : Bytes} (hc : RecvChainInv keys c)
    (hcons : consumeMessageKey c counter = some (seed, c')) : RecvChainInv keys c' := by
  have hle_idx := consumeMessageKey_le hcons
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  rename_i hnot_max
  injection hcons with hpair
  have hc'_eq : c' = { c with
      chainKey := (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1,
      index := counter + 1 } := (congrArg Prod.snd hpair).symm
  have hadd1 : (counter + 1).toNat = counter.toNat + 1 := by
    have hlt : counter.toNat < 4294967295 := Classical.byContradiction fun hge => hnot_max <|
      UInt32.eq_of_toBitVec_eq <| BitVec.eq_of_toNat_eq <| by
        have := counter.toBitVec.isLt; change counter.toNat < 4294967296 at this
        change counter.toNat = 4294967295; omega
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have hck_step := (chainKeyAt_succ_eq_kdfCk_fst c.chainKey (counter.toNat - c.index.toNat)).symm
  rw [hc'_eq]
  rcases hc with ⟨hidx0, hrIdx1, hck⟩ | ⟨n, hidx, hrIdx1, hck⟩ | ⟨rkChain, pk, sk, n, hrk_c, hck⟩
  · exact .inr (.inl ⟨counter.toNat, hadd1, hrIdx1, by
      have h0 : c.index.toNat = 0 := by rw [hidx0]; rfl
      rw [hck_step, hck, h0, Nat.sub_zero]⟩)
  · exact .inr (.inl ⟨counter.toNat, hadd1, hrIdx1, by
      rw [hck_step, hck, CompPresTRExp.chainKeyAt_add, hidx]
      exact congrArg (chainKeyAt keys.ck) (by omega)⟩)
  · exact .inr (.inr ⟨rkChain, pk, sk, n + (counter.toNat - c.index.toNat + 1), hrk_c, by
      rw [hck_step, hck, CompPresTRExp.chainKeyAt_add]⟩)

/-! ## State-Exposure Transitions -/

theorem preserves_exposeSpqr (me : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (exposeSpqr me stateIdx) := fun tr hinv =>
  step_exposeSpqr me stateIdx hinv fun st hst => by
    obtain ⟨j, keys, _, hkeys, hhs, _, hspqr, _, _, _⟩ := hinv.trStOK me st stateIdx hst
    have hle1 : tr ≤ tr.append (TREvE (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)) := by dy_le
    exact append_net_of_pub (append_trEv_nonSkip hinv)
      (SpqrStateFrom.pub_of_pub (hspqr.mono hle1) (.exp (.pqr
        ⟨st.sessionInfo me, j, ev_mono hle1 hhs, handshakeKeysAt_mono hle1 hkeys,
          .inl ⟨rfl, st.spqr, st.rIdx, CompTrace.eventLogged_here tr _⟩⟩)))

theorem preserves_exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    Preserves SpqrInv (exposeKey me stateIdx k) := fun tr hinv =>
  step_exposeKey me stateIdx k hinv
    (fun st hst => by
      obtain ⟨_, _, _, _, _, _, _, ⟨r, p, s, heq⟩, _, _⟩ := hinv.trStOK me st stateIdx hst
      exact append_net_of_pub (append_trEv_nonSkip hinv)
        ((heq ▸ Pub.exp (.rkRatchet r p s) : Pub tr st.rk).mono (by dy_le)))
    (fun st hst => by
      obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK me st stateIdx hst
      rcases hdhs with ⟨t, heq, hslot⟩ | ⟨t, msg, heq, hr, hn⟩
      · rw [heq]; exact append_net_of_pub (append_trEv_nonSkip hinv)
          (.rand (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl ⟨t, rfl, hslot.mono (by dy_le)⟩,
            st.sessionInfo me, st.rIdx, CompTrace.eventLogged_here tr _⟩))))))))
      · rw [heq]; exact append_net_of_pub (append_trEv_nonSkip hinv)
          (.rand (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr ⟨t, msg, rfl, hr.mono (by dy_le),
            hn.mono (by dy_le)⟩, st.sessionInfo me, st.rIdx, CompTrace.eventLogged_here tr _⟩)))))))))
    (fun st hst => by
      obtain ⟨j, keys, hj, hkeys, _, _, _, _, ⟨_, _, _, _, hrk_c, heq⟩, _⟩ :=
        hinv.trStOK me st stateIdx hst
      exact append_net_of_pub (append_trEv_nonSkip hinv)
        ((heq ▸ Pub.exp (.chainRatchet hj hkeys hrk_c) : Pub tr st.cks).mono (by dy_le)))
    (fun st pk c hst hfind => by
      obtain ⟨j, keys, hj, hkeys, hhs, _, _, _, _, hrecv⟩ := hinv.trStOK me st stateIdx hst
      rcases hrecv c (findRecvChain_mem hfind) with
          ⟨_, _, hck⟩ | ⟨_, _, _, hck⟩ | ⟨_, _, _, _, hrk_c, hck⟩
      · rw [hck]; exact append_net_of_pub (append_trEv_nonSkip hinv)
          (.exp (.ck0 ⟨st.sessionInfo me, j, ev_mono (by dy_le) hhs, handshakeKeysAt_mono (by dy_le) hkeys,
            .inr (.inl ⟨rfl, c.index, c.rIdx, CompTrace.eventLogged_here tr _⟩)⟩))
      · exact append_net_of_pub (append_trEv_nonSkip hinv)
          ((hck ▸ Pub.exp (.ckStep hj hkeys) : Pub tr c.chainKey).mono (by dy_le))
      · exact append_net_of_pub (append_trEv_nonSkip hinv)
          ((hck ▸ Pub.exp (.chainRatchet hj hkeys hrk_c) : Pub tr c.chainKey).mono (by dy_le)))

theorem preserves_exposeSkipped (skippedKeyEventIdx : Nat) :
    Preserves SpqrInv (exposeSkipped skippedKeyEventIdx) := fun tr hinv =>
  step_exposeSkipped skippedKeyEventIdx hinv fun s pk n seed rIdx src he => by
    obtain ⟨j, keys, hj, hkeys, hseed⟩ := hinv.skipOK s pk n seed rIdx src skippedKeyEventIdx he
    have hpub : Pub tr seed := hseed.elim (fun ⟨_, h⟩ => h ▸ .exp (.seedCk hj hkeys))
      fun ⟨_, _, _, _, hrk_c, h⟩ => h ▸ .exp (.seedRatchet hj hkeys hrk_c)
    exact append_net_of_pub (append_trEv_nonSkip hinv) (hpub.mono (by dy_le))

/-! ## Messaging Transitions -/

theorem preserves_messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (messageEncryptAbort me stateIdx) :=
  CompStepWP.preserves_messageEncryptAbort (fun _ n h => append_rnd n h) me stateIdx

theorem preserves_messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    Preserves SpqrInv (messageEncrypt me stateIdx coinsLen pqIdx) := fun tr hinv =>
  step_messageEncrypt me stateIdx coinsLen pqIdx hinv
    (fun st _ _ => append_net_of_pub (append_rnd coinsLen (append_rnd 32 hinv))
      (spqrSendKey_of st.spqr _))
    fun st pqSalt hst _ _ _ => by
      obtain ⟨j, keys, hj, hkeys, hhs, hdhs, hspqr, hrk, ⟨rkC, pkC, skC, nC, hrkC, hcks⟩, hrecv⟩ :=
        hinv.trStOK me st stateIdx hst
      let m := rnd tr.length 32; let tr1 := tr.append (RndE 32)
      let coins := rnd tr1.length coinsLen; let tr2 := tr1.append (RndE coinsLen)
      let key := (Spqr.spqrSend st.spqr coins).2.1; let tr3 := tr2.append (NetE key)
      let tr4 := tr3.append (TREvE (.Sent me st.peer (dhPk st.dhs) st.ns m))
      have hinv4 : SpqrInv tr4 := append_trEv_nonSkip
        (append_net_of_pub (append_rnd coinsLen (append_rnd 32 hinv)) (spqrSendKey_of st.spqr coins))
      have hlen1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hlen2 : tr2.length = tr.length + 2 := by simp [tr2, hlen1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hlen3 : tr3.length = tr.length + 3 := by simp [tr3, hlen2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hr_m : RandAt tr4 tr.length 32 := RandAt.mono (by dy_le) (CompTrace.randAt_here tr 32)
      have hr_c : RandAt tr4 (tr.length + 1) coinsLen :=
        hlen1 ▸ RandAt.mono (by dy_le) (CompTrace.randAt_here tr1 coinsLen)
      have hn_k : NetAt tr4 key (tr.length + 2) :=
        hlen2 ▸ NetAt.mono (by dy_le) (CompTrace.at?_append_here tr2 (NetE key))
      have hev : tr4.EventLoggedAt (TREvent.Sent me st.peer (dhPk st.dhs) st.ns m) (tr.length + 3) :=
        hlen3 ▸ CompTrace.eventLoggedAt_here tr3 _
      have hm4 : Pub tr4 m :=
        .rand (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, hr_m, hr_c, hn_k, _, hev⟩))))))))
      have hc4 : Pub tr4 coins :=
        .rand (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          ⟨_, _, _, congrArg (rnd · coinsLen) hlen1, hr_m, hr_c, hn_k, _, hev⟩))))))))
      let st' : TRState :=
        { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }
      have hst'_ok4 : TRStateOK tr4 me st' :=
        ⟨j, keys, Nat.lt_of_lt_of_le hj (Trace.length_le _ _ (by dy_le)), handshakeKeysAt_mono (by dy_le) hkeys,
         ev_mono (by dy_le) hhs, hdhs.imp (RatchetAt.mono (by dy_le)) (TRRatchetAt.mono (by dy_le)),
         SpqrStateFrom.of_spqrSend (hspqr.mono (by dy_le)) hc4, hrk,
         ⟨rkC, pkC, skC, nC + 1, hrkC, by dsimp only [st']; rw [hcks, ← chainKeyAt_succ_eq_kdfCk_fst]⟩, hrecv⟩
      have hinv6 : SpqrInv ((tr4.append
          (TREvE (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx))).append
          (TRStE me st')) :=
        append_trSt (append_trEv_nonSkip hinv4) (hst'_ok4.mono (by dy_le))
      have hdh4 : Pub tr4 (dhPk st.dhs) := hdhs.elim
        (fun h => .dhPub (.inr (.inr (.inr (.inr (.inl (h.mono (by dy_le))))))))
        (fun h => .dhPub (.inr (.inr (.inr (.inr (.inr (h.mono (by dy_le))))))))
      let mk := trMsgKeys pqSalt (kdfCk st.cks).2
      let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn
        (SymEnc.symEnc mk.cipherKey mk.iv m) (Spqr.spqrSend st.spqr coins).2.2
      have hcat4 : Pub tr4 (Concat.concat wire (computeMac mk.macKey st.myIk st.peerIk wire)) :=
        .cat (.trWire hdh4 (.enc hm4) (spqrSendMsg_of st.spqr coins))
          (.truncHonest ⟨j, keys, rkC, pkC, skC, nC, pqSalt, st.myIk, st.peerIk, wire,
            Nat.lt_of_lt_of_le hj (Trace.length_le _ _ (by dy_le)), handshakeKeysAt_mono (by dy_le) hkeys,
            hrkC, by dsimp only [mk]; rw [hcks]⟩)
      exact append_net_of_pub hinv6 (hcat4.mono (by dy_le))

theorem preserves_messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves SpqrInv (messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx) :=
  fun tr hinv =>
    step_messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx hinv
      (fun _ _ _ _ hspqr => append_net_of_pub hinv (spqrRecvKey_of hspqr))
      fun st msg raw s pk n seed rIdx _ spqr' key pqSalt m hst hraw _ hparse _ _ _ _ _ hspqr _ _ _ => by
        obtain ⟨j, keys, hj, hkeys, hhs, hdhs, hspqr_ok, hrk, hcks, hrecv⟩ :=
          hinv.trStOK me st stateIdx hst
        have hpq := pub_pqRatchet_of_parseTrSignalMsg hinv
          (hinv.netPub raw (CompTrace.NetMsgAt.baseAttackerKnows hraw)) hparse
        have hinv1 := append_net_of_pub hinv (spqrRecvKey_of hspqr)
        refine append_trSt (append_trEv_nonSkip (append_trEv_nonSkip (append_trEv_nonSkip hinv1)))
          ⟨j, keys, Nat.lt_of_lt_of_le hj (Trace.length_le _ _ (by dy_le)), handshakeKeysAt_mono (by dy_le) hkeys,
           ev_mono (by dy_le) hhs, hdhs.imp (RatchetAt.mono (by dy_le)) (TRRatchetAt.mono (by dy_le)),
           (SpqrStateFrom.of_spqrRecv hspqr hspqr_ok hpq).mono (by dy_le), hrk, hcks, hrecv⟩

private theorem spqrInv_decryptTail {tr : ExecTrace} (hinv : SpqrInv tr)
    (me : Participant) (srcIdx : Nat) (st : TRState) (msg : TRSignalMsg)
    (c c' : RecvChain) (seed pqSalt m spqr' : Bytes)
    {j : Nat} {keys : HandshakeKeys} (hj : j < tr.length) (hkeys : HandshakeKeysAt tr j keys)
    (hhs : tr.EventLogged (ComposedEvent.HandshakeSession (st.sessionInfo me) j))
    (hdhs : RatchetAt tr st.dhs ∨ TRRatchetAt tr st.dhs)
    (hspqr' : SpqrStateFrom tr keys.pqr spqr')
    (hrk : ∃ r p s, st.rk = (createChain r p s).1)
    (hcks : ∃ rkC pk sk n, (rkC = keys.rk ∨ ∃ r₀ p₀ s₀, rkC = (createChain r₀ p₀ s₀).1) ∧
      st.cks = chainKeyAt (createChain rkC pk sk).2 n)
    (hrecv : ∀ d ∈ st.recv, RecvChainInv keys d) (hc_inv : RecvChainInv keys c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c')) :
    SpqrInv ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val :=
  step_decryptTail (P := SpqrInv) me srcIdx st msg c c' seed pqSalt m spqr' hcons hinv
    (fun t' k _ _ _ hle hinv' =>
      append_trEv hinv' fun _ _ _ _ _ _ h => by
        cases h
        exact skippedKeyOK_of_recvChainInv
          (Nat.lt_of_lt_of_le hj (Trace.length_le _ _ hle)) (handshakeKeysAt_mono hle hkeys) hc_inv k)
    fun tSkip hle _ hinvSkip => by
      have hle_mk : tr ≤ (tSkip.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))).append
          (TREvE (.MessageKey (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx)) :=
        Trace.le_trans _ _ _ hle (by dy_le)
      have hc'_inv := recvChainInv_of_consumeMessageKey hc_inv hcons
      refine append_trSt (append_trEv_nonSkip (append_trEv_nonSkip hinvSkip))
        ⟨j, keys, Nat.lt_of_lt_of_le hj (Trace.length_le _ _ hle_mk), handshakeKeysAt_mono hle_mk hkeys,
         ev_mono hle_mk hhs, hdhs.imp (RatchetAt.mono hle_mk) (TRRatchetAt.mono hle_mk),
         hspqr'.mono hle_mk, hrk, hcks, fun d hd => ?_⟩
      obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.mp hd
      split at hc₀_eq
      · exact hc₀_eq ▸ hc'_inv
      · exact hrecv d (hc₀_eq ▸ hc₀_mem)

theorem preserves_messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves SpqrInv (messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := fun tr hinv =>
  step_messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx hinv (append_rnd 32 hinv)
    (fun t _ _ _ _ ht hspqr => by
      rcases ht with rfl | rfl
      · exact append_net_of_pub hinv (spqrRecvKey_of hspqr)
      · exact append_net_of_pub (append_rnd 32 hinv) (spqrRecvKey_of hspqr))
    (fun st msg raw c c' seed spqr' key pqSalt m hst hraw _ hparse hfind hcons hspqr _ _ _ => by
      obtain ⟨j, keys, hj, hkeys, hhs, hdhs, hspqr_ok, hrk, hcks, hrecv⟩ :=
        hinv.trStOK me st stateIdx hst
      have hpq := pub_pqRatchet_of_parseTrSignalMsg hinv
        (hinv.netPub raw (CompTrace.NetMsgAt.baseAttackerKnows hraw)) hparse
      have hinv1 := append_net_of_pub hinv (spqrRecvKey_of hspqr)
      exact spqrInv_decryptTail hinv1 me stateIdx st msg c c' seed pqSalt m spqr'
        (Nat.lt_of_lt_of_le hj (Trace.length_le _ _ (by dy_le))) (handshakeKeysAt_mono (by dy_le) hkeys)
        (ev_mono (by dy_le) hhs) (hdhs.imp (RatchetAt.mono (by dy_le)) (TRRatchetAt.mono (by dy_le)))
        ((SpqrStateFrom.of_spqrRecv hspqr hspqr_ok hpq).mono (by dy_le)) hrk hcks hrecv
        (hrecv c (findRecvChain_mem hfind)) hcons)
    (fun st0 msg raw c' seed spqr' key pqSalt m hst0 hraw _ hparse _ _ hcons hspqr _ _ _ => by
      obtain ⟨j, keys, hj, hkeys, hhs, _, hspqr_ok, ⟨r₀, p₀, s₀, hrk_eq⟩, _, hrecv⟩ :=
        hinv.trStOK me st0 stateIdx hst0
      have hpq := pub_pqRatchet_of_parseTrSignalMsg hinv
        (hinv.netPub raw (CompTrace.NetMsgAt.baseAttackerKnows hraw)) hparse
      let tr1 := tr.append (RndE 32); let tr2 := tr1.append (NetE key)
      have hlen1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hc_new_inv : RecvChainInv keys (nextRecvChain st0 msg.ratchetKey) :=
        .inr (.inr ⟨st0.rk, msg.ratchetKey, st0.dhs, 0, .inr ⟨r₀, p₀, s₀, hrk_eq⟩, rfl⟩)
      exact spqrInv_decryptTail
        (append_trEv_nonSkip (append_trEv_nonSkip
          (append_net_of_pub (append_rnd 32 hinv) (spqrRecvKey_of hspqr))))
        me stateIdx (ratchetNextSt st0 msg.ratchetKey (rnd tr.length 32))
        msg (nextRecvChain st0 msg.ratchetKey) c' seed pqSalt m spqr'
        (Nat.lt_of_lt_of_le hj (Trace.length_le _ _ (by dy_le))) (handshakeKeysAt_mono (by dy_le) hkeys)
        (ev_mono (by dy_le) hhs)
        (.inr ⟨tr.length, key, rfl, RandAt.mono (by dy_le) (CompTrace.randAt_here tr 32),
          hlen1 ▸ NetAt.mono (by dy_le) (CompTrace.at?_append_here tr1 (NetE key))⟩)
        ((SpqrStateFrom.of_spqrRecv hspqr hspqr_ok hpq).mono (by dy_le))
        ⟨(createChain st0.rk msg.ratchetKey st0.dhs).1, msg.ratchetKey, rnd tr.length 32, rfl⟩
        ⟨(createChain st0.rk msg.ratchetKey st0.dhs).1, msg.ratchetKey, rnd tr.length 32, 0,
          .inr ⟨st0.rk, msg.ratchetKey, st0.dhs, rfl⟩, rfl⟩
        (fun d hd => (List.mem_append.mp (List.mem_of_mem_drop hd)).elim (hrecv d)
          fun h => List.mem_singleton.mp h ▸ hc_new_inv)
        hc_new_inv hcons)

end Symbolic.Swarm.COMPOSED.CompInv
