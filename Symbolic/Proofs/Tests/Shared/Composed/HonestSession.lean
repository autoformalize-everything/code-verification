/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.Runs -- proof-setup: allow-public-import
import Init.Data.String.Defs
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
public import Symbolic.Tests.ModelNonVacuity
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.KdfExtract

/-!
# Shared Honest Session Traces for `DY.Libsignal.Composed`

Constructs two reachable, compromise-free execution traces of the composed protocol: `wTr`, a
90-entry multi-step session without a one-time prekey (`t1 .. t15`), and `wTrOpk`, a 52-entry
session with a one-time prekey (`t4Opk .. t7Opk`), together with reachability, event, and
`NoCompromise` / `HonestRun` lemmas on their prefixes.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.Composed.HonestSession

open Symbolic.Proofs.DyWP.ComposedWP (at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev_false evIdxOf_eq_nil_of_le evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? isCanonicalKey_dhPk isCurrentSnapshot_append_self isCurrentSnapshot_append_st_ne mem_evIdxOf messageSentAt_of_at? nil_len not_logged_of_evIdxOf someEventB_append_false someEventB_append_non someEventB_nil someEventB_of_evIdxOf_nil x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_agree spqrRecv_not_init)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.aliceStart
  Runs.aliceStartOpk Runs.bobStart Runs.bobStartOpk Runs.exposeCkr Runs.exposeCks
  Runs.genOneTimePrekey Runs.genPQPrekey Runs.genSignedPrekey Runs.messageDecrypt_noRatchet
  Runs.messageDecrypt_ratchet Runs.messageEncrypt Runs.registerIdentity StP StT aliceOut
  aliceOutOpk aliceOutOpt aliceSt aliceStart_reachable aliceTr aliceTrOpk aliceTrOpt
  aliceTrOpt_le bobAgreement_honest bobAgreement_honest_opk bobSt0 bobStart_reachable
  createChain_comm dec_ok dhPk_rnd_ne encMsg encSig encSt encTr encTr_le encTr_len encTr_msg_at
  encTr_pq_at encTr_pq_pre encTr_st_at evIdxOf_aliceTrOpt_false evIdxOf_encTr_pq exposeCkrTr
  exposeCksTr exposeKey_reachable genOneTimePrekeyTr genOneTimePrekey_reachable genPQPrekeyTr
  genPQPrekey_reachable genSignedPrekeyTr genSignedPrekey_reachable isCurrentSnapshot_encTr_ne
  isCurrentSnapshot_encTr_self mac_ok messageDecrypt_reachable messageEncrypt_reachable notInit_recv
  notInit_send parse_encMsg ratchetState reach_of_runs recvKey recvSt registerIdentityTr
  registerIdentity_reachable rnd runs_cast skipTr skipTr_zero)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed
open TripleRatchet
  (RecvChain kdfCk createChain maxReceiverChains findRecvChain setRecvChain TRState TREvent spqrB2A)
open PQXDH
  (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles AliceHandshakeOut encodeEC
   encodeKEM NoCompromise HonestRun)

/-! ## Honest Session Trace `wTr` (without OPK) -/

abbrev ikA : Bytes := rnd 0 32
abbrev ikB : Bytes := rnd 5 32
abbrev spkB : Bytes := rnd 10 32
abbrev spkNonce : Bytes := rnd 11 64
abbrev pqskB : Bytes := rnd 16 64
abbrev pqNonce : Bytes := rnd 17 64

@[expose] def t1 : ExecTrace := ((PQXDH.registerIdentity "alice").run Trace.nil).2.val
@[expose] def t2 : ExecTrace := ((PQXDH.registerIdentity "bob").run t1).2.val
@[expose] def t3 : ExecTrace := ((PQXDH.genSignedPrekey "bob" 9).run t2).2.val
@[expose] def t4 : ExecTrace := ((PQXDH.genPQPrekey "bob" 9).run t3).2.val

theorem t1_eq : t1 = registerIdentityTr Trace.nil "alice" :=
  (Runs.registerIdentity (by unfold PQXDH.isRegisteredB; rw [someEventB_nil]; rfl)).2

theorem t1_length : t1.length = 5 := by rw [t1_eq]; simp only [registerIdentityTr, dylean_trace_simps]

theorem t2_eq : t2 = registerIdentityTr t1 "bob" := by
  refine (Runs.registerIdentity ?_).2
  unfold PQXDH.isRegisteredB; rw [t1_eq]; dsimp only [registerIdentityTr]
  rw [someEventB_append_non _ _ _ rfl (someEventB_append_non _ _ _ rfl
    (someEventB_append_non _ _ _ rfl (someEventB_append_false _ _ _ rfl
      (someEventB_append_non _ _ _ rfl (someEventB_nil _)))))]
  rfl

theorem t2_length : t2.length = 10 := by rw [t2_eq]; simp only [registerIdentityTr, t1_length, dylean_trace_simps]

theorem t1_le_t2 : t1 ≤ t2 := by rw [t2_eq]; dsimp only [registerIdentityTr]; dy_le

theorem t2_bobId_at : t2.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) := by
  rw [t2_eq]; dsimp only [registerIdentityTr]; rw [t1_length]; dy_at [t1_length]

theorem t3_eq : t3 = genSignedPrekeyTr t2 "bob" ikB := (Runs.genSignedPrekey t2_bobId_at).2

theorem t3_length : t3.length = 16 := by rw [t3_eq]; simp only [genSignedPrekeyTr, t2_length, dylean_trace_simps]

theorem t2_le_t3 : t2 ≤ t3 := by rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_le

theorem t3_bobId_at : t3.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) :=
  at?_mono t2_le_t3 t2_bobId_at

theorem t4_eq : t4 = genPQPrekeyTr t3 "bob" ikB := (Runs.genPQPrekey t3_bobId_at).2

theorem t4_length : t4.length = 22 := by rw [t4_eq]; simp only [genPQPrekeyTr, t3_length, dylean_trace_simps]

theorem t3_le_t4 : t3 ≤ t4 := by rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_le
theorem t2_le_t4 : t2 ≤ t4 := Trace.le_trans _ _ _ t2_le_t3 t3_le_t4
theorem t1_le_t4 : t1 ≤ t4 := Trace.le_trans _ _ _ t1_le_t2 t2_le_t4

theorem t4_ikA_at : t4.at? 2 = some (NetE (dhPk ikA)) := by
  refine at?_mono t1_le_t4 ?_; rw [t1_eq]; dsimp only [registerIdentityTr]; rw [nil_len]; dy_at []

theorem t4_ikB_at : t4.at? 7 = some (NetE (dhPk ikB)) := by
  refine at?_mono t2_le_t4 ?_; rw [t2_eq]; dsimp only [registerIdentityTr]; rw [t1_length]; dy_at [t1_length]

theorem t4_facts :
    t4.at? 1 = some (EvP (.IdentityRegistered "alice" (dhPk ikA) (Signature.vk ikA) true)) ∧
    t4.at? 4 = some (StP "alice" { kind := .identity, sk := ikA }) ∧
    t4.at? 6 = some (EvP (.IdentityRegistered "bob" (dhPk ikB) (Signature.vk ikB) true)) ∧
    t4.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) ∧
    t4.at? 13 = some (StP "bob" { kind := .signedPrekey, sk := spkB }) ∧
    t4.at? 14 = some (NetE (dhPk spkB)) ∧
    t4.at? 15 = some (NetE (Signature.sign ikB spkNonce (encodeEC (dhPk spkB)))) ∧
    t4.at? 19 = some (StP "bob" { kind := .pqPrekey, sk := pqskB }) ∧
    t4.at? 20 = some (NetE (kemPk pqskB)) ∧
    t4.at? 21 = some (NetE (Signature.sign ikB pqNonce (encodeKEM (kemPk pqskB)))) := by
  refine ⟨?_, ?_, ?_, at?_mono t3_le_t4 t3_bobId_at, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine at?_mono t1_le_t4 ?_; rw [t1_eq]; dsimp only [registerIdentityTr]; rw [nil_len]; dy_at []
  · refine at?_mono t1_le_t4 ?_; rw [t1_eq]; dsimp only [registerIdentityTr]; rw [nil_len]; dy_at []
  · refine at?_mono t2_le_t4 ?_; rw [t2_eq]; dsimp only [registerIdentityTr]; rw [t1_length]; dy_at [t1_length]
  all_goals first
    | (refine at?_mono t3_le_t4 ?_; rw [t3_eq]; dsimp only [genSignedPrekeyTr]; rw [t2_length]; dy_at [t2_length]; done)
    | (rw [t4_eq]; dsimp only [genPQPrekeyTr]; rw [t3_length]; dy_at [t3_length])

@[expose] def bh1 : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := none }
@[expose] def t5 : ExecTrace := aliceTr t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)

theorem t5_length : t5.length = 31 := by dsimp only [t5]; simp only [dylean_trace_simps, t4_length]

theorem t5_runs : Runs (Composed.aliceStart "alice" "bob" 4 6 bh1) t4 30 t5 := by
  obtain ⟨_, ha4, hb6, _, _, hs14, hs15, _, hp20, hp21⟩ := t4_facts
  exact runs_cast (Runs.aliceStart (h := bh1) ha4 hb6 hs14 hs15 hp20 hp21 (Signature.verify_sign _ _ _)
    (Signature.verify_sign _ _ _) rfl (x25519LowOrder_dhPk spkB)) (by rw [t4_length]) rfl

abbrev o1 : AliceHandshakeOut := aliceOut t4 ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
abbrev keys1 : HandshakeKeys := o1.keys
abbrev dhsA : Bytes := rnd 24 32
@[expose] def stA0 : TRState := aliceSt "bob" o1 dhsA

abbrev m0 : Bytes := rnd 31 32
abbrev coins0 : Bytes := rnd 32 32
@[expose] def key0 : Bytes := (Spqr.spqrSend stA0.spqr coins0).2.1
@[expose] def pqm0 : Bytes := (Spqr.spqrSend stA0.spqr coins0).2.2
@[expose] def t6 : ExecTrace := encTr t5 "alice" 30 stA0 key0
@[expose] def stA1 : TRState := encSt stA0 coins0

theorem t6_length : t6.length = 38 := by dsimp only [t6]; simp only [dylean_trace_simps, t5_length]

theorem t6_runs : Runs (TripleRatchet.messageEncrypt "alice" 30 32 33) t5 37 t6 :=
  runs_cast (Runs.messageEncrypt (tr := t5) (stH := 30) (pqH := 33) (st := stA0) (pq := key0)
    (by dsimp only [t5, aliceTr, aliceTrOpt, stA0, dhsA]; rw [show rnd (t4.length + 2) 32 = rnd 24 32 by rw [t4_length]]; dy_at [t4_length])
    (by decide) (encTr_pq_pre t5 stA0 key0 (by rw [t5_length]; rfl) (by rw [t5_length])))
    (by rw [t5_length]) rfl

abbrev m1 : Bytes := rnd 38 32
abbrev coins1 : Bytes := rnd 39 32
@[expose] def key1 : Bytes := (Spqr.spqrSend stA1.spqr coins1).2.1
@[expose] def pqm1 : Bytes := (Spqr.spqrSend stA1.spqr coins1).2.2
@[expose] def t7 : ExecTrace := encTr t6 "alice" 36 stA1 key1
@[expose] def stA2 : TRState := encSt stA1 coins1

theorem t7_length : t7.length = 45 := by dsimp only [t7]; simp only [dylean_trace_simps, t6_length]

theorem t7_runs : Runs (TripleRatchet.messageEncrypt "alice" 36 32 40) t6 44 t7 :=
  runs_cast (Runs.messageEncrypt (tr := t6) (stH := 36) (pqH := 40) (st := stA1) (pq := key1)
    (encTr_st_at t5 "alice" 30 stA0 stA1 key0 (by rw [t5_length]; rfl) (by rw [t5_length]))
    (by decide) (encTr_pq_pre t6 stA1 key1 (by rw [t6_length]; rfl) (by rw [t6_length])))
    (by rw [t6_length]) rfl

@[expose] def kh1 : BobKeyHandles := { ik := 9, spk := 13, pqspk := 19, opk := none }
@[expose] def mh1 : PreKeyMsgHandles := { ek := 25, ct := 26, msg := 37 }
abbrev dhsB1 : Bytes := rnd 45 32
@[expose] def stB00 : TRState := bobSt0 "alice" ikB spkB (dhPk ikA) keys1 (encSig stA0 coins0 key0 m0)
@[expose] def stB0' : TRState := (ratchetState stB00 (dhPk dhsA) dhsB1).1
@[expose] def cB : RecvChain := (ratchetState stB00 (dhPk dhsA) dhsB1).2
@[expose] def cB' : RecvChain := { cB with chainKey := (kdfCk cB.chainKey).1, index := 1 }
@[expose] def seedB0 : Bytes := (kdfCk cB.chainKey).2
@[expose] def stB1 : TRState := { stB0' with recv := [cB'], spqr := recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm0 }

theorem recv8 : Spqr.spqrRecv stB0'.spqr pqm0 1 = some (recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm0, key0) :=
  spqrRecv_init_agree keys1.pqr coins0 pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _)

@[expose] def t8 : ExecTrace :=
  let tr1 := (t7.append (RndE 32)).append (NetE key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB1)))).append
      (EvT (.HonestDH (stB0'.sessionInfo "bob") dhsB1 0))).append
      (EvC (.HandshakeSession (stB0'.sessionInfo "bob") 47))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 m0))).append
    (EvT (.MessageKey (stB0'.sessionInfo "bob") .receiver seedB0 key0 0 2 53))).append
    (StT "bob" stB1)

theorem t8_length : t8.length = 54 := by dsimp only [t8]; simp only [dylean_trace_simps, t7_length]

theorem seedB0_eq : (kdfCk stA0.cks).2 = seedB0 := by
  show (kdfCk (createChain keys1.rk (dhPk spkB) dhsA).2).2 = (kdfCk (createChain keys1.rk (dhPk dhsA) spkB).2).2
  rw [createChain_comm keys1.rk dhsA spkB]

theorem t8_runs : Runs (Composed.bobStart "bob" "alice" kh1 1 mh1 33 1) t7 53 t8 := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have h57 : t5 ≤ t7 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (encTr_le _ _ _ _ _)
  have h47 : t4 ≤ t7 := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h57
  have hset : setRecvChain stB0'.recv cB' = [cB'] := by simp [setRecvChain, stB0', ratchetState, cB', cB, stB00, bobSt0, maxReceiverChains]
  exact runs_cast (Runs.bobStart (kh := kh1) (mh := mh1) (keys := keys1) (msg := encSig stA0 coins0 key0 m0)
    (t := encMsg stA0 coins0 key0 m0) (st' := stB0') (c := cB) (c' := cB') (seed := seedB0) (pq := key0) (m := m0)
    (at?_mono h47 hb9) (at?_mono h47 hs13) (at?_mono h47 hp19) rfl (at?_mono h47 ha1)
    (at?_mono h57 (by dsimp only [t5, aliceTr, aliceTrOpt]; dy_at [t4_length, mh1]))
    (at?_mono h57 (by dsimp only [t5, aliceTr, aliceTrOpt]; dy_at [t4_length, mh1])) (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    (at?_mono (encTr_le _ _ _ _ _) (encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length]; rfl)))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) (by rw [t7_length]; rfl) rfl recv8
    (at?_mono (by dy_le) (at?_mono (encTr_le _ _ _ _ _) (encTr_pq_at t5 "alice" 30 stA0 key0 key0 (by rw [t5_length]; rfl) (by rw [t5_length]))))
    (mac_ok seedB0_eq rfl rfl) (dec_ok seedB0_eq) (stOut := stB1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t7_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [t8]; simp only [dylean_trace_simps, t7_length]; rfl)

@[expose] def cB'' : RecvChain := { cB' with chainKey := (kdfCk cB'.chainKey).1, index := 2 }
@[expose] def seedB1 : Bytes := (kdfCk cB'.chainKey).2
@[expose] def stB2 : TRState := { stB1 with recv := [cB''], spqr := recvSt stB1.spqr pqm1 }

theorem recv9 : Spqr.spqrRecv stB1.spqr pqm1 2 = some (stB2.spqr, recvKey stB1.spqr pqm1) :=
  spqrRecv_not_init _ _ _ (notInit_recv _ _) (bytesToLiteral_spqrSendMsg _ _)

@[expose] def t9 : ExecTrace :=
  let tr0 := t8.append (NetE (recvKey stB1.spqr pqm1))
  ((tr0.append (EvT (.Received "bob" "alice" (dhPk dhsA) 1 m1))).append
    (EvT (.MessageKey (stB1.sessionInfo "bob") .receiver seedB1 key1 1 2 53))).append (StT "bob" stB2)

theorem t9_length : t9.length = 58 := by dsimp only [t9]; simp only [dylean_trace_simps, t8_length]

theorem seedB1_eq : (kdfCk stA1.cks).2 = seedB1 := by
  show (kdfCk (kdfCk (createChain keys1.rk (dhPk spkB) dhsA).2).1).2 = (kdfCk (kdfCk (createChain keys1.rk (dhPk dhsA) spkB).2).1).2
  rw [createChain_comm keys1.rk dhsA spkB]

theorem t9_runs : Runs (TripleRatchet.messageDecrypt "bob" 53 44 40 2) t8 57 t9 := by
  have h78 : t7 ≤ t8 := by dsimp only [t8]; dy_le
  exact runs_cast (Runs.messageDecrypt_noRatchet (st := stB1) (msg := encSig stA1 coins1 key1 m1)
    (t := encMsg stA1 coins1 key1 m1) (c := cB') (c' := cB'') (pq := key1) (seed := seedB1) (m := m1)
    (by dsimp only [t8]; dy_at [t7_length])
    (at?_mono h78 (encTr_msg_at t6 "alice" 36 stA1 coins1 key1 m1 (by rw [t6_length]) (by rw [t6_length]) (by rw [t6_length])))
    (parse_encMsg _ _ _ _) rfl
    (by simp [findRecvChain, stB1, encSig, stA1, encSt, stA0, aliceSt, cB', cB, ratchetState])
    rfl recv9
    (at?_mono (Trace.append_le _ _) (at?_mono h78 (encTr_pq_at t6 "alice" 36 stA1 key1 key1 (by rw [t6_length]; rfl) (by rw [t6_length]))))
    (mac_ok seedB1_eq rfl rfl) (dec_ok seedB1_eq) (stOut := stB2) (by simp [setRecvChain, stB1, cB'', cB']; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t8_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

abbrev m2 : Bytes := rnd 58 32
abbrev coins2 : Bytes := rnd 59 32
@[expose] def key2 : Bytes := (Spqr.spqrSend stB2.spqr coins2).2.1
@[expose] def pqm2 : Bytes := (Spqr.spqrSend stB2.spqr coins2).2.2
@[expose] def t10 : ExecTrace := encTr t9 "bob" 57 stB2 key2
@[expose] def stB3 : TRState := encSt stB2 coins2

theorem t10_length : t10.length = 65 := by dsimp only [t10]; simp only [dylean_trace_simps, t9_length]

theorem t10_runs : Runs (TripleRatchet.messageEncrypt "bob" 57 32 60) t9 64 t10 :=
  runs_cast (Runs.messageEncrypt (tr := t9) (stH := 57) (pqH := 60) (st := stB2) (pq := key2)
    (by dsimp only [t9]; dy_at [t8_length]) (by decide)
    (encTr_pq_pre t9 stB2 key2 (by rw [t9_length]; rfl) (by rw [t9_length])))
    (by rw [t9_length]) rfl

abbrev dhsA2 : Bytes := rnd 65 32
@[expose] def stA3' : TRState := (ratchetState stA2 (dhPk dhsB1) dhsA2).1
@[expose] def cA1 : RecvChain := (ratchetState stA2 (dhPk dhsB1) dhsA2).2
@[expose] def cA1' : RecvChain := { cA1 with chainKey := (kdfCk cA1.chainKey).1, index := 1 }
@[expose] def cA0 : RecvChain := { ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }
@[expose] def stA4 : TRState := { stA3' with recv := [cA0, cA1'], spqr := recvSt stA2.spqr pqm2 }
@[expose] def seedA1 : Bytes := (kdfCk cA1.chainKey).2

theorem recv11 : Spqr.spqrRecv stA3'.spqr pqm2 1 = some (stA4.spqr, recvKey stA2.spqr pqm2) :=
  spqrRecv_not_init _ _ _ (notInit_send _ _) (bytesToLiteral_spqrSendMsg _ _)

@[expose] def t11 : ExecTrace :=
  let tr1 := (((t10.append (RndE 32)).append (NetE (recvKey stA2.spqr pqm2))).append
    (EvT (.DHRatchet "alice" "bob" (dhPk dhsB1) (dhPk dhsA2)))).append
    (EvT (.HonestDH (stA3'.sessionInfo "alice") dhsA2 1))
  ((tr1.append (EvT (.Received "alice" "bob" (dhPk dhsB1) 0 m2))).append
    (EvT (.MessageKey (stA3'.sessionInfo "alice") .receiver seedA1 key2 0 3 43))).append (StT "alice" stA4)

theorem t11_length : t11.length = 72 := by dsimp only [t11]; simp only [dylean_trace_simps, t10_length]

theorem seedA1_eq : (kdfCk stB2.cks).2 = seedA1 := by
  show (kdfCk (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2).2 =
    (kdfCk (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1) dhsA).2).2
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsA dhsB1]

theorem t11_runs : Runs (TripleRatchet.messageDecrypt "alice" 43 64 60 1) t10 71 t11 := by
  have h7_10 : t7 ≤ t10 := Trace.le_trans t7 t8 t10 (by dsimp only [t8]; dy_le)
    (Trace.le_trans t8 t9 t10 (by dsimp only [t9]; dy_le) (encTr_le _ _ _ _ _))
  have hne : dhPk spkB ≠ dhPk dhsB1 := dhPk_rnd_ne (by decide)
  have ho1 : o1.spk = dhPk spkB := rfl
  have hset : setRecvChain stA3'.recv cA1' = [cA0, cA1'] := by
    simp [setRecvChain, stA3', ratchetState, cA1', cA1, stA2, stA1, encSt, stA0, aliceSt, cA0, ho1, hne, maxReceiverChains]
  have hfind : findRecvChain stA2.recv (dhPk dhsB1) = none := by
    simp [findRecvChain, stA2, stA1, encSt, stA0, aliceSt, ho1, hne]
  exact runs_cast (Runs.messageDecrypt_ratchet (st := stA2) (st' := stA3') (c := cA1) (c' := cA1')
    (msg := encSig stB2 coins2 key2 m2) (t := encMsg stB2 coins2 key2 m2) (pq := key2) (seed := seedA1) (m := m2)
    (at?_mono h7_10 (encTr_st_at t6 "alice" 36 stA1 stA2 key1 (by rw [t6_length]; rfl) (by rw [t6_length])))
    (encTr_msg_at t9 "bob" 57 stB2 coins2 key2 m2 (by rw [t9_length]) (by rw [t9_length]) (by rw [t9_length]))
    (parse_encMsg _ _ _ _) rfl hfind
    (x25519LowOrder_dhPk dhsB1) (by rw [t10_length]; rfl) rfl recv11
    (at?_mono (by dy_le) (encTr_pq_at t9 "bob" 57 stB2 key2 key2 (by rw [t9_length]; rfl) (by rw [t9_length])))
    (mac_ok seedA1_eq rfl rfl) (dec_ok seedA1_eq) (stOut := stA4) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t10_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

@[expose] def t12 : ExecTrace := exposeCkrTr t11 "alice" stA4 cA0
@[expose] def t13 : ExecTrace := exposeCksTr t12 "alice" stA4

theorem t12_length : t12.length = 74 := by dsimp only [t12, exposeCkrTr]; simp only [dylean_trace_simps, t11_length]
theorem t13_length : t13.length = 76 := by dsimp only [t13, exposeCksTr]; simp only [dylean_trace_simps, t12_length]

theorem find_cA0 : findRecvChain stA4.recv (dhPk spkB) = some cA0 := by simp [findRecvChain, stA4, cA0]

theorem t12_runs : Runs (TripleRatchet.exposeKey "alice" 71 (.ckr (dhPk spkB))) t11 73 t12 :=
  runs_cast (Runs.exposeCkr (tr := t11) (stH := 71) (by dsimp only [t11]; dy_at [t10_length]) find_cA0)
    (by rw [t11_length]) rfl

theorem t13_runs : Runs (TripleRatchet.exposeKey "alice" 71 .cks) t12 75 t13 :=
  runs_cast (Runs.exposeCks (tr := t12) (stH := 71) (st := stA4)
    (at?_mono (by dsimp only [t12, exposeCkrTr]; dy_le) (by dsimp only [t11]; dy_at [t10_length])))
    (by rw [t12_length]) rfl

abbrev m3 : Bytes := rnd 76 32
abbrev coins3 : Bytes := rnd 77 32
@[expose] def key3 : Bytes := (Spqr.spqrSend stA4.spqr coins3).2.1
@[expose] def pqm3 : Bytes := (Spqr.spqrSend stA4.spqr coins3).2.2
@[expose] def t14 : ExecTrace := encTr t13 "alice" 71 stA4 key3
@[expose] def stA5 : TRState := encSt stA4 coins3

theorem t14_length : t14.length = 83 := by dsimp only [t14]; simp only [dylean_trace_simps, t13_length]

theorem t14_runs : Runs (TripleRatchet.messageEncrypt "alice" 71 32 78) t13 82 t14 :=
  runs_cast (Runs.messageEncrypt (tr := t13) (stH := 71) (pqH := 78) (st := stA4) (pq := key3)
    (at?_mono (by dsimp only [t13, exposeCksTr, t12, exposeCkrTr]; dy_le) (by dsimp only [t11]; dy_at [t10_length]))
    (by decide) (encTr_pq_pre t13 stA4 key3 (by rw [t13_length]; rfl) (by rw [t13_length])))
    (by rw [t13_length]) rfl

abbrev dhsB2 : Bytes := rnd 83 32
@[expose] def stB4' : TRState := (ratchetState stB3 (dhPk dhsA2) dhsB2).1
@[expose] def cB2 : RecvChain := (ratchetState stB3 (dhPk dhsA2) dhsB2).2
@[expose] def cB2' : RecvChain := { cB2 with chainKey := (kdfCk cB2.chainKey).1, index := 1 }
@[expose] def stB5 : TRState := { stB4' with recv := [cB'', cB2'], spqr := recvSt stB3.spqr pqm3 }
@[expose] def seedB3 : Bytes := (kdfCk cB2.chainKey).2

theorem recv15 : Spqr.spqrRecv stB4'.spqr pqm3 3 = some (stB5.spqr, recvKey stB3.spqr pqm3) :=
  spqrRecv_not_init _ _ _ (notInit_send _ _) (bytesToLiteral_spqrSendMsg _ _)

@[expose] def t15 : ExecTrace :=
  let tr1 := (((t14.append (RndE 32)).append (NetE (recvKey stB3.spqr pqm3))).append
    (EvT (.DHRatchet "bob" "alice" (dhPk dhsA2) (dhPk dhsB2)))).append
    (EvT (.HonestDH (stB4'.sessionInfo "bob") dhsB2 2))
  ((tr1.append (EvT (.Received "bob" "alice" (dhPk dhsA2) 0 m3))).append
    (EvT (.MessageKey (stB4'.sessionInfo "bob") .receiver seedB3 key3 0 4 63))).append (StT "bob" stB5)

theorem t15_length : t15.length = 90 := by dsimp only [t15]; simp only [dylean_trace_simps, t14_length]

theorem seedB3_eq : (kdfCk stA4.cks).2 = seedB3 := by
  show (kdfCk (createChain (createChain (createChain keys1.rk (dhPk spkB) dhsA).1
      (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).2).2 =
    (kdfCk (createChain (createChain (createChain keys1.rk (dhPk dhsA) spkB).1
      (dhPk dhsA) dhsB1).1 (dhPk dhsA2) dhsB1).2).2
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsA dhsB1, createChain_comm _ dhsA2 dhsB1]

theorem t15_runs : Runs (TripleRatchet.messageDecrypt "bob" 63 82 78 3) t14 89 t15 := by
  have h10_14 : t10 ≤ t14 := Trace.le_trans t10 t11 t14 (by dsimp only [t11]; dy_le)
    (Trace.le_trans t11 t13 t14 (by dsimp only [t13, exposeCksTr, t12, exposeCkrTr]; dy_le) (encTr_le _ _ _ _ _))
  have hne : dhPk dhsA ≠ dhPk dhsA2 := dhPk_rnd_ne (by decide)
  have hset : setRecvChain stB4'.recv cB2' = [cB'', cB2'] := by
    simp [setRecvChain, stB4', ratchetState, cB2', cB2, stB3, encSt, stB2, cB'', cB', cB, stB00, bobSt0, encSig, stA0, aliceSt, hne, maxReceiverChains]
  have hfind : findRecvChain stB3.recv (dhPk dhsA2) = none := by
    simp [findRecvChain, stB3, encSt, stB2, cB'', cB', cB, stB00, bobSt0, ratchetState, encSig, stA0, aliceSt, hne]
  exact runs_cast (Runs.messageDecrypt_ratchet (st := stB3) (st' := stB4') (c := cB2) (c' := cB2')
    (msg := encSig stA4 coins3 key3 m3) (t := encMsg stA4 coins3 key3 m3) (pq := key3) (seed := seedB3) (m := m3)
    (at?_mono h10_14 (encTr_st_at t9 "bob" 57 stB2 stB3 key2 (by rw [t9_length]; rfl) (by rw [t9_length])))
    (encTr_msg_at t13 "alice" 71 stA4 coins3 key3 m3 (by rw [t13_length]) (by rw [t13_length]) (by rw [t13_length]))
    (parse_encMsg _ _ _ _) rfl hfind
    (x25519LowOrder_dhPk dhsA2) (by rw [t14_length]; rfl) rfl recv15
    (at?_mono (by dy_le) (encTr_pq_at t13 "alice" 71 stA4 key3 key3 (by rw [t13_length]; rfl) (by rw [t13_length])))
    (mac_ok seedB3_eq rfl rfl) (dec_ok seedB3_eq) (stOut := stB5) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t14_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

/-- The 90-entry honest session trace without a one-time prekey. -/
@[expose] def wTr : ExecTrace := t15

theorem wTr_le_facts : t5 ≤ t8 ∧ t8 ≤ t11 ∧ t11 ≤ t12 ∧ t12 ≤ t13 ∧ t13 ≤ wTr ∧ t5 ≤ wTr ∧ t8 ≤ wTr ∧
    t11 ≤ wTr ∧ t12 ≤ wTr := by
  have h58 : t5 ≤ t8 := Trace.le_trans t5 t7 t8 (Trace.le_trans t5 t6 t7 (encTr_le _ _ _ _ _) (encTr_le _ _ _ _ _)) (by dsimp only [t8]; dy_le)
  have h8_11 : t8 ≤ t11 := Trace.le_trans t8 t9 t11 (by dsimp only [t9]; dy_le) (Trace.le_trans t9 t10 t11 (encTr_le _ _ _ _ _) (by dsimp only [t11]; dy_le))
  have h11_12 : t11 ≤ t12 := by dsimp only [t12, exposeCkrTr]; dy_le
  have h12_13 : t12 ≤ t13 := by dsimp only [t13, exposeCksTr]; dy_le
  have h13_w : t13 ≤ wTr := Trace.le_trans t13 t14 wTr (encTr_le _ _ _ _ _) (by dsimp only [wTr, t15]; dy_le)
  have h12_w : t12 ≤ wTr := Trace.le_trans _ _ _ h12_13 h13_w
  have h11_w : t11 ≤ wTr := Trace.le_trans _ _ _ h11_12 h12_w
  have h8_w : t8 ≤ wTr := Trace.le_trans _ _ _ h8_11 h11_w
  exact ⟨h58, h8_11, h11_12, h12_13, h13_w, Trace.le_trans _ _ _ h58 h8_w, h8_w, h11_w, h12_w⟩

/-! ### Reachability of every prefix `t1 .. t15` and `wTr` -/

theorem t1_reach : t1.Reachable reachability := registerIdentity_reachable .Base
theorem t2_reach : t2.Reachable reachability := registerIdentity_reachable t1_reach
theorem t3_reach : t3.Reachable reachability := genSignedPrekey_reachable t2_reach
theorem t4_reach : t4.Reachable reachability := genPQPrekey_reachable t3_reach
theorem t5_reach : t5.Reachable reachability := reach_of_runs t5_runs (aliceStart_reachable t4_reach)
theorem t6_reach : t6.Reachable reachability :=
  reach_of_runs t6_runs (messageEncrypt_reachable t5_reach
    (hcur := by dsimp only [t5, aliceTr, aliceTrOpt]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t4_length])))
theorem t7_reach : t7.Reachable reachability :=
  reach_of_runs t7_runs (messageEncrypt_reachable t6_reach
    (hcur := isCurrentSnapshot_encTr_self t5 "alice" 30 stA0 key0 (by rw [t5_length])))
theorem t8_reach : t8.Reachable reachability := reach_of_runs t8_runs (bobStart_reachable t7_reach)
theorem t9_reach : t9.Reachable reachability :=
  reach_of_runs t9_runs (messageDecrypt_reachable t8_reach
    (hcur := by dsimp only [t8]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t7_length])))
theorem t10_reach : t10.Reachable reachability :=
  reach_of_runs t10_runs (messageEncrypt_reachable t9_reach
    (hcur := by dsimp only [t9]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t8_length])))
theorem t11_reach : t11.Reachable reachability :=
  reach_of_runs t11_runs (messageDecrypt_reachable t10_reach (hcur := by
    have hst7 : t7.at? 43 = some (StT "alice" stA2) := encTr_st_at t6 "alice" 36 stA1 stA2 key1 (by rw [t6_length]; rfl) (by rw [t6_length])
    have hcur7 : TripleRatchet.isCurrentSnapshot t7 43 = true := isCurrentSnapshot_encTr_self t6 "alice" 36 stA1 key1 (by rw [t6_length])
    have hcur8 : TripleRatchet.isCurrentSnapshot t8 43 = true := by
      dsimp only [t8]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst7) rfl ?_; dy_cur_non_st hcur7
    have hst8 : t8.at? 43 = some (StT "alice" stA2) := at?_mono (by dsimp only [t8]; dy_le) hst7
    have hcur9 : TripleRatchet.isCurrentSnapshot t9 43 = true := by
      dsimp only [t9]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst8) rfl ?_; dy_cur_non_st hcur8
    exact isCurrentSnapshot_encTr_ne (at?_mono (by dsimp only [t9]; dy_le) hst8) rfl hcur9))
theorem t12_reach : t12.Reachable reachability := reach_of_runs t12_runs (exposeKey_reachable t11_reach)
theorem t13_reach : t13.Reachable reachability := reach_of_runs t13_runs (exposeKey_reachable t12_reach)
theorem t14_reach : t14.Reachable reachability :=
  reach_of_runs t14_runs (messageEncrypt_reachable t13_reach (hcur := by
    have hcur11 : TripleRatchet.isCurrentSnapshot t11 71 = true := by
      dsimp only [t11]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t10_length])
    dsimp only [t13, exposeCksTr, t12, exposeCkrTr]; dy_cur_non_st hcur11))
theorem t15_reach : t15.Reachable reachability :=
  reach_of_runs t15_runs (messageDecrypt_reachable t14_reach (hcur := by
    have hst10 : t10.at? 63 = some (StT "bob" stB3) := encTr_st_at t9 "bob" 57 stB2 stB3 key2 (by rw [t9_length]; rfl) (by rw [t9_length])
    have hcur10 : TripleRatchet.isCurrentSnapshot t10 63 = true := isCurrentSnapshot_encTr_self t9 "bob" 57 stB2 key2 (by rw [t9_length])
    have hcur11 : TripleRatchet.isCurrentSnapshot t11 63 = true := by
      dsimp only [t11]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst10) rfl ?_; dy_cur_non_st hcur10
    have hcur13 : TripleRatchet.isCurrentSnapshot t13 63 = true := by
      dsimp only [t13, exposeCksTr, t12, exposeCkrTr]; dy_cur_non_st hcur11
    have hst13 : t13.at? 63 = some (StT "bob" stB3) :=
      at?_mono wTr_le_facts.2.2.2.1 (at?_mono wTr_le_facts.2.2.1 (at?_mono (by dsimp only [t11]; dy_le) hst10))
    exact isCurrentSnapshot_encTr_ne hst13 rfl hcur13))
theorem wTr_reach : wTr.Reachable reachability := t15_reach
abbrev wTr_reachable := wTr_reach

/-! ### Trace facts on `wTr` and its prefixes -/

theorem t5_aliceDone_at :
    t5.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_of_at? (by dsimp only [t5, aliceTr, aliceTrOpt]; dy_at [t4_length])
theorem t8_aliceDone_at :
    t8.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono wTr_le_facts.1 t5_aliceDone_at
theorem wTr_aliceDone_at :
    wTr.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono wTr_le_facts.2.2.2.2.2.1 t5_aliceDone_at
theorem wTr_aliceDone :
    wTr.EventLogged (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) :=
  ⟨27, wTr_aliceDone_at⟩

theorem t5_handshakeSessionA_at : t5.EventLoggedAt (ComposedEvent.HandshakeSession (stA0.sessionInfo "alice") 27) 29 :=
  eventLoggedAt_of_at? (by
    dsimp only [t5, aliceTr, aliceTrOpt, stA0, dhsA]
    rw [show rnd (t4.length + 2) 32 = rnd 24 32 by rw [t4_length], show t4.length + 5 = 27 by rw [t4_length]]
    dy_at [t4_length])

theorem t5_stA0_at : t5.at? 30 = some (StT "alice" stA0) := by
  dsimp only [t5, aliceTr, aliceTrOpt, stA0, dhsA]
  rw [show rnd (t4.length + 2) 32 = rnd 24 32 by rw [t4_length]]; dy_at [t4_length]

theorem t8_bobDone_at :
    t8.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_of_at? (by dsimp only [t8]; dy_at [t7_length])
theorem wTr_bobDone_at :
    wTr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_mono wTr_le_facts.2.2.2.2.2.2.1 t8_bobDone_at
theorem wTr_bobDone :
    wTr.EventLogged (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) :=
  ⟨47, wTr_bobDone_at⟩

theorem t8_stB1_at : t8.at? 53 = some (StT "bob" stB1) := by dsimp only [t8]; dy_at [t7_length]
theorem wTr_stB1_at : wTr.at? 53 = some (StT "bob" stB1) := at?_mono wTr_le_facts.2.2.2.2.2.2.1 t8_stB1_at
theorem t11_stA4_at : t11.at? 71 = some (StT "alice" stA4) := by dsimp only [t11]; dy_at [t10_length]

theorem t12_exposedCKr_at : t12.EventLoggedAt (TREvent.ExposedCKr (stA4.sessionInfo "alice") keys1.ck 0 1) 72 :=
  eventLoggedAt_of_at? (by dsimp only [t12, exposeCkrTr, cA0]; dy_at [t11_length])

theorem t12_ck_sent_at : t12.MessageSentAt keys1.ck 73 :=
  messageSentAt_of_at? (by dsimp only [t12, exposeCkrTr, cA0]; dy_at [t11_length])
theorem wTr_ck_sent_at : wTr.MessageSentAt keys1.ck 73 := by
  have h := t12_ck_sent_at; rw [DY.Trace.MessageSentAt_eq_1] at h ⊢; exact at?_mono wTr_le_facts.2.2.2.2.2.2.2.2 h

theorem t13_cks_sent_at : t13.MessageSentAt stA4.cks 75 :=
  messageSentAt_of_at? (by dsimp only [t13, exposeCksTr]; dy_at [t12_length])
theorem wTr_cks_sent_at : wTr.MessageSentAt stA4.cks 75 := by
  have h := t13_cks_sent_at; rw [DY.Trace.MessageSentAt_eq_1] at h ⊢; exact at?_mono wTr_le_facts.2.2.2.2.1 h

/-! ### No PQXDH compromise on `wTr` and its prefixes -/

/-- The trace indices whose `PQXDHEvent` satisfies `p`. -/
@[expose] def evIdx (tr : ExecTrace) (p : PQXDHEvent → Bool) : List Nat := evIdxOf PQXDHEvent tr p

theorem mem_evIdx {tr : ExecTrace} {p : PQXDHEvent → Bool} {e : PQXDHEvent} {i : Nat}
    (h : tr.EventLoggedAt e i) (hp : p e = true) : i ∈ evIdx tr p :=
  mem_evIdxOf h hp

theorem not_logged {tr : ExecTrace} {p : PQXDHEvent → Bool} (hidx : evIdx tr p = [])
    {e : PQXDHEvent} (hp : p e = true) : ¬ tr.EventLogged e :=
  not_logged_of_evIdxOf hidx hp

/-- Compromise and break events. -/
@[expose] def isCompromise : PQXDHEvent → Bool
  | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedPQSPK .. | .CompromisedOPK ..
  | .BrokenDH | .BrokenKEM => true
  | _ => false

theorem noCompromise_of_evIdx {tr : ExecTrace} (hidx : evIdx tr isCompromise = []) : NoCompromise tr :=
  ⟨fun _ _ => not_logged hidx rfl, fun _ _ => not_logged hidx rfl, fun _ _ => not_logged hidx rfl,
   fun _ _ => not_logged hidx rfl, not_logged hidx rfl, not_logged hidx rfl⟩

theorem evIdx_t4_false (p : PQXDHEvent → Bool)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) : evIdx t4 p = [] := by
  change evIdxOf PQXDHEvent t4 p = []
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h3 _ _)]; dy_ev_peel
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h2 _ _)]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h1 _ _ _ _)]; dy_ev_peel
  rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h1 _ _ _ _)]; dy_ev_peel
  exact evIdxOf_nil PQXDHEvent p

theorem noCompromise_idx : evIdx wTr isCompromise = [] := by
  change evIdxOf PQXDHEvent wTr isCompromise = []
  dsimp only [wTr, t15]; dy_ev_peel
  dsimp only [t14]; rw [evIdxOf_encTr_pq]
  dsimp only [t13, exposeCksTr, t12, exposeCkrTr, t11]; dy_ev_peel
  dsimp only [t10]; rw [evIdxOf_encTr_pq]
  dsimp only [t9, t8]; dy_ev_peel
  dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false (p := isCompromise)]
  exact evIdx_t4_false isCompromise

theorem wTr_noCompromise : NoCompromise wTr := noCompromise_of_evIdx noCompromise_idx
theorem t8_noCompromise : NoCompromise t8 :=
  noCompromise_of_evIdx (evIdxOf_eq_nil_of_le wTr_le_facts.2.2.2.2.2.2.1 noCompromise_idx)
theorem t11_noCompromise : NoCompromise t11 :=
  noCompromise_of_evIdx (evIdxOf_eq_nil_of_le wTr_le_facts.2.2.2.2.2.2.2.1 noCompromise_idx)

theorem wTr_honestRun : HonestRun false wTr :=
  ⟨"alice", "bob", dhPk ikA, dhPk ikB, dhPk spkB, kemPk pqskB, none, o1.ek, o1.ct, keys1,
    by decide, rfl, wTr_aliceDone, wTr_bobDone⟩

/-! ## Honest Session Trace `wTrOpk` (with OPK) -/

abbrev opkB : Bytes := rnd 22 32
@[expose] def t4Opk : ExecTrace := genOneTimePrekeyTr t4 "bob"
theorem t4Opk_length : t4Opk.length = 26 := by dsimp only [t4Opk, genOneTimePrekeyTr]; simp only [dylean_trace_simps, t4_length]
theorem t4Opk_runs : Runs (PQXDH.genOneTimePrekey "bob") t4 24 t4Opk := runs_cast (Runs.genOneTimePrekey t4 "bob") (by rw [t4_length]) rfl

@[expose] def bhOpk : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := some 25 }
@[expose] def t5Opk : ExecTrace := aliceTrOpk t4Opk "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB)
theorem t5Opk_length : t5Opk.length = 35 := by dsimp only [t5Opk, aliceTrOpk]; simp only [dylean_trace_simps, t4Opk_length]

theorem t5Opk_runs : Runs (Composed.aliceStart "alice" "bob" 4 6 bhOpk) t4Opk 34 t5Opk := by
  obtain ⟨_, ha4, hb6, _, _, hs14, hs15, _, hp20, hp21⟩ := t4_facts
  have h4o : t4 ≤ t4Opk := by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le
  exact runs_cast (Runs.aliceStartOpk (h := bhOpk) (at?_mono h4o ha4) (at?_mono h4o hb6)
    (at?_mono h4o hs14) (at?_mono h4o hs15) (at?_mono h4o hp20) (at?_mono h4o hp21)
    (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl
    (by dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length])
    (x25519LowOrder_dhPk spkB) (by simp [x25519LowOrder_dhPk])) (by rw [t4Opk_length]) rfl

abbrev oOpk : AliceHandshakeOut := aliceOutOpk t4Opk ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB)
abbrev keysOpk : HandshakeKeys := oOpk.keys
abbrev dhsAOpk : Bytes := rnd 28 32
@[expose] def stA0Opk : TRState := aliceSt "bob" oOpk dhsAOpk

abbrev m0Opk : Bytes := rnd 35 32
abbrev coins0Opk : Bytes := rnd 36 32
@[expose] def key0Opk : Bytes := (Spqr.spqrSend stA0Opk.spqr coins0Opk).2.1
@[expose] def pqm0Opk : Bytes := (Spqr.spqrSend stA0Opk.spqr coins0Opk).2.2
@[expose] def t6Opk : ExecTrace := encTr t5Opk "alice" 34 stA0Opk key0Opk
@[expose] def stA1Opk : TRState := encSt stA0Opk coins0Opk

theorem t6Opk_length : t6Opk.length = 42 := by dsimp only [t6Opk]; simp only [dylean_trace_simps, t5Opk_length]

theorem t6Opk_runs : Runs (TripleRatchet.messageEncrypt "alice" 34 32 37) t5Opk 41 t6Opk :=
  runs_cast (Runs.messageEncrypt (tr := t5Opk) (stH := 34) (pqH := 37) (st := stA0Opk) (pq := key0Opk)
    (by dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, stA0Opk, dhsAOpk]; rw [show rnd (t4Opk.length + 2) 32 = rnd 28 32 by rw [t4Opk_length]]; dy_at [t4Opk_length])
    (by decide) (encTr_pq_pre t5Opk stA0Opk key0Opk (by rw [t5Opk_length]; rfl) (by rw [t5Opk_length])))
    (by rw [t5Opk_length]) rfl

@[expose] def khOpk : BobKeyHandles := { ik := 9, spk := 13, pqspk := 19, opk := some 24 }
@[expose] def mhOpk : PreKeyMsgHandles := { ek := 29, ct := 30, msg := 41 }
abbrev dhsB1Opk : Bytes := rnd 42 32
@[expose] def stB00Opk : TRState := bobSt0 "alice" ikB spkB (dhPk ikA) keysOpk (encSig stA0Opk coins0Opk key0Opk m0Opk)
@[expose] def stB0'Opk : TRState := (ratchetState stB00Opk (dhPk dhsAOpk) dhsB1Opk).1
@[expose] def cBOpk : RecvChain := (ratchetState stB00Opk (dhPk dhsAOpk) dhsB1Opk).2
@[expose] def cB'Opk : RecvChain := { cBOpk with chainKey := (kdfCk cBOpk.chainKey).1, index := 1 }
@[expose] def seedB0Opk : Bytes := (kdfCk cBOpk.chainKey).2
@[expose] def stB1Opk : TRState := { stB0'Opk with recv := [cB'Opk], spqr := recvSt (Spqr.spqrInit keysOpk.pqr spqrB2A) pqm0Opk }

theorem recv7Opk : Spqr.spqrRecv stB0'Opk.spqr pqm0Opk 1 = some (recvSt (Spqr.spqrInit keysOpk.pqr spqrB2A) pqm0Opk, key0Opk) :=
  spqrRecv_init_agree keysOpk.pqr coins0Opk pqm0Opk .b2a (bytesToLiteral_spqrSendMsg _ _)

@[expose] def t7Opk : ExecTrace :=
  let tr1 := ((t6Opk.append (RndE 32)).append (NetE key0Opk)).append (EvP (.OPKUsed "bob" (dhPk opkB)))
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsAOpk) (dhPk dhsB1Opk)))).append
      (EvT (.HonestDH (stB0'Opk.sessionInfo "bob") dhsB1Opk 0))).append
      (EvC (.HandshakeSession (stB0'Opk.sessionInfo "bob") 45))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsAOpk) 0 m0Opk))).append
    (EvT (.MessageKey (stB0'Opk.sessionInfo "bob") .receiver seedB0Opk key0Opk 0 2 51))).append (StT "bob" stB1Opk)

/-- The 52-entry honest session trace with a one-time prekey. -/
abbrev wTrOpk : ExecTrace := t7Opk
theorem t7Opk_length : t7Opk.length = 52 := by dsimp only [t7Opk]; simp only [dylean_trace_simps, t6Opk_length]

theorem seedB0Opk_eq : (kdfCk stA0Opk.cks).2 = seedB0Opk := by
  show (kdfCk (createChain keysOpk.rk (dhPk spkB) dhsAOpk).2).2 = (kdfCk (createChain keysOpk.rk (dhPk dhsAOpk) spkB).2).2
  rw [createChain_comm keysOpk.rk dhsAOpk spkB]

theorem t7Opk_runs : Runs (Composed.bobStart "bob" "alice" khOpk 1 mhOpk 37 1) t6Opk 51 t7Opk := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have h56o : t5Opk ≤ t6Opk := encTr_le _ _ _ _ _
  have h4o_6o : t4Opk ≤ t6Opk := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h56o
  have h4_6o : t4 ≤ t6Opk := Trace.le_trans _ _ _ (by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le) h4o_6o
  have hopkUnused : (!PQXDH.opkUsedB ((t6Opk.append (RndE 32)).append (NetE key0Opk)) "bob" (dhPk opkB)) = true := by
    unfold PQXDH.opkUsedB; rw [someEventB_of_evIdxOf_nil]; rfl
    dy_ev_peel; dsimp only [t6Opk]; rw [evIdxOf_encTr_pq]
    dsimp only [t5Opk, aliceTrOpk]
    rw [evIdxOf_aliceTrOpt_false (hp := fun _ _ _ _ _ _ _ _ => rfl)]
    dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel
    exact evIdx_t4_false _
  have hset : setRecvChain stB0'Opk.recv cB'Opk = [cB'Opk] := by simp [setRecvChain, stB0'Opk, ratchetState, cB'Opk, cBOpk, stB00Opk, bobSt0, maxReceiverChains]
  exact runs_cast (Runs.bobStartOpk (kh := khOpk) (mh := mhOpk) (keys := keysOpk)
    (msg := encSig stA0Opk coins0Opk key0Opk m0Opk) (t := encMsg stA0Opk coins0Opk key0Opk m0Opk)
    (st' := stB0'Opk) (c := cBOpk) (c' := cB'Opk) (seed := seedB0Opk) (pq := key0Opk) (m := m0Opk)
    (at?_mono h4_6o hb9) (at?_mono h4_6o hs13) (at?_mono h4_6o hp19) rfl
    (at?_mono h4o_6o (by dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length]))
    (at?_mono h4_6o ha1) (at?_mono h56o (by dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; dy_at [t4Opk_length, mhOpk]))
    (at?_mono h56o (by dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; dy_at [t4Opk_length, mhOpk]))
    (isCanonicalKey_dhPk _)
    (bobAgreement_honest_opk ikA (rnd t4Opk.length 32) ikB spkB pqskB opkB (rnd (t4Opk.length + 1) 32))
    (encTr_msg_at t5Opk "alice" 34 stA0Opk coins0Opk key0Opk m0Opk (by rw [t5Opk_length]) (by rw [t5Opk_length]) (by rw [t5Opk_length]; rfl))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsAOpk) (by rw [t6Opk_length]; rfl) rfl recv7Opk
    (at?_mono (by dy_le) (encTr_pq_at t5Opk "alice" 34 stA0Opk key0Opk key0Opk (by rw [t5Opk_length]; rfl) (by rw [t5Opk_length])))
    (mac_ok seedB0Opk_eq rfl rfl) (dec_ok seedB0Opk_eq) hopkUnused (stOut := stB1Opk) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t6Opk_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [t7Opk]; simp only [dylean_trace_simps, t6Opk_length]; rfl)

theorem t5Opk_le_wTrOpk : t5Opk ≤ wTrOpk := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (by dsimp only [wTrOpk, t7Opk]; dy_le)

/-! ### Reachability and trace facts for `t4Opk .. t7Opk` (`wTrOpk`) -/

theorem t4Opk_reach : t4Opk.Reachable reachability := reach_of_runs t4Opk_runs (genOneTimePrekey_reachable t4_reach)
theorem t5Opk_reach : t5Opk.Reachable reachability := reach_of_runs t5Opk_runs (aliceStart_reachable t4Opk_reach)
theorem t6Opk_reach : t6Opk.Reachable reachability :=
  reach_of_runs t6Opk_runs (messageEncrypt_reachable t5Opk_reach
    (hcur := by dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t4Opk_length])))
theorem t7Opk_reach : t7Opk.Reachable reachability := reach_of_runs t7Opk_runs (bobStart_reachable t6Opk_reach)
theorem wTrOpk_reach : wTrOpk.Reachable reachability := t7Opk_reach
abbrev wTrOpk_reachable := wTrOpk_reach

theorem t5Opk_aliceDone_at :
    t5Opk.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 31 :=
  eventLoggedAt_of_at? (by dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; dy_at [t4Opk_length])
theorem wTrOpk_aliceDone_at :
    wTrOpk.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 31 :=
  eventLoggedAt_mono t5Opk_le_wTrOpk t5Opk_aliceDone_at
theorem wTrOpk_aliceDone :
    wTrOpk.EventLogged (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) :=
  ⟨31, wTrOpk_aliceDone_at⟩

theorem t5Opk_handshakeSessionA_at :
    t5Opk.EventLoggedAt (ComposedEvent.HandshakeSession (stA0Opk.sessionInfo "alice") 31) 33 :=
  eventLoggedAt_of_at? (by
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, stA0Opk, dhsAOpk]
    rw [show rnd (t4Opk.length + 2) 32 = rnd 28 32 by rw [t4Opk_length],
      show t4Opk.length + 5 = 31 by rw [t4Opk_length]]
    dy_at [t4Opk_length])

theorem t5Opk_stA0Opk_at : t5Opk.at? 34 = some (StT "alice" stA0Opk) := by
  dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, stA0Opk, dhsAOpk]
  rw [show rnd (t4Opk.length + 2) 32 = rnd 28 32 by rw [t4Opk_length]]; dy_at [t4Opk_length]

theorem wTrOpk_bobDone_at :
    wTrOpk.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 45 :=
  eventLoggedAt_of_at? (by dsimp only [wTrOpk, t7Opk]; dy_at [t6Opk_length])
theorem wTrOpk_bobDone :
    wTrOpk.EventLogged (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) :=
  ⟨45, wTrOpk_bobDone_at⟩

theorem noCompromise_opk_idx : evIdx wTrOpk isCompromise = [] := by
  change evIdxOf PQXDHEvent wTrOpk isCompromise = []
  dsimp only [wTrOpk, t7Opk]; dy_ev_peel
  dsimp only [t6Opk]; rw [evIdxOf_encTr_pq]
  dsimp only [t5Opk, aliceTrOpk]; rw [evIdxOf_aliceTrOpt_false (p := isCompromise)]
  dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel
  exact evIdx_t4_false isCompromise

theorem wTrOpk_noCompromise : NoCompromise wTrOpk := noCompromise_of_evIdx noCompromise_opk_idx
theorem wTrOpk_honestRun : HonestRun true wTrOpk :=
  ⟨"alice", "bob", dhPk ikA, dhPk ikB, dhPk spkB, kemPk pqskB, some (dhPk opkB), oOpk.ek, oOpk.ct,
    keysOpk, by decide, rfl, wTrOpk_aliceDone, wTrOpk_bobDone⟩

end Symbolic.Proofs.Tests.Shared.Composed.HonestSession
