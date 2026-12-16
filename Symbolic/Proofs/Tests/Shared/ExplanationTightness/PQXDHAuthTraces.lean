/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.Adversary -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# PQXDH Authentication Tightness Witness Traces

Constructs X25519 torsion re-encoding witness traces `r3aTrace` (signed prekey) and `r3bTrace`
(one-time prekey) via `Adversary.bobFinishTr`, together with shared `Thm8Case` and event-absence
helpers for `PQXDHAuth` and `PQXDHBounds`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHAuthTraces

open Symbolic.Proofs.DyWP.ComposedWP
  (append2_snd_at at?_append_at at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev_false
   eventLoggedAt_mono isCanonicalKey_dhPk isCurrentSnapshot_append_self someEventB_of_evIdxOf_nil
   x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary
  (advIkA advSpkB advSpkNonce ak_concat ak_lit ak_net ak_sign aliceTrOpt_facts bobFinishTr
   bobFinish_bobDone bobFinish_reach compIkTr compIkTr_reach evIdx_aliceTrOpt_true evIdx_bobFinishTr
   evIdx_t8_comp isAliceDoneAny isBrokenDH isBrokenDH_imp isCompIK_imp isCompIkOf isCompIkOf_imp
   isCompSPK isCompSPK_imp not_loggedBefore_of_none sendAttacker_reach trAlias trBrokenDHB trIKA trSPKB
   witAlias_bundle witBrokenDHB_bundle witIKA_bundle witSPKB_bundle)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (evIdx evIdx_t4_false ikA ikB isCompromise
  kh1 khOpk mem_evIdx not_logged opkB pqskB spkB t4 t4Opk t4Opk_length t4Opk_reach t4_facts
  t4_length t4_reach t5 t6 t7 t8)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_agree)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvP NetE RndE Runs Runs.aliceStart
  Runs.aliceStartOpk Runs.messageEncrypt StP StT aliceOut aliceOutOpk aliceSt aliceStart_reachable
  aliceTr aliceTrOpk aliceTrOpt aliceTrOpt_le bobAgreement_honest bobAgreement_honest_opk
  createChain_comm encTr encTr_le encTr_msg_at encTr_pq_at encTr_pq_pre evIdxOf_aliceTrOpt_false
  evIdxOf_encTr_pq genOneTimePrekeyTr messageEncrypt_reachable reach_of_runs rnd)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Literal DY.Concat DY.Libsignal DY.Libsignal.Composed
open TripleRatchet (createChain kdfCk x25519LowOrder u32Max TRState)
open PQXDH
  (PQXDHEvent HandshakeKeys AliceHandshakeOut aliceAgreement bobAgreement agree encodeEC LoggedBefore)

/-! ## X25519 Public-Key Re-encoding Helpers -/

theorem ak_x25519Variant1 {tr : ExecTrace} {k : Bytes} (hk : k.AttackerKnows tr) :
    (X25519.x25519TorsionVariant k 1 0).AttackerKnows tr :=
  Bytes.AttackerKnows.prove X25519.x25519Variant.attackerKnowledge _ tr ⟨k, 1, 0, rfl, hk⟩

private theorem dhPk_view_variant_none (sk : Bytes) : (dhPk sk).view? X25519.Variant.SubF = none :=
  DY.BytesView.view?_pack_eq_none _ _

private theorem x25519Key_dhPk (sk : Bytes) : X25519.normalizeX25519Key (dhPk sk) = dhPk sk := by
  simp [X25519.normalizeX25519Key, dhPk_view_variant_none]

private theorem x25519Key_variant1_dhPk (sk : Bytes) :
    X25519.normalizeX25519Key (X25519.x25519TorsionVariant (dhPk sk) 1 0) = dhPk sk := by
  simp [X25519.x25519TorsionVariant, X25519.normalizeX25519Key, BytesView.view_pack,
    dhPk_view_variant_none]

theorem x25519Variant1_ne_dhPk (sk : Bytes) : X25519.x25519TorsionVariant (dhPk sk) 1 0 ≠ dhPk sk := by
  intro h
  have h1 : (X25519.x25519TorsionVariant (dhPk sk) 1 0).view? X25519.Variant.SubF =
      some { key := dhPk sk, variation := 1, torsion := 0 } := by
    simp [X25519.x25519TorsionVariant, BytesView.view_pack, x25519Key_dhPk]
  rw [h, dhPk_view_variant_none] at h1; cases h1

private theorem agree_variant1_dhPk (sk other : Bytes) :
    agree (X25519.x25519TorsionVariant (dhPk sk) 1 0) other = agree (dhPk sk) other := by
  simp only [agree, x25519Key_variant1_dhPk, x25519Key_dhPk]

private theorem createChain_variant1_dhPk (rk sk other : Bytes) :
    createChain rk (X25519.x25519TorsionVariant (dhPk sk) 1 0) other =
      createChain rk (dhPk sk) other := by
  simp only [createChain, DY.X25519.agree, x25519Key_variant1_dhPk, x25519Key_dhPk]

private theorem x25519LowOrder_variant1_dhPk (sk : Bytes) :
    x25519LowOrder (X25519.x25519TorsionVariant (dhPk sk) 1 0) = false := by
  have h := x25519LowOrder_dhPk sk
  simp only [x25519LowOrder, x25519Key_variant1_dhPk, x25519Key_dhPk] at h ⊢; exact h

private theorem ev_unique {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e₁ e₂ : Ev} {i : Nat}
    (h₁ : tr.EventLoggedAt e₁ i) (h₂ : tr.EventLoggedAt e₂ i) : e₁ = e₂ := by
  rw [Trace.EventLoggedAt_eq_getEventAt] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-! ## Signed-Prekey Re-encoding Trace `r3aTrace` -/

abbrev spkVar : Bytes := X25519.x25519TorsionVariant (dhPk spkB) 1 0
abbrev spkVarSig : Bytes := Signature.sign ikB advSpkNonce (encodeEC spkVar)
@[expose] def r3aTr1 : ExecTrace := compIkTr t4 "bob" ikB
@[expose] def r3aTr2 : ExecTrace := (r3aTr1.append (NetE spkVar)).append (NetE spkVarSig)
@[expose] def r3aTr3 : ExecTrace := aliceTr r3aTr2 "alice" "bob" ikA (dhPk ikB) spkVar (kemPk pqskB)
abbrev r3a_out : AliceHandshakeOut := aliceOut r3aTr2 ikA (dhPk ikB) spkVar (kemPk pqskB)
abbrev r3a_keys : HandshakeKeys := r3a_out.keys
abbrev r3a_dhsA : Bytes := rnd (r3aTr2.length + 2) 32
abbrev r3a_stA0 : TRState := aliceSt "bob" r3a_out r3a_dhsA
abbrev r3a_m0 : Bytes := rnd r3aTr3.length 32
abbrev r3a_coins0 : Bytes := rnd (r3aTr3.length + 1) 32
abbrev r3a_key0 : Bytes := (Spqr.spqrSend r3a_stA0.spqr r3a_coins0).2.1
abbrev r3a_pqm0 : Bytes := (Spqr.spqrSend r3a_stA0.spqr r3a_coins0).2.2
@[expose] def r3aTr4 : ExecTrace := encTr r3aTr3 "alice" (r3aTr2.length + 8) r3a_stA0 r3a_key0
@[expose] def r3aTrace : ExecTrace :=
  bobFinishTr r3aTr4 "bob" "alice" ikB spkB pqskB none (dhPk ikA) r3a_out.ek r3a_out.ct r3a_keys
    r3a_stA0 r3a_dhsA r3a_m0 r3a_coins0 r3a_key0 r3a_pqm0

private theorem r3aTr1_len : r3aTr1.length = 24 := by
  simp only [r3aTr1, compIkTr, dylean_trace_simps, t4_length]
private theorem r3aTr2_len : r3aTr2.length = 26 := by
  simp only [r3aTr2, dylean_trace_simps, r3aTr1_len]
private theorem r3aTr3_len : r3aTr3.length = 35 := by
  simp only [r3aTr3, aliceTr, aliceTrOpt, dylean_trace_simps, r3aTr2_len]
private theorem r3aTr4_len : r3aTr4.length = 42 := by
  simp only [r3aTr4, encTr, dylean_trace_simps, r3aTr3_len]

theorem r3aTrace_reach : r3aTrace.Reachable reachability := by
  obtain ⟨ha1, ha4, hb6, hb9, hs13, hs14, _, hp19, hp20, hp21⟩ := t4_facts
  have h4_1 : t4 ≤ r3aTr1 := by dsimp only [r3aTr1, compIkTr]; dy_le
  have h4_2 : t4 ≤ r3aTr2 := Trace.le_trans _ _ _ h4_1 (by dsimp only [r3aTr2]; dy_le)
  have h3_4 : r3aTr3 ≤ r3aTr4 := encTr_le _ _ _ _ _
  have h4_4 : t4 ≤ r3aTr4 := Trace.le_trans _ _ _ h4_2 (Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h3_4)
  have r1 := compIkTr_reach (idx := 9) t4_reach hb9
  have r2 : r3aTr2.Reachable reachability :=
    sendAttacker_reach (sendAttacker_reach r1 (ak_x25519Variant1 (ak_net (at?_mono h4_1 hs14))))
      (ak_sign (ak_net (at?_mono (Trace.append_le _ _) (append2_snd_at _ _ _ rfl)))
        (ak_lit _) (ak_concat (ak_lit _) (ak_net (at?_append_at r3aTr1 _ rfl))))
  have r3 : r3aTr3.Reachable reachability := reach_of_runs
    (Runs.aliceStart (idH := 4) (regB := 6)
      (h := { spk := 24, spkSig := 25, pqpk := 20, pqpkSig := 21, opk := none }) (honest := true)
      (at?_mono h4_2 ha4) (at?_mono h4_2 hb6)
      (by dsimp only [r3aTr2]; dy_at [r3aTr1_len]) (by dsimp only [r3aTr2]; dy_at [r3aTr1_len])
      (at?_mono h4_2 hp20) (at?_mono h4_2 hp21)
      (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl (x25519LowOrder_variant1_dhPk spkB))
    (aliceStart_reachable r2)
  have af := aliceTrOpt_facts r3aTr2 "alice" "bob" ikA (dhPk ikB) spkVar (kemPk pqskB) none
  have r4 : r3aTr4.Reachable reachability := reach_of_runs
    (Runs.messageEncrypt (tr := r3aTr3) (stH := r3aTr2.length + 8) (pqH := r3aTr3.length + 2)
      (st := r3a_stA0) (pq := r3a_key0) af.2.2.2 (show (0 : UInt32) ≠ u32Max by decide)
      (encTr_pq_pre r3aTr3 r3a_stA0 r3a_key0 rfl rfl))
    (messageEncrypt_reachable r3 (by
      dsimp only [r3aTr3, aliceTr, aliceTrOpt]
      exact isCurrentSnapshot_append_self _ _ _ (by dy_trace_simp)))
  have hagree : bobAgreement ikB spkB pqskB none (dhPk ikA) r3a_out.ek r3a_out.ct = some r3a_keys := by
    have heq : aliceAgreement ikA (rnd r3aTr2.length 32) (dhPk ikB) spkVar (kemPk pqskB) none
        (rnd (r3aTr2.length + 1) 32) =
      aliceAgreement ikA (rnd r3aTr2.length 32) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none
        (rnd (r3aTr2.length + 1) 32) := by simp only [aliceAgreement, spkVar, agree_variant1_dhPk]
    dsimp only [r3a_keys, r3a_out, aliceOut, _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    erw [heq]; exact bobAgreement_honest ikA (rnd r3aTr2.length 32) ikB spkB pqskB (rnd (r3aTr2.length + 1) 32)
  exact bobFinish_reach (opkSk := none) (kh := kh1) (regA := 1) (honest := true)
    (mh := { ek := r3aTr2.length + 3, ct := r3aTr2.length + 4, msg := r3aTr3.length + 6 })
    (pqIdx := r3aTr3.length + 2) r4 (at?_mono h4_4 hb9) (at?_mono h4_4 hs13) (at?_mono h4_4 hp19)
    trivial ⟨_, at?_mono h4_4 ha1⟩ (at?_mono h3_4 af.1) (at?_mono h3_4 af.2.1)
    (isCanonicalKey_dhPk _) hagree
    (encTr_msg_at r3aTr3 "alice" (r3aTr2.length + 8) r3a_stA0 r3a_coins0 r3a_key0 r3a_m0 rfl rfl rfl)
    rfl rfl rfl rfl rfl
    (spqrRecv_init_agree r3a_keys.pqr r3a_coins0 r3a_pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _))
    (at?_mono (by dy_le) (encTr_pq_at r3aTr3 "alice" (r3aTr2.length + 8) r3a_stA0 r3a_key0 r3a_key0 rfl rfl))
    (by
      show (kdfCk (createChain r3a_keys.rk spkVar r3a_dhsA).2).2 =
        (kdfCk (createChain r3a_keys.rk (dhPk r3a_dhsA) spkB).2).2
      rw [createChain_variant1_dhPk, createChain_comm r3a_keys.rk r3a_dhsA spkB])

theorem r3aTrace_bobDone : r3aTrace.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB)
    (dhPk ikA) (dhPk spkB) (kemPk pqskB) none r3a_out.ek r3a_out.ct r3a_keys) 44 :=
  bobFinish_bobDone (by show r3aTr4.length + 2 = 44; rw [r3aTr4_len])

private theorem evIdx_r3aTrace {p : PQXDHEvent → Bool}
    (hb : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.BobDone "bob" "alice" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl) :
    evIdx r3aTrace p = evIdx r3aTr3 p := by
  dsimp only [r3aTrace]; rw [evIdx_bobFinishTr (opkPk := none) hb (fun _ h => nomatch h)]
  change evIdxOf PQXDHEvent _ _ = _; exact evIdxOf_encTr_pq _ _ _ _ _ _

theorem r3aTrace_aliceDone_spk_eq {a b' : Participant} {ikA' ikB' spk' pqpk' : Bytes}
    {opk' : Option Bytes} {ek' ct' : Bytes} {keys' : HandshakeKeys} {j : Nat}
    (h : r3aTrace.EventLoggedAt (PQXDHEvent.AliceDone a b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') j) :
    spk' = spkVar := by
  have hidx : evIdx r3aTrace isAliceDoneAny = [31] := by
    rw [evIdx_r3aTrace (p := isAliceDoneAny)]; dsimp only [r3aTr3, aliceTr]
    rw [evIdx_aliceTrOpt_true (p := isAliceDoneAny), r3aTr2_len]
    change evIdxOf PQXDHEvent _ _ ++ _ = _; dsimp only [r3aTr2, r3aTr1, compIkTr]; dy_ev_peel
    rw [show evIdxOf PQXDHEvent t4 isAliceDoneAny = [] from evIdx_t4_false _]; rfl
  have hm := mem_evIdx h (p := isAliceDoneAny) rfl
  rw [hidx, List.mem_singleton] at hm; subst hm
  have h31 : r3aTrace.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB)
      spkVar (kemPk pqskB) none r3a_out.ek r3a_out.ct r3a_keys) 31 :=
    eventLoggedAt_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _)
      (by dsimp only [r3aTrace, bobFinishTr]; dy_le))
      (by have af := (aliceTrOpt_facts r3aTr2 "alice" "bob" ikA (dhPk ikB) spkVar (kemPk pqskB) none).2.2.1
          rwa [r3aTr2_len] at af)
  cases ev_unique h31 h; rfl

private theorem evIdx_r3aTrace_nil (p : PQXDHEvent → Bool)
    (hc : p (.CompromisedIK "bob" (dhPk ikB)) = false := by rfl)
    (ha : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.AliceDone "alice" "bob" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (hb : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.BobDone "bob" "alice" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx r3aTrace p = [] := by
  rw [evIdx_r3aTrace hb]; change evIdxOf PQXDHEvent _ _ = _; dsimp only [r3aTr3, aliceTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ ha]
  dsimp only [r3aTr2, r3aTr1, compIkTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ hc]; exact evIdx_t4_false p h1 h2 h3

theorem r3aTrace_no_thm8Excuse :
    ¬ PQXDH.HandshakeAuthWasCompromised "bob" "alice" (dhPk ikA) (dhPk spkB) 44 r3aTrace := by
  rintro (hk | hk | hk)
  · exact not_loggedBefore_of_none (evIdx_r3aTrace_nil (isCompIkOf "alice") (by decide)) (by simp [isCompIkOf]) hk
  · exact not_loggedBefore_of_none (evIdx_r3aTrace_nil isCompSPK) rfl hk
  · exact not_loggedBefore_of_none (evIdx_r3aTrace_nil isBrokenDH) rfl hk

/-! ## One-Time-Prekey Re-encoding Trace `r3bTrace` -/

abbrev opkVar : Bytes := X25519.x25519TorsionVariant (dhPk opkB) 1 0
@[expose] def r3bTr1 : ExecTrace := t4Opk.append (NetE opkVar)
@[expose] def r3bTr2 : ExecTrace :=
  aliceTrOpk r3bTr1 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkVar
abbrev r3b_out : AliceHandshakeOut := aliceOutOpk r3bTr1 ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkVar
abbrev r3b_keys : HandshakeKeys := r3b_out.keys
abbrev r3b_dhsA : Bytes := rnd (r3bTr1.length + 2) 32
abbrev r3b_stA0 : TRState := aliceSt "bob" r3b_out r3b_dhsA
abbrev r3b_m0 : Bytes := rnd r3bTr2.length 32
abbrev r3b_coins0 : Bytes := rnd (r3bTr2.length + 1) 32
abbrev r3b_key0 : Bytes := (Spqr.spqrSend r3b_stA0.spqr r3b_coins0).2.1
abbrev r3b_pqm0 : Bytes := (Spqr.spqrSend r3b_stA0.spqr r3b_coins0).2.2
@[expose] def r3bTr3 : ExecTrace := encTr r3bTr2 "alice" (r3bTr1.length + 8) r3b_stA0 r3b_key0
@[expose] def r3bTrace : ExecTrace :=
  bobFinishTr r3bTr3 "bob" "alice" ikB spkB pqskB (some (dhPk opkB)) (dhPk ikA) r3b_out.ek r3b_out.ct
    r3b_keys r3b_stA0 r3b_dhsA r3b_m0 r3b_coins0 r3b_key0 r3b_pqm0

private theorem r3bTr1_len : r3bTr1.length = 27 := by
  simp only [r3bTr1, dylean_trace_simps, t4Opk_length]
private theorem r3bTr2_len : r3bTr2.length = 36 := by
  simp only [r3bTr2, aliceTrOpk, aliceTrOpt, dylean_trace_simps, r3bTr1_len]
private theorem r3bTr3_len : r3bTr3.length = 43 := by
  simp only [r3bTr3, encTr, dylean_trace_simps, r3bTr2_len]

theorem r3bTrace_reach : r3bTrace.Reachable reachability := by
  obtain ⟨ha1, ha4, hb6, hb9, hs13, hs14, hs15, hp19, hp20, hp21⟩ := t4_facts
  have h4_opk : t4 ≤ t4Opk := by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le
  have hopk_1 : t4Opk ≤ r3bTr1 := Trace.append_le _ _
  have h4_1 : t4 ≤ r3bTr1 := Trace.le_trans _ _ _ h4_opk hopk_1
  have h2_3 : r3bTr2 ≤ r3bTr3 := encTr_le _ _ _ _ _
  have hopk_3 : t4Opk ≤ r3bTr3 := Trace.le_trans _ _ _ hopk_1 (Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h2_3)
  have h4_3 : t4 ≤ r3bTr3 := Trace.le_trans _ _ _ h4_opk hopk_3
  have hopk24 : t4Opk.at? 24 = some (StP "bob" { kind := .oneTimePrekey, sk := opkB }) := by
    dsimp only [t4Opk, genOneTimePrekeyTr]; rw [show rnd t4.length 32 = opkB by rw [t4_length]]; dy_at [t4_length]
  have hopk25 : t4Opk.at? 25 = some (NetE (dhPk opkB)) := by
    dsimp only [t4Opk, genOneTimePrekeyTr]; rw [show rnd t4.length 32 = opkB by rw [t4_length]]; dy_at [t4_length]
  have r1 : r3bTr1.Reachable reachability := sendAttacker_reach t4Opk_reach (ak_x25519Variant1 (ak_net hopk25))
  have r2 : r3bTr2.Reachable reachability := reach_of_runs
    (Runs.aliceStartOpk (idH := 4) (regB := 6) (oi := 26)
      (h := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := some 26 }) (honest := true)
      (at?_mono h4_1 ha4) (at?_mono h4_1 hb6) (at?_mono h4_1 hs14) (at?_mono h4_1 hs15)
      (at?_mono h4_1 hp20) (at?_mono h4_1 hp21) (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _)
      rfl (at?_append_at t4Opk _ t4Opk_length) (x25519LowOrder_dhPk spkB)
      (by simp only [Option.all, x25519LowOrder_variant1_dhPk]; rfl))
    (aliceStart_reachable r1)
  have af := aliceTrOpt_facts r3bTr1 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some opkVar)
  have r3 : r3bTr3.Reachable reachability := reach_of_runs
    (Runs.messageEncrypt (tr := r3bTr2) (stH := r3bTr1.length + 8) (pqH := r3bTr2.length + 2)
      (st := r3b_stA0) (pq := r3b_key0) af.2.2.2 (show (0 : UInt32) ≠ u32Max by decide)
      (encTr_pq_pre r3bTr2 r3b_stA0 r3b_key0 rfl rfl))
    (messageEncrypt_reachable r2 (by
      dsimp only [r3bTr2, aliceTrOpk, aliceTrOpt]
      exact isCurrentSnapshot_append_self _ _ _ (by dy_trace_simp)))
  have hagree : bobAgreement ikB spkB pqskB (some opkB) (dhPk ikA) r3b_out.ek r3b_out.ct = some r3b_keys := by
    have heq : aliceAgreement ikA (rnd r3bTr1.length 32) (dhPk ikB) (dhPk spkB) (kemPk pqskB)
        (some opkVar) (rnd (r3bTr1.length + 1) 32) =
      aliceAgreement ikA (rnd r3bTr1.length 32) (dhPk ikB) (dhPk spkB) (kemPk pqskB)
        (some (dhPk opkB)) (rnd (r3bTr1.length + 1) 32) := by
      simp only [aliceAgreement, Option.map, opkVar, agree_variant1_dhPk]
    dsimp only [r3b_keys, r3b_out, aliceOutOpk,
      _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    erw [heq]
    exact bobAgreement_honest_opk ikA (rnd r3bTr1.length 32) ikB spkB pqskB opkB (rnd (r3bTr1.length + 1) 32)
  exact bobFinish_reach (opkSk := some opkB) (kh := khOpk) (regA := 1)
    (mh := { ek := r3bTr1.length + 3, ct := r3bTr1.length + 4, msg := r3bTr2.length + 6 })
    (pqIdx := r3bTr2.length + 2) (honest := true) r3 (at?_mono h4_3 hb9) (at?_mono h4_3 hs13)
    (at?_mono h4_3 hp19) (at?_mono hopk_3 hopk24) ⟨_, at?_mono h4_3 ha1⟩
    (at?_mono h2_3 af.1) (at?_mono h2_3 af.2.1) (isCanonicalKey_dhPk _) hagree
    (encTr_msg_at r3bTr2 "alice" (r3bTr1.length + 8) r3b_stA0 r3b_coins0 r3b_key0 r3b_m0 rfl rfl rfl)
    rfl rfl rfl rfl rfl
    (spqrRecv_init_agree r3b_keys.pqr r3b_coins0 r3b_pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _))
    (at?_mono (by dy_le) (encTr_pq_at r3bTr2 "alice" (r3bTr1.length + 8) r3b_stA0 r3b_key0 r3b_key0 rfl rfl))
    (by
      show (kdfCk (createChain r3b_keys.rk (dhPk spkB) r3b_dhsA).2).2 =
        (kdfCk (createChain r3b_keys.rk (dhPk r3b_dhsA) spkB).2).2
      rw [createChain_comm r3b_keys.rk r3b_dhsA spkB])
    (fun _ h => by
      cases h; simp only [Bool.not_eq_true']; refine someEventB_of_evIdxOf_nil ?_
      dsimp only [r3bTr3, r3bTr2, aliceTrOpk, r3bTr1, t4Opk, genOneTimePrekeyTr]
      dy_ev_peel
      rw [evIdxOf_encTr_pq, evIdxOf_aliceTrOpt_false (hp := fun _ _ _ _ _ _ _ _ => rfl)]
      dy_ev_peel; exact evIdx_t4_false _)

theorem r3bTrace_bobDone : r3bTrace.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB)
    (dhPk ikA) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) r3b_out.ek r3b_out.ct r3b_keys) 46 :=
  bobFinish_bobDone (by show r3bTr3.length + 3 = 46; rw [r3bTr3_len])

private theorem evIdx_r3bTrace {p : PQXDHEvent → Bool}
    (hopk : ∀ b k, p (.OPKUsed b k) = false := by intros; rfl)
    (hb : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.BobDone "bob" "alice" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl) :
    evIdx r3bTrace p = evIdx r3bTr2 p := by
  dsimp only [r3bTrace]
  rw [evIdx_bobFinishTr (opkPk := some (dhPk opkB)) hb (fun _ h => by injection h; subst ‹_›; exact hopk _ _)]
  change evIdxOf PQXDHEvent _ _ = _; exact evIdxOf_encTr_pq _ _ _ _ _ _

theorem r3bTrace_aliceDone_opk_eq {a b' : Participant} {ikA' ikB' spk' pqpk' : Bytes}
    {opk' : Option Bytes} {ek' ct' : Bytes} {keys' : HandshakeKeys} {j : Nat}
    (h : r3bTrace.EventLoggedAt (PQXDHEvent.AliceDone a b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') j) :
    opk' = some opkVar := by
  have hidx : evIdx r3bTrace isAliceDoneAny = [32] := by
    rw [evIdx_r3bTrace (p := isAliceDoneAny)]; dsimp only [r3bTr2, aliceTrOpk]
    rw [evIdx_aliceTrOpt_true (p := isAliceDoneAny), r3bTr1_len]
    change evIdxOf PQXDHEvent _ _ ++ _ = _; dsimp only [r3bTr1, t4Opk, genOneTimePrekeyTr]; dy_ev_peel
    rw [show evIdxOf PQXDHEvent t4 isAliceDoneAny = [] from evIdx_t4_false _]; rfl
  have hm := mem_evIdx h (p := isAliceDoneAny) rfl
  rw [hidx, List.mem_singleton] at hm; subst hm
  have h32 : r3bTrace.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB)
      (dhPk spkB) (kemPk pqskB) (some opkVar) r3b_out.ek r3b_out.ct r3b_keys) 32 :=
    eventLoggedAt_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _)
      (by dsimp only [r3bTrace, bobFinishTr]; dy_le))
      (by have af := (aliceTrOpt_facts r3bTr1 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some opkVar)).2.2.1
          rwa [r3bTr1_len] at af)
  cases ev_unique h32 h; rfl

theorem r3bTrace_no_thm8Excuse :
    ¬ PQXDH.HandshakeAuthWasCompromised "bob" "alice" (dhPk ikA) (dhPk spkB) 46 r3bTrace := by
  have hcomp : evIdx r3bTrace isCompromise = [] := by
    rw [evIdx_r3bTrace (p := isCompromise)]; change evIdxOf PQXDHEvent _ _ = _; dsimp only [r3bTr2, aliceTrOpk]
    rw [evIdxOf_aliceTrOpt_false (p := isCompromise)]; dsimp only [r3bTr1, t4Opk, genOneTimePrekeyTr]; dy_ev_peel
    exact evIdx_t4_false _
  rintro (hk | hk | hk) <;> exact not_loggedBefore_of_none hcomp rfl hk

/-! ## `Thm8Case` and Event-Absence Helpers -/

theorem no_thm8Agreement_of_no_aliceDone {tr : ExecTrace} (hidx : evIdx tr isAliceDoneAny = [])
    {a : Participant} {spk pqpk : Bytes} {opk : Option Bytes} {i : Nat} :
    ¬ PQXDH.ResponderSessionAgreement a spk pqpk opk i tr := by
  rintro ⟨b', ikA', ikB', spk', opk', ek', ct', keys', j, hEv, _⟩
  exact not_logged hidx (p := isAliceDoneAny) rfl ⟨j, hEv⟩

/-- Case-indexed form of `PQXDH.HandshakeAuthWasCompromised` indexed by `Fin 3`. -/
@[expose] def Thm8Case (b a : Participant) (ikA spk : Bytes) (i : Nat) (tr : ExecTrace) : Fin 3 → Prop
  | 0 => LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr
  | 1 => LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr
  | 2 => LoggedBefore PQXDHEvent.BrokenDH i tr

theorem handshakeAuthWasCompromised_iff_exists_thm8Case
    (b a : Participant) (ikA spk : Bytes) (i : Nat) (tr : ExecTrace) :
    PQXDH.HandshakeAuthWasCompromised b a ikA spk i tr ↔ ∃ k : Fin 3, Thm8Case b a ikA spk i tr k :=
  ⟨fun | .inl h => ⟨0, h⟩ | .inr (.inl h) => ⟨1, h⟩ | .inr (.inr h) => ⟨2, h⟩,
   fun | ⟨0, h⟩ => .inl h | ⟨1, h⟩ => .inr (.inl h) | ⟨2, h⟩ => .inr (.inr h)⟩

theorem trIKA_not_other_thm8Case (k : Fin 3) (hk : k ≠ 0) :
    ¬ Thm8Case "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trIKA k := match k with
  | 0 => absurd rfl hk
  | 1 => not_loggedBefore_of_none (witIKA_bundle.1.evIdx_eq isCompSPK_imp) rfl
  | 2 => not_loggedBefore_of_none (witIKA_bundle.1.evIdx_eq isBrokenDH_imp) rfl

theorem trSPKB_not_other_thm8Case (k : Fin 3) (hk : k ≠ 1) :
    ¬ Thm8Case "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trSPKB k := match k with
  | 0 => not_loggedBefore_of_none (witSPKB_bundle.1.evIdx_eq isCompIK_imp) rfl
  | 1 => absurd rfl hk
  | 2 => not_loggedBefore_of_none (witSPKB_bundle.1.evIdx_eq isBrokenDH_imp) rfl

theorem trBrokenDHB_not_other_thm8Case (k : Fin 3) (hk : k ≠ 2) :
    ¬ Thm8Case "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trBrokenDHB k := match k with
  | 0 => not_loggedBefore_of_none (witBrokenDHB_bundle.1.evIdx_eq isCompIK_imp) rfl
  | 1 => not_loggedBefore_of_none (witBrokenDHB_bundle.1.evIdx_eq isCompSPK_imp) rfl
  | 2 => absurd rfl hk

theorem trAlias_no_thm8Excuse :
    ¬ PQXDH.HandshakeAuthWasCompromised "bob" "alice" (dhPk ikA) (dhPk spkB) 44 trAlias := by
  rintro (hk | hk | hk)
  · exact not_loggedBefore_of_none (witAlias_bundle.1.evIdx_eq (isCompIkOf_imp "alice")) (by simp [isCompIkOf]) hk
  · exact not_loggedBefore_of_none (witAlias_bundle.1.evIdx_eq isCompSPK_imp) rfl hk
  · exact not_loggedBefore_of_none (witAlias_bundle.1.evIdx_eq isBrokenDH_imp) rfl hk

theorem t8_no_thm8Case (k : Fin 3) : ¬ Thm8Case "bob" "alice" (dhPk ikA) (dhPk spkB) 47 t8 k :=
  match k with | 0 | 1 | 2 => not_loggedBefore_of_none evIdx_t8_comp rfl

theorem t8_aliceDone_idx_eq {a b' : Participant} {ikA' ikB' spk' pqpk' : Bytes}
    {opk' : Option Bytes} {ek' ct' : Bytes} {keys' : HandshakeKeys} {j : Nat}
    (h : t8.EventLoggedAt (PQXDHEvent.AliceDone a b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') j) :
    j = 27 := by
  have hidx : evIdx t8 isAliceDoneAny = [27] := by
    change evIdxOf PQXDHEvent t8 isAliceDoneAny = [27]
    dsimp only [t8]; dy_ev_peel; dsimp only [t7, t6]
    rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
    change evIdx t5 isAliceDoneAny = [27]; dsimp only [t5, aliceTr]
    rw [evIdx_aliceTrOpt_true (p := isAliceDoneAny), t4_length, evIdx_t4_false isAliceDoneAny]; rfl
  have hm := mem_evIdx h (p := isAliceDoneAny) rfl
  rw [hidx, List.mem_singleton] at hm; exact hm

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHAuthTraces
