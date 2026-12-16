/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2AliceClean
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit

/-!
# Clean Bob Responder & Out-of-Order Decrypt Steps (`tr4Clean`, `tr5Clean`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at isCurrentSnapshot_self
   spqrRecv_init_b2a_1 skipTr_one t4_entry_facts storedSecrets_append_non
   storedStates_append_non storedStates_append_st)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (forall_lt_append getEventAt_append_of_lt getEventAt_append_self_same
   getEventAt_append_self_none)

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

noncomputable section Step2Part2D

open Symbolic.Swarm.COMPOSED
open DY.Libsignal.Composed
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs
open ByteSpecs (hmacWith sha256With)
open _root_.Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey

def tr4Clean (cl1 cl2 : Nat) : ExecTrace :=
  let o := Runs.bobOut ikBSkClean spkBSkClean pqskBClean ikAPkClean oClean.ek oClean.ct oClean.keys
  let sInfo := (stB3Clean cl1 cl2).sessionInfo "bob"
  ((((((((((tr3Clean cl1 cl2).append (CompTrace.RndE 32)).append
    (CompTrace.NetE spqrKeyB3Clean)).append
    (CompTrace.PQEvE (.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (CompTrace.TREvE (.DHRatchet "bob" "alice" (DY.DiffieHellman.dhPk stA0Clean.dhs) (DY.DiffieHellman.dhPk dhsBClean)))).append
    (CompTrace.TREvE (.HonestDH sInfo dhsBClean 0))).append
    (CompTrace.CEvE (.HandshakeSession sInfo 47))).append
    (CompTrace.TREvE (.SkippedKeyStored sInfo (DY.DiffieHellman.dhPk stA0Clean.dhs) 0
      (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2 2 54))).append
    (CompTrace.TREvE (.Received "bob" "alice" (DY.DiffieHellman.dhPk stA0Clean.dhs) 1 (randTerm 38 32)))).append
    (CompTrace.TREvE (.MessageKey sInfo .receiver
      (DY.Libsignal.TripleRatchet.kdfCk (stA1Clean cl1).cks).2 (salt2Clean cl1 cl2) 1 2 54))).append
    (CompTrace.TRStE "bob" (stB3Clean cl1 cl2))

theorem tr4Clean_len (cl1 cl2 : Nat) : (tr4Clean cl1 cl2).length = 55 := by
  simp only [tr4Clean, append_len, tr3Clean_len]

theorem tr3_le_tr4Clean (cl1 cl2 : Nat) : tr3Clean cl1 cl2 ≤ tr4Clean cl1 cl2 := by
  unfold tr4Clean; dsimp only; iterate 9 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

def tr5Clean (cl1 cl2 : Nat) : ExecTrace :=
  let sInfo := (stB3Clean cl1 cl2).sessionInfo "bob"
  (((((tr4Clean cl1 cl2).append (CompTrace.NetE (spqrKeyB4Clean cl1 cl2))).append
    (CompTrace.TREvE (.SkippedKeyUsed sInfo 51))).append
    (CompTrace.TREvE (.Received "bob" "alice" (DY.DiffieHellman.dhPk stA0Clean.dhs) 0 (randTerm 31 32)))).append
    (CompTrace.TREvE (.MessageKey sInfo .receiver
      (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2 (salt1Clean cl1) 0 2 54))).append
    (CompTrace.TRStE "bob" (stB4Clean cl1 cl2))

theorem tr5Clean_len (cl1 cl2 : Nat) : (tr5Clean cl1 cl2).length = 60 := by
  simp only [tr5Clean, append_len, tr4Clean_len]

theorem tr4_le_tr5Clean (cl1 cl2 : Nat) : tr4Clean cl1 cl2 ≤ tr5Clean cl1 cl2 := by
  unfold tr5Clean; dsimp only; iterate 4 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

private theorem normalizeX25519Key_dhPk (sk : DY.Bytes) :
    DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk) = DY.DiffieHellman.dhPk sk := by
  have hv : (DY.DiffieHellman.dhPk sk).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  unfold DY.X25519.normalizeX25519Key; rw [hv]

theorem x25519LowOrder_dhPk_false (sk : DY.Bytes) :
    DY.X25519.x25519LowOrder (DY.DiffieHellman.dhPk sk) = false := by
  have hv : (DY.DiffieHellman.dhPk sk).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  unfold DY.X25519.x25519LowOrder; rw [normalizeX25519Key_dhPk]
  dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hv]

theorem spqrEmptyMsg_sendMsg_false (st coins : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (DY.Spqr.spqrSend st coins).2.2 = false := by
  have hv : ((DY.Spqr.spqrSend st coins).2.2).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes)
  unfold DY.Spqr.spqrEmptyMsg
  dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hv]

theorem s3Clean_runs (cl1 cl2 : Nat) :
    s3Clean.ok (tr3Clean cl1 cl2) = true ∧ s3Clean.next (tr3Clean cl1 cl2) = tr4Clean cl1 cl2 := by
  have h13 : tr1Clean ≤ tr3Clean cl1 cl2 :=
    Trace.le_trans _ _ _ (tr1_le_tr2Clean cl1) (tr2_le_tr3Clean cl1 cl2)
  have h03 : HonestSession.t4 ≤ tr3Clean cl1 cl2 :=
    setupTrace_r0_eq_t4 ▸ Trace.le_trans _ _ _ tr0_le_tr1Clean h13
  obtain ⟨_, _, _, _, ht1, _, _, ht9, ht13, _, _, ht19, _, _⟩ := t4_entry_facts
  have hat40 : (((tr3Clean cl1 cl2).append (Runs.RndE 32)).append (Runs.NetE spqrKeyB3Clean)).at? 40 =
      some (Runs.NetE (salt2Clean cl1 cl2)) := by
    refine at?_mono (le_append_of_le (Trace.append_le _ _) _) ?_
    unfold tr3Clean salt2Clean coins2Clean localEncTr
    have h39 : 39 = (tr2Clean cl1).length + 1 := by rw [tr2Clean_len]
    rw [h39]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, tr2Clean_len]))
  have hcan : DY.Libsignal.PQXDH.isCanonicalKey oClean.ek = true := by
    have hv : oClean.ek.view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
        ({ sk := randTerm ((setupTrace r0).length + 0) 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    unfold DY.Libsignal.PQXDH.isCanonicalKey; rw [hv]
    rw [show oClean.ek = DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 0) 32) from rfl,
      x25519LowOrder_dhPk_false]; rfl
  set c0 : DY.Libsignal.TripleRatchet.RecvChain :=
    { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
      chainKey := stA0Clean.cks, index := 0, rIdx := 2 }
  set st' : DY.Libsignal.TripleRatchet.TRState :=
    { stB3Clean cl1 cl2 with recv := [c0], spqr := spqrB0Clean }
  have hrs : Runs.ratchetState
      (Runs.bobSt0 "alice" ikBSkClean spkBSkClean ikAPkClean oClean.keys (msg2Clean cl1 cl2))
      (msg2Clean cl1 cl2).ratchetKey (Runs.rnd (tr3Clean cl1 cl2).length 32) = (st', c0) := by
    rw [tr3Clean_len]; unfold Runs.ratchetState Runs.bobSt0; dsimp only
    have hrk : (msg2Clean cl1 cl2).ratchetKey = DY.DiffieHellman.dhPk stA0Clean.dhs := rfl
    rw [hrk, normalizeX25519Key_dhPk, Runs.createChain_comm oClean.keys.rk stA0Clean.dhs spkBSkClean]; rfl
  have hrecv : DY.Spqr.spqrRecv st'.spqr (msg2Clean cl1 cl2).pqRatchet 1 =
      some (spqrB3Clean cl1 cl2, spqrKeyB3Clean) := by
    change DY.Spqr.spqrRecv spqrB0Clean (pqm2Clean cl1 cl2) 1 = _
    unfold DY.Spqr.spqrRecv spqrB0Clean DY.Spqr.spqrInit pqm2Clean
    rw [spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, _root_.DY.BytesView.view_pack]
    have hdir : DY.Spqr.spqrParamsDir? DY.Libsignal.TripleRatchet.spqrB2A = some .b2a := by
      simp [DY.Spqr.spqrParamsDir?, DY.Libsignal.TripleRatchet.spqrB2A,
        DY.Spqr.encodeSpqrDirectionParams, DY.Literal.bytesToLiteral,
        DY.Literal.CanMkLiteral.bytesToLiteral, DY.Literal.literalToBytes,
        DY.Literal.CanMkLiteral.literalToBytes, _root_.DY.BytesView.view_pack,
        DY.Spqr.Direction.toByte]
    rw [hdir]; rfl
  have hout : Eq (α := DY.Libsignal.TripleRatchet.TRState)
      { st' with
        recv := DY.Libsignal.TripleRatchet.setRecvChain st'.recv (recvChainB3Clean cl1 cl2)
        spqr := spqrB3Clean cl1 cl2 } (stB3Clean cl1 cl2) := by
    simp [st', c0, stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.setRecvChain]
  have hrun := Runs.Runs.bobStart (kh := ⟨9, 13, 19, none⟩) (mh := ⟨25, 26, 44⟩)
    (at?_mono h03 ht9) (at?_mono h03 ht13) (at?_mono h03 ht19) rfl (at?_mono h03 ht1)
    (at?_mono h13 hat25_tr1Clean) (at?_mono h13 hat26_tr1Clean) hcan
    (Runs.bobAgreement_honest ikASkClean (randTerm ((setupTrace r0).length + 0) 32)
      ikBSkClean spkBSkClean pqskBClean (randTerm ((setupTrace r0).length + 1) 32))
    (hat44_tr3Clean cl1 cl2) (parse_m2Clean cl1 cl2) rfl (x25519LowOrder_dhPk_false stA0Clean.dhs)
    hrs rfl hrecv hat40 (Runs.mac_ok rfl rfl rfl) (Runs.dec_ok rfl) hout
  have h1 : ((DY.Libsignal.Composed.bobStart "bob" "alice" ⟨9, 13, 19, none⟩ 1 ⟨25, 26, 44⟩ 40 1).run
      (tr3Clean cl1 cl2)).1.isSome = true := by rw [hrun.1]; rfl
  refine ⟨(stepIn_ok DY.Libsignal.Composed.bobStart.reachability
      ("bob", "alice", (⟨9, 13, 19, none⟩ : DY.Libsignal.PQXDH.BobKeyHandles), 1,
        (⟨25, 26, 44⟩ : DY.Libsignal.PQXDH.PreKeyMsgHandles), 40, (1 : UInt32))
      (tr3Clean cl1 cl2)).trans h1,
    (stepIn_next DY.Libsignal.Composed.bobStart.reachability
      ("bob", "alice", (⟨9, 13, 19, none⟩ : DY.Libsignal.PQXDH.BobKeyHandles), 1,
        (⟨25, 26, 44⟩ : DY.Libsignal.PQXDH.PreKeyMsgHandles), 40, (1 : UInt32))
      (tr3Clean cl1 cl2)).trans (hrun.2.trans ?_)⟩
  rw [Runs.skipTr_one (h1 := rfl)]
  have hsinfo : st'.sessionInfo "bob" = (stB3Clean cl1 cl2).sessionInfo "bob" := rfl
  simp only [append_len, tr3Clean_len, hsinfo]; rfl

private theorem all_trEv_pred_append_non {P : DY.Libsignal.TripleRatchet.TREvent → Prop}
    {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TREntry) = none)
    (hpre : ∀ i < tr.length, ∀ ev, tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev) :
    ∀ i < (tr.append e).length, ∀ ev,
      (tr.append e).getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev :=
  forall_lt_append
    (fun t i => ∀ ev, t.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev)
    (fun t e' i hi => by simp only [getEventAt_append_of_lt DY.Libsignal.TripleRatchet.TREvent t e' hi])
    e hpre (fun _ hev => by
      rw [getEventAt_append_self_none DY.Libsignal.TripleRatchet.TREvent tr e hnone] at hev; cases hev)

private theorem all_trEv_pred_append_ev {P : DY.Libsignal.TripleRatchet.TREvent → Prop}
    {tr : ExecTrace} (ev0 : DY.Libsignal.TripleRatchet.TREvent) (hev0 : P ev0)
    (hpre : ∀ i < tr.length, ∀ ev, tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev) :
    ∀ i < (tr.append (CompTrace.TREvE ev0)).length, ∀ ev,
      (tr.append (CompTrace.TREvE ev0)).getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev :=
  forall_lt_append
    (fun t i => ∀ ev, t.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev)
    (fun t e' i hi => by simp only [getEventAt_append_of_lt DY.Libsignal.TripleRatchet.TREvent t e' hi])
    (CompTrace.TREvE ev0) hpre (fun ev hev => by
      rw [show CompTrace.TREvE ev0 = DY.ProtocolEvent.ExecEntryT.mk ev0 from rfl,
          getEventAt_append_self_same DY.Libsignal.TripleRatchet.TREvent tr ev0] at hev
      injection hev with h; exact h ▸ hev0)

private theorem all_trEv_pred_tr3Clean {P : DY.Libsignal.TripleRatchet.TREvent → Prop}
    (cl1 cl2 : Nat)
    (hinit : ∀ a b rk spk, P (.InitSession a b rk spk))
    (hsent : ∀ me p rk ns m, P (.Sent me p rk ns m))
    (hmk : ∀ s d seed pq n rIdx src, P (.MessageKey s d seed pq n rIdx src)) :
    ∀ i < (tr3Clean cl1 cl2).length, ∀ ev,
      (tr3Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev → P ev := by
  unfold tr3Clean tr2Clean tr1Clean localEncTr localAliceStartTr; dsimp only
  rw [setupTrace_r0_eq]
  unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
  dsimp only
  repeat (first
    | refine all_trEv_pred_append_non _ rfl ?_
    | refine all_trEv_pred_append_ev _ (hinit ..) ?_
    | refine all_trEv_pred_append_ev _ (hsent ..) ?_
    | refine all_trEv_pred_append_ev _ (hmk ..) ?_)
  intro i hi; rw [DY.Trace.length_eq_1] at hi; omega

theorem hat37_tr4Clean (cl1 cl2 : Nat) :
    ((tr4Clean cl1 cl2).at? 37 : Option DY.Network.ExecEntryT) = some (Runs.NetE (m1Clean cl1)) := by
  have hat37_2 : ((tr2Clean cl1).at? 37 : Option DY.Network.ExecEntryT) =
      some (Runs.NetE (m1Clean cl1)) := by
    have hm1 : m1Clean cl1 = localEncMsg stA0Clean (randTerm (tr1Clean.length + 1) cl1)
        (salt1Clean cl1) (randTerm tr1Clean.length 32) := by
      unfold m1Clean coins1Clean; rw [tr1Clean_len]
    rw [hm1]; unfold tr2Clean localEncTr
    exact at?_append_at _ _ (by simp only [append_len, tr1Clean_len])
  exact at?_mono (Trace.le_trans _ _ _ (tr2_le_tr3Clean cl1 cl2) (tr3_le_tr4Clean cl1 cl2)) hat37_2

theorem s4Clean_runs (cl1 cl2 : Nat) :
    s4Clean.ok (tr4Clean cl1 cl2) = true ∧ s4Clean.next (tr4Clean cl1 cl2) = tr5Clean cl1 cl2 := by
  have hat54 : (tr4Clean cl1 cl2).at? 54 = some (Runs.StT "bob" (stB3Clean cl1 cl2)) := by
    unfold tr4Clean; dsimp only; exact at?_append_at _ _ (by simp only [append_len, tr3Clean_len])
  have hat51 : (tr4Clean cl1 cl2).at? 51 =
      some (Runs.EvT (.SkippedKeyStored ((stB3Clean cl1 cl2).sessionInfo "bob")
        (DY.DiffieHellman.dhPk stA0Clean.dhs) 0
        (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2 2 54)) := by
    unfold tr4Clean; dsimp only
    exact at?_mono (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _)
      (at?_append_at _ _ (by simp only [append_len, tr3Clean_len]))
  have hat33 : ((tr4Clean cl1 cl2).append (Runs.NetE (spqrKeyB4Clean cl1 cl2))).at? 33 =
      some (Runs.NetE (salt1Clean cl1)) := by
    have hat33_2 : ((tr2Clean cl1).at? 33 : Option DY.Network.ExecEntryT) =
        some (Runs.NetE (salt1Clean cl1)) := by
      unfold tr2Clean salt1Clean coins1Clean localEncTr
      have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
      rw [h32]
      exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
        (at?_append_at _ _ (by simp only [append_len, tr1Clean_len]))
    exact at?_mono (le_append_of_le (Trace.le_trans _ _ _ (tr2_le_tr3Clean cl1 cl2)
      (tr3_le_tr4Clean cl1 cl2)) _) hat33_2
  have hunused : (!DY.Libsignal.TripleRatchet.skippedKeyUsedB (tr4Clean cl1 cl2) 51) = true := by
    have hall : ∀ i < (tr4Clean cl1 cl2).length, ∀ ev,
        (tr4Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev →
        (match ev with | .SkippedKeyUsed _ k => k == 51 | _ => false) = false := by
      unfold tr4Clean; dsimp only
      refine all_trEv_pred_append_non _ rfl (all_trEv_pred_append_ev _ rfl
        (all_trEv_pred_append_ev _ rfl (all_trEv_pred_append_ev _ rfl
          (all_trEv_pred_append_non _ rfl (all_trEv_pred_append_ev _ rfl
            (all_trEv_pred_append_ev _ rfl (all_trEv_pred_append_non _ rfl
              (all_trEv_pred_append_non _ rfl (all_trEv_pred_append_non _ rfl
                (all_trEv_pred_tr3Clean cl1 cl2 (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
                  (fun _ _ _ _ _ _ _ => rfl)))))))))))
    unfold DY.Libsignal.TripleRatchet.skippedKeyUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
    rw [Bool.not_eq_true', List.any_eq_false]
    intro i hi
    simp only [Bool.not_eq_true]
    cases hev : (tr4Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rfl
    | some ev =>
      have h := hall i (List.mem_range.mp hi) ev hev
      cases ev <;> exact h
  have hrecv : DY.Spqr.spqrRecv (stB3Clean cl1 cl2).spqr (msg1Clean cl1).pqRatchet 1 =
      some (spqrB4Clean cl1 cl2, spqrKeyB4Clean cl1 cl2) := by
    change DY.Spqr.spqrRecv (spqrB3Clean cl1 cl2) (pqm1Clean cl1) 1 = _
    have hni : (spqrB3Clean cl1 cl2).view? DY.Spqr.InitState.SubF = none :=
      Runs.notInit_recv spqrB0Clean (pqm2Clean cl1 cl2)
    unfold DY.Spqr.spqrRecv pqm1Clean
    rw [spqrEmptyMsg_sendMsg_false]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hni]; rfl
  have hrun := Runs.Runs.messageDecryptSkipped hat54 (hat37_tr4Clean cl1 cl2)
    (parse_m1Clean cl1) rfl hat51
    ⟨rfl, rfl, rfl, by simp [stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]⟩
    hunused hrecv hat33 (Runs.mac_ok rfl rfl rfl) (Runs.dec_ok rfl)
    (stOut := stB4Clean cl1 cl2) rfl
  have h1 : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped "bob" 54 37 51 33 1).run
      (tr4Clean cl1 cl2)).1.isSome = true := by rw [hrun.1]; rfl
  exact ⟨(stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      ("bob", 54, 37, 51, 33, (1 : UInt32)) (tr4Clean cl1 cl2)).trans h1,
    (stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      ("bob", 54, 37, 51, 33, (1 : UInt32)) (tr4Clean cl1 cl2)).trans hrun.2⟩

theorem runTrace_ss4Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    runTrace r (ss4Clean cl1 cl2) = tr4Clean cl1 cl2 := by
  unfold runTrace ss4Clean; rw [setupTrace_eq_of_fits hp]; dsimp only [runSteps]
  rw [s0Clean_runs.2, (s1Clean_runs cl1).2, (s2Clean_runs cl1 cl2).2, (s3Clean_runs cl1 cl2).2]

theorem runTrace_ss5Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    runTrace r (ss5Clean cl1 cl2) = tr5Clean cl1 cl2 := by
  unfold runTrace ss5Clean; rw [setupTrace_eq_of_fits hp]; dsimp only [runSteps]
  rw [s0Clean_runs.2, (s1Clean_runs cl1).2, (s2Clean_runs cl1 cl2).2,
      (s3Clean_runs cl1 cl2).2, (s4Clean_runs cl1 cl2).2]

theorem honestSaltsOf_ss4Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    honestSaltsOf r (ss4Clean cl1 cl2) = [DY.Spqr.zeroKey, salt1Clean cl1, salt2Clean cl1 cl2] := by
  have hs3 := honestSaltsOf_ss3Clean hp cl1 cl2
  unfold honestSaltsOf ss3Clean at hs3
  unfold honestSaltsOf ss4Clean
  rw [setupTrace_eq_of_fits hp] at hs3 ⊢
  simp only [honestKeysOf.eq_2, honestKeysOf.eq_1, s0Clean_runs.2, (s1Clean_runs cl1).2,
    (s2Clean_runs cl1 cl2).2] at hs3 ⊢
  have hp3 : s3Clean.publishedSpqrKey? (tr3Clean cl1 cl2) = none := rfl
  simpa [hp3] using hs3

theorem honestSaltsOf_ss5Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    honestSaltsOf r (ss5Clean cl1 cl2) = [DY.Spqr.zeroKey, salt1Clean cl1, salt2Clean cl1 cl2] := by
  have hs4 := honestSaltsOf_ss4Clean hp cl1 cl2
  unfold honestSaltsOf ss4Clean at hs4
  unfold honestSaltsOf ss5Clean
  rw [setupTrace_eq_of_fits hp] at hs4 ⊢
  simp only [honestKeysOf.eq_2, honestKeysOf.eq_1, s0Clean_runs.2, (s1Clean_runs cl1).2,
    (s2Clean_runs cl1 cl2).2, (s3Clean_runs cl1 cl2).2] at hs4 ⊢
  have hp4 : s4Clean.publishedSpqrKey? (tr4Clean cl1 cl2) = none := rfl
  simpa [hp4] using hs4

noncomputable def vis4Clean (cl1 cl2 : Nat) : List VisEntry :=
  vis3Clean cl1 cl2 ++ stepView s3Clean (tr3Clean cl1 cl2) (runWrapped ev3)

noncomputable def vis5Clean (cl1 cl2 : Nat) : List VisEntry :=
  vis4Clean cl1 cl2 ++ stepView s4Clean (tr4Clean cl1 cl2) (runWrapped ev4)

private theorem stepsWF_append_one :
    ∀ {ss : List Step} {s : Step} {tr : ExecTrace},
      StepsWF ss tr → s.PreCond (runSteps ss tr) → s.LocalOk (runSteps ss tr) →
      StepsWF (ss ++ [s]) tr
  | [], _, _, _, hp, hl => ⟨hp, hl, trivial⟩
  | _ :: _, _, _, ⟨hp0, hl0, hr⟩, hp, hl => ⟨hp0, hl0, stepsWF_append_one hr hp hl⟩

theorem stepsWF_ss4Clean {r : ProtocolSetup} (hp : FitsPins r)
    {cl1 cl2 : Nat} (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) : StepsWF (ss4Clean cl1 cl2) (setupTrace r) := by
  refine stepsWF_append_one (stepsWF_ss3Clean hp hcl1 hcl2) ?_ trivial
  have htr : runSteps (ss3Clean cl1 cl2) (setupTrace r) = tr3Clean cl1 cl2 := by
    rw [setupTrace_eq_of_fits hp]; dsimp only [ss3Clean, runSteps]
    rw [s0Clean_runs.2, (s1Clean_runs cl1).2, (s2Clean_runs cl1 cl2).2]
  rw [htr]
  exact Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.Composed.bobStart.reachability
    ("bob", "alice", (⟨9, 13, 19, none⟩ : DY.Libsignal.PQXDH.BobKeyHandles), 1,
      (⟨25, 26, 44⟩ : DY.Libsignal.PQXDH.PreKeyMsgHandles), 40, (1 : UInt32))
    (tr3Clean cl1 cl2) trivial

theorem stepsWF_ss5Clean {r : ProtocolSetup} (hp : FitsPins r)
    {cl1 cl2 : Nat} (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) : StepsWF (ss5Clean cl1 cl2) (setupTrace r) := by
  refine stepsWF_append_one (stepsWF_ss4Clean hp hcl1 hcl2) ?_ trivial
  rw [show runSteps (ss4Clean cl1 cl2) (setupTrace r) = tr4Clean cl1 cl2 from
    runTrace_ss4Clean hp cl1 cl2]
  have hcur : DY.Libsignal.TripleRatchet.isCurrentSnapshot (tr4Clean cl1 cl2) 54 = true := by
    unfold tr4Clean; dsimp only
    exact isCurrentSnapshot_self _ "bob" _ (by simp only [append_len, tr3Clean_len])
  exact Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
    ("bob", 54, 37, 51, 33, (1 : UInt32)) (tr4Clean cl1 cl2) hcur

theorem stepsStateFaithful_ss5Clean (r : ProtocolSetup) (cl1 cl2 : Nat) :
    StepsStateFaithful r (ss5Clean cl1 cl2) := by
  intro i j si sj p k b hij hsi hsj hl1 _ hl2
  have hj_lt : j < 5 := by
    by_contra hge; rw [List.getElem?_eq_none (by simp [ss5Clean]; omega)] at hsj; cases hsj
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl
  · simp [ss5Clean, s0Clean, Step.stateLoad?] at hsi hl1; subst hsi; cases hl1
  · have hj_cases : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl | rfl <;>
      (simp only [ss5Clean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
       subst hsi hsj; simp [s1Clean, s2Clean, s3Clean, s4Clean, Step.stateLoad?] at hl1 hl2)
    · omega
    · exact absurd (hl1.1.trans hl2.1.symm) (by decide)
  · have hj_cases : j = 3 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl <;>
      (simp only [ss5Clean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
       subst hsi hsj; simp [s2Clean, s3Clean, s4Clean, Step.stateLoad?] at hl1 hl2)
    exact absurd (hl1.1.trans hl2.1.symm) (by decide)
  · simp only [ss5Clean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi
    subst hsi; simp [s3Clean, Step.stateLoad?] at hl1

theorem stepsStateFaithful_ss4Clean (r : ProtocolSetup) (cl1 cl2 : Nat) :
    StepsStateFaithful r (ss4Clean cl1 cl2) := by
  intro i j si sj p k b hij hsi hsj hl1 hcl hl2
  have hlt : ∀ {n : Nat} {s : Step}, (ss4Clean cl1 cl2)[n]? = some s → n < (ss4Clean cl1 cl2).length := by
    intro n s hn; by_contra h; rw [List.getElem?_eq_none (by omega)] at hn; cases hn
  have lift : ∀ {n : Nat} {s : Step}, (ss4Clean cl1 cl2)[n]? = some s →
      (ss5Clean cl1 cl2)[n]? = some s := fun hn => by
    rw [show ss5Clean cl1 cl2 = ss4Clean cl1 cl2 ++ [s4Clean] from rfl,
      List.getElem?_append_left (hlt hn)]; exact hn
  have htake : List.take i (ss5Clean cl1 cl2) = List.take i (ss4Clean cl1 cl2) := by
    rw [show ss5Clean cl1 cl2 = ss4Clean cl1 cl2 ++ [s4Clean] from rfl,
      List.take_append_of_le_length (Nat.le_of_lt (hlt hsi))]
  exact stepsStateFaithful_ss5Clean r cl1 cl2 i j si sj p k b hij (lift hsi) (lift hsj) hl1
    (htake ▸ hcl) hl2

theorem attackerKnows_c1_tr4Clean (cl1 cl2 : Nat) :
    (m1Clean cl1).AttackerKnows (tr4Clean cl1 cl2) :=
  DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 37
    (by rw [DY.Trace.MessageSentAt_eq_1]; exact hat37_tr4Clean cl1 cl2)

theorem attackerKnows_c1_tr5Clean (cl1 cl2 : Nat) :
    (m1Clean cl1).AttackerKnows (tr5Clean cl1 cl2) :=
  DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 37
    (by rw [DY.Trace.MessageSentAt_eq_1]; exact at?_mono (tr4_le_tr5Clean cl1 cl2) (hat37_tr4Clean cl1 cl2))

theorem storedSecrets_tr4Clean_eq (cl1 cl2 : Nat) :
    storedSecrets (tr4Clean cl1 cl2) = storedSecrets (tr3Clean cl1 cl2) := by
  unfold tr4Clean; dsimp only; repeat rw [storedSecrets_append_non _ _ rfl]

theorem storedSecrets_tr5Clean_eq (cl1 cl2 : Nat) :
    storedSecrets (tr5Clean cl1 cl2) = storedSecrets (tr3Clean cl1 cl2) := by
  unfold tr5Clean; dsimp only
  repeat rw [storedSecrets_append_non _ _ rfl]
  exact storedSecrets_tr4Clean_eq cl1 cl2

theorem storedStates_tr4Clean_eq (cl1 cl2 : Nat) :
    storedStates r0 (tr4Clean cl1 cl2) =
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean cl1⟩, ⟨"alice", stA2Clean cl1 cl2⟩,
       ⟨"bob", stB3Clean cl1 cl2⟩] := by
  unfold tr4Clean; dsimp only
  rw [storedStates_append_st _ r0 "bob" _ (by simp only [append_len, setupTrace_r0_len, tr3Clean_len]; omega)]
  repeat rw [storedStates_append_non _ r0 _ rfl (by simp -failIfUnchanged only [append_len, setupTrace_r0_len, tr3Clean_len]; omega)]
  rw [storedStates_tr3Clean_eq]; rfl

theorem storedStates_tr5Clean_eq (cl1 cl2 : Nat) :
    storedStates r0 (tr5Clean cl1 cl2) =
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean cl1⟩, ⟨"alice", stA2Clean cl1 cl2⟩,
       ⟨"bob", stB3Clean cl1 cl2⟩, ⟨"bob", stB4Clean cl1 cl2⟩] := by
  unfold tr5Clean; dsimp only
  rw [storedStates_append_st _ r0 "bob" _ (by simp only [append_len, setupTrace_r0_len, tr4Clean_len]; omega)]
  repeat rw [storedStates_append_non _ r0 _ rfl (by simp -failIfUnchanged only [append_len, setupTrace_r0_len, tr4Clean_len]; omega)]
  rw [storedStates_tr4Clean_eq]; rfl

theorem availableStates_tr4Clean_mem (cl1 cl2 : Nat) :
    ∀ st ∈ availableStates r0 (tr4Clean cl1 cl2),
      st = stA0Clean ∨ st = stA1Clean cl1 ∨ st = stA2Clean cl1 cl2 ∨
      st = stB3Clean cl1 cl2 ∨ st = stB4Clean cl1 cl2 := by
  intro st hmem; unfold availableStates at hmem; rw [storedStates_tr4Clean_eq] at hmem
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))]

theorem availableStates_tr5Clean_mem (cl1 cl2 : Nat) :
    ∀ st ∈ availableStates r0 (tr5Clean cl1 cl2),
      st = stA0Clean ∨ st = stA1Clean cl1 ∨ st = stA2Clean cl1 cl2 ∨
      st = stB3Clean cl1 cl2 ∨ st = stB4Clean cl1 cl2 := by
  intro st hmem; unfold availableStates at hmem; rw [storedStates_tr5Clean_eq] at hmem
  simpa only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hmem

private def SkippedKeyOk (ev : DY.Libsignal.TripleRatchet.TREvent) : Prop :=
  ∀ s pk n seed rIdx srcIdx, ev = .SkippedKeyStored s pk n seed rIdx srcIdx →
    pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
    seed = (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2

theorem skippedKeyStored_tr4Clean_only (cl1 cl2 : Nat) :
    ∀ i, i < (tr4Clean cl1 cl2).length → ∀ s pk n seed rIdx srcIdx,
      (tr4Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2 := by
  have hall : ∀ i < (tr4Clean cl1 cl2).length, ∀ ev,
      (tr4Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev →
      SkippedKeyOk ev := by
    unfold tr4Clean; dsimp only
    refine all_trEv_pred_append_non _ rfl (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
      (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
        (all_trEv_pred_append_ev _
          (fun _ _ _ _ _ _ h => by injection h with _ h1 h2 h3; exact ⟨h1.symm, h2.symm, h3.symm⟩)
          (all_trEv_pred_append_non _ rfl
            (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
              (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
                (all_trEv_pred_append_non _ rfl (all_trEv_pred_append_non _ rfl
                  (all_trEv_pred_append_non _ rfl
                    (all_trEv_pred_tr3Clean cl1 cl2
                      (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
                      (fun _ _ _ _ _ _ _ _ _ _ _ h => nomatch h)
                      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h)))))))))))
  exact fun i hi s pk n seed rIdx srcIdx hev => hall i hi _ hev s pk n seed rIdx srcIdx rfl

theorem skippedKeyStored_tr5Clean_only (cl1 cl2 : Nat) :
    ∀ i, i < (tr5Clean cl1 cl2).length → ∀ s pk n seed rIdx srcIdx,
      (tr5Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2 := by
  have hall : ∀ i < (tr5Clean cl1 cl2).length, ∀ ev,
      (tr5Clean cl1 cl2).getEventAt DY.Libsignal.TripleRatchet.TREvent i = some ev →
      SkippedKeyOk ev := by
    unfold tr5Clean; dsimp only
    refine all_trEv_pred_append_non _ rfl (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
      (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
        (all_trEv_pred_append_ev _ (fun _ _ _ _ _ _ h => nomatch h)
          (all_trEv_pred_append_non _ rfl fun i hi ev hev s pk n seed rIdx srcIdx heq =>
            skippedKeyStored_tr4Clean_only cl1 cl2 i hi s pk n seed rIdx srcIdx (heq ▸ hev)))))
  exact fun i hi s pk n seed rIdx srcIdx hev => hall i hi _ hev s pk n seed rIdx srcIdx rfl

theorem proj_inj_netE (m : DY.Bytes) :
    (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.NetE m) : ExecTrace.Entry) :
      Option DY.Network.ExecEntryT) = some ⟨m⟩ := rfl

end Step2Part2D

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
