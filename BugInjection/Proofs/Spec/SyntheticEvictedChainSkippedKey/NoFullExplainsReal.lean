/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeStepInv
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeRealRand
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeRealStep
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec

/-!
# Real-Primitive Full-Trace Explanation Refutation

Proves `not_explains_full_real` and `knownBaseKeyOn_call24_real` for `EvictedChainSkippedKeyCli`
under `evictedCompFitsReal`. After Call 3 (`bobStart`) and five ping-pong DH-ratchet rounds (Calls
`4..23`), `pk_A0` (`idx = 4`) has been evicted from Bob's 5-element `recv` list and Bob's active
`dhs` is the fresh draw `randTerm L 32` at Call 23 (`L = T.length`). At Call 24, `.bobStart`
violates `PathFaithfulAt` (`KnownBaseKeyOn`), `.messageDecryptSkipped` fails `findRecvChain`, and
`.messageDecrypt` requires `w.msg.ciphertext` on `tr₂₄` (`NetRandAt interp S g T tr₂₄`) to decrypt
under a key derived from `randTerm L 32`, yielding the timestamp contradiction `L < L`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NoFullExplainsReal

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Traceful)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.TripleRatchet (createChain kdfCk consumeMessageKey)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry PreKeyFields parsePreKeyWire
   gamma randTerm setupTrace runSteps runTrace StepsWF KnownBaseKeyOn ReadsFaithfully Explains)
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit (decryptStep_unpack)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (cliTrace ev trace_eq_evs ev_not_rejected ev_bob_recv
   tryFrom_of_parsePreKeyWire ev24_preKey_fields)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
  (runSteps_le noNewBobState_runSteps_network bobDoneBaseKeys_mono
   preCond_messageDecrypt preCond_messageDecryptSkipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeStepInv
  (not_decryptSkipped_of_find_none decrypt_ratchet_inv)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealRand
  (netRandAt_runSteps_network not_symDec_ratchet_dhs_fresh)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealStep
  (noNewBobState_preserves_active_real bobActiveReal_pin_state
   findRecvChain_none_of_not_mem_real matchesEventsAt_run_peel_real prefix_24_real)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

private abbrev evs24 : List DY.Libsignal.HwEvents.CliEvent :=
  [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4), .run (ev 5),
   .run (ev 6), .run (ev 7), .run (ev 8), .run (ev 9), .run (ev 10), .run (ev 11),
   .run (ev 12), .run (ev 13), .run (ev 14), .run (ev 15), .run (ev 16), .run (ev 17),
   .run (ev 18), .run (ev 19), .run (ev 20), .run (ev 21), .run (ev 22), .run (ev 23)]

theorem knownBaseKeyOn_call24_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (hfit : Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal.evictedCompFitsReal
      (interp, W) r)
    (hex24 : Explains interp r S g ss vis
        (Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace.take 24))
    (p : PreKeyFields) (hp : parsePreKeyWire (ev 24).input = some p) :
    KnownBaseKeyOn interp S g (runTrace r ss) p := by
  have hm0 := hex24.2.2.2
  rw [show cliTrace.take 24 = evs24 ++ [] by rw [trace_eq_evs]; rfl] at hm0
  obtain ⟨_, _, tr₂₃_post, ss₂₄, _, hinv, _, _, _, hrun_eq, _⟩ :=
    prefix_24_real hfit.2.1 hex24.2.2.1.2.1 hex24.2.2.1.2.2.1 hm0
  obtain ⟨ek, hek, hek_eq⟩ := hinv.2.2
  obtain ⟨_, p₂₄, hp₂₄, hp_bk, _, _, _⟩ := ev24_preKey_fields
  rw [hp] at hp₂₄; injection hp₂₄ with hp_eq; subst hp_eq
  refine ⟨ek, ?_, hp_bk.trans hek_eq.symm⟩
  change ek ∈ DY.Libsignal.Composed.Refinement.bobDoneBaseKeys (runSteps ss (setupTrace r))
  rw [hrun_eq]; exact bobDoneBaseKeys_mono (runSteps_le ss₂₄ tr₂₃_post) hek

theorem not_explains_full_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (hfit : Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal.evictedCompFitsReal
      (interp, W) r)
    (_hSpqr : DY.Libsignal.Composed.Refinement.Cli.RealSpqrMatch S) :
    ¬ Explains interp r S g ss vis
        Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace := by
  intro hex
  have hm0 : DY.Libsignal.Composed.Refinement.MatchesEventsAt interp r S g none
      (setupTrace r) ss cliTrace vis := hex.2.2.2
  rw [show cliTrace = evs24 ++ [.run (ev 24)] by rw [trace_eq_evs]; rfl] at hm0
  obtain ⟨T, _, tr₂₃_post, ss₂₄, _, hinv₂₃, hnet_rand₂₃, hreach₂₃, hwf₂₄, _, hm₂₄⟩ :=
    prefix_24_real hfit.2.1 hex.2.2.1.2.1 hex.2.2.1.2.2.1 hm0
  obtain ⟨pre₂₄, s₂₄, _, _, _, hnet₂₄, hwf_pre₂₄, _, hpre, _, _, _, hrm, _⟩ :=
    matchesEventsAt_run_peel_real (ev_not_rejected 24 (by decide)) hreach₂₃ hwf₂₄ hm₂₄
  set tr₂₄ := runSteps pre₂₄ tr₂₃_post
  have hinv :=
    noNewBobState_preserves_active_real (noNewBobState_runSteps_network pre₂₄ tr₂₃_post hnet₂₄) hinv₂₃
  have hnet_rand₂₄ := netRandAt_runSteps_network pre₂₄ hnet_rand₂₃ hwf_pre₂₄ hnet₂₄
  obtain ⟨hbob, _, hcmd⟩ := ev_bob_recv 24 (by decide)
  obtain ⟨hwrap, p₂₄, hp₂₄, hp_bk, hp_rk, hp_cnt, _⟩ := ev24_preKey_fields
  have htry := tryFrom_of_parsePreKeyWire hp₂₄
  have hnotMem4 : (⟨4, by decide⟩ : Fin 16) ∉
      ([⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] :
        List (Fin 16)) := by decide
  obtain ⟨_, hparty, hfits, _, hok, _, hvis_eq, inp, _, _, hv_split, _, _, _, hrf, hpf⟩ := hrm
  rw [hbob] at hparty; rw [hcmd] at hfits
  cases s₂₄ with
  | bobStart b a kh regA mh pqIdx spqr =>
    obtain ⟨ek, hek, hek_eq⟩ := hinv.2.2
    exact hpf p₂₄ hp₂₄ ⟨ek, hek, hek_eq.trans hp_bk.symm⟩
  | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    obtain ⟨st, msg, t, hst, hmsg_run, _, hparse, hinp⟩ :=
      decryptStep_unpack (.inr ⟨sk, rfl⟩) hok hv_split (hwrap ▸ hvis_eq)
    obtain ⟨_, hrecv_map, _⟩ := bobActiveReal_pin_state hinv hst (preCond_messageDecryptSkipped hpre)
    rw [hinp] at hrf; dsimp only [ReadsFaithfully] at hrf
    have hrk4 : gamma interp S g msg.ratchetKey = evictedPubOfIdx ⟨4, by decide⟩ :=
      (((hrf p₂₄ hp₂₄).2.2.2 msg hparse).2.2.2 p₂₄.inner htry).2.1.trans hp_rk
    rw [not_decryptSkipped_of_find_none hst hmsg_run
      (findRecvChain_none_of_not_mem_real hrecv_map hrk4 hnotMem4)] at hok
    cases hok
  | messageDecrypt me stateIdx msgIdx pq spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    obtain ⟨st, msg, t₀, hst, hmsg_run, _, hparse₀, hinp⟩ :=
      decryptStep_unpack (.inl rfl) hok hv_split (hwrap ▸ hvis_eq)
    obtain ⟨_, hrecv_map, hdhs_opt⟩ := bobActiveReal_pin_state hinv hst (preCond_messageDecrypt hpre)
    rw [hinp] at hrf; dsimp only [ReadsFaithfully] at hrf
    have hinner := (((hrf p₂₄ hp₂₄).2.2.2 msg hparse₀).2.2.2 p₂₄.inner htry)
    have hfind := findRecvChain_none_of_not_mem_real hrecv_map (hinner.2.1.trans hp_rk) hnotMem4
    obtain ⟨w, hw_msg⟩ := decrypt_ratchet_inv hok hst hmsg_run hfind
    have hcnt0 : w.msg.counter.toNat = 0 := hw_msg ▸ hinner.2.2.2.1.trans hp_cnt
    have hseed_eq : w.seed =
        (kdfCk (createChain st.rk w.msg.ratchetKey (randTerm T.length 32)).2).2 := by
      have hc := w.hcons; unfold consumeMessageKey trDhRatchetState at hc; dsimp only at hc
      split at hc; · cases hc
      split at hc; · cases hc
      split at hc; · cases hc
      rw [hcnt0, hdhs_opt _ rfl] at hc; injection hc with hpair
      exact (congrArg Prod.fst hpair).symm
    exact not_symDec_ratchet_dhs_fresh rfl hnet_rand₂₄ w.hmsg w.hparse hseed_eq w.hdec
  | _ => cases hfits

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
