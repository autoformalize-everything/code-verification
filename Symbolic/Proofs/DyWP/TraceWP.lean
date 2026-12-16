/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.DyWP.Init -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepPQ -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.StoredRk -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.SendWire.RecvSimV3SendPure
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRPq
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStampInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBob

/-!
# DyLean Trace Weakest-Precondition Algebra & `Step ↔ Move` Universal Lifters (`DyWP.TraceWP`)

Provides core symbolic trace-progression machinery shared across all `Keygen` CLI slots:
1. `@[dylean_trace_simps]` rules for `ExecTrace` append, length, `at?`, `runSteps`, and `Traceful`.
2. Universal `Step ↔ Move` reduction (`stepToMove?`, `step_next_eq_move_next`,
   `invertDH_next_eq_self_or_sendMessage`, `invertKEM_next_eq_self_or_sendMessage`) and generic
   append/setup/step lifters backed by `DyWP.CompStepWP`.
3. Lifted `Swarm.CREF` invariants on `runTraceN ks ss`: `SkippedKeySrcLt`, `TraceOkRK`, `TraceOkR`,
   `TraceIkOk`, `SpqrInitA2BKdf`, `SpqrInitDirOK`, `AliceKemLen32`, `ptEntry_mem_vis_is_randTerm32`,
   `spqrEmptyMsg_false_of_honest_trunc8`, `rfs_RF`, `serIkRand32Ok`, `SpineRkK`, and `HonestSkelUniq`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.TraceWP

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  Ghost Move OpaqueSymbolSemantics ProtocolSetup Step StepsWF VisEntry gamma' isAliceDone
  mem_stepView_cases newRandoms randTerm runSteps stepView
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliEventKg GhostWFKeygen KeygenSetup MatchesEventsAtKeygen MatchesEventsKeygen RunMatchesKeygen
  availableStatesKeygen genPrekeyPairs plaintextTermsKg runTraceN setupActN setupTraceN storedStatesN
)
open DY.Libsignal.PQXDH (PQXDHEvent bobHandshake errToOption genOneTimePrekey genPQPrekey
  genSignedPrekey pqxdhIkm pqxdhKdf pqxdhLabel registerIdentity)
open DY.Libsignal.TripleRatchet (
  RecvChain SessionInfo TREvent TRSignalMsg TRState hmac kdfCk lit litByte trHonestWireMsg trMsgKeys
)
open Symbolic.Proofs.DyWP.CompStepWP (
  preserves_genOneTimePrekey preserves_genPQPrekey preserves_genSignedPrekey
  preserves_registerCorruptIdentity preserves_registerIdentity
)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec MoveHooks TracefulAt)
open Symbolic.Proofs.Keygen.SlotEnv (
  AppendsOnlyEnv TrStE appendsOnlyEnv_of_all_invisible appendsOnlyEnv_of_envMatchesKeygen
  at?_eq_of_le_lt at?_stE_eq_of_appendsOnlyEnv lt_length_of_at?_some runSteps_append runSteps_le
  stepIn_next stepIn_ok step_le_next stepsWF_append_iff
)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (
  kemDecap_eq_some_iff kemEncap_snd_inj kemRejKey_inj kemRejKey_ne_kemEncap_snd pqxdhIkm_inj
  pqxdhKdf_rk_inj view_concat_kemEncap_snd view_concat_kemRejKey
)
open Symbolic.Swarm.COMPOSED.CompTrace (
  CEvE NetE PQEvE PQStE Preserves RndE TREvE TRStE eventLoggedAt_append_same getLocalState_tr_fst
  mkRand run_bind_snd
)
open Symbolic.Swarm.CREF (traceStatesP_rk_move_next)
open Symbolic.Swarm.CREF.CliPure.RpkCli.Skr (skippedKeySrcLt_move_next)
open Symbolic.Swarm.CREF.CliPure.TR (SkippedKeySrcLt traceStatesP_kdf_move_next)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (SpqrInitDirOK traceStatesP_dir_move_next)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (SpqrInitA2BKdf)
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure (
  rIdx_eq_two_of_provB spb_compSessionAt_resp_ikm_dh_eq spineRkK_chainKeyAt spineRkK_of_chainKeyAt
)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure (NoAliceDoneFrom noAliceDone_nonAlice)
open Symbolic.Swarm.CREF.TR (
  rfs_RF rfs_RF_bobStart trRecvFreshAllAt_decryptSkipped_next trRecvFreshAllAt_decrypt_next
  trRecvFreshAllAt_encryptAbort_next trRecvFreshAllAt_encrypt_next
)
open Symbolic.Swarm.CREF.TR.FreshSigma (at?_eq_some_of_getLocalState_some)
open Symbolic.Swarm.CREF.TR.G1 (
  TRStateStoredAt concat_injective concat_ne_kdfExtract kdfExtract_injective
  kdfExtract_shape_eq_inv_c lit_whisperRatchet_ne_whisperMessageKeys literal_ne_concat
  literal_ne_kdfExtract literal_ne_trWireMsg parseTrSignalMsg_unpack_c
  pqxdhLabel_ne_whisperMessageKeys shape_literalToBytes
)
open Symbolic.Swarm.CREF.TR.G1.Ik (
  TraceIkOk TracefulIk traceIkOk_move_next traceIkOk_nil tracefulIk_genOneTimePrekey
  tracefulIk_genPQPrekey tracefulIk_genSignedPrekey tracefulIk_registerIdentity tracefulIk_run_snd
)
open Symbolic.Swarm.CREF.TR.G1.Spine (
  AliceKemLen32 Good LoggedIkmRk SpStateRkK SpineRkK TraceOkR TraceOkRK TracefulF TracefulFK
  attackerKnows_x25519Key memo_mem_of_kdfExtract_left memo_mem_of_kdfExtract_right
  spStateRkK_of_mem_availableStates spineRkK_of_recvSeed spineRkK_recvChainFor
  traceOkRK_move_next traceOkRK_nil traceOkR_move_next traceOkR_nil
  tracefulFK_genOneTimePrekey tracefulFK_genPQPrekey tracefulFK_genSignedPrekey
  tracefulFK_registerIdentity tracefulFK_run_snd tracefulF_genOneTimePrekey
  tracefulF_genPQPrekey tracefulF_genSignedPrekey tracefulF_registerIdentity tracefulF_run_snd
)
open Symbolic.Swarm.CREF.TR.RecvDecStep (shape_concat_tr shape_kdfExtract_tr shape_trWireMsg_tr)
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (TraceStatesP traceStatesP_at?_st traceStatesP_of_at?)

/-! ## 1. Core `ExecTrace` & `Traceful` `@[dylean_trace_simps]` Algebra -/

@[dylean_trace_simps]
theorem append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

@[dylean_trace_simps]
theorem at?_append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e :=
  DY.Trace.at?_append tr e

theorem at?_append_of_lt {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (e : F) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E) = (tr.at? i : Option E) :=
  Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt tr e hi

theorem at?_append_non_entry {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (e : F)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = none)
    (i : Nat) :
    ((tr.append e).at? i : Option E) = (tr.at? i : Option E) :=
  Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry tr e hnone i

theorem at?_mono_of_le {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace}
    (hle : t ≤ T) {i : Nat} (hi : i < t.length) :
    (T.at? i : Option E) = (t.at? i : Option E) :=
  at?_eq_of_le_lt hle hi

@[dylean_trace_simps]
theorem run_bind_pure_snd {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => Pure.pure ()).run tr).2.val = (x.run tr).2.val := by
  rw [run_bind_snd]
  cases (x.run tr).1 <;> simp [DY.Traceful.run_pure]

@[dylean_trace_simps]
theorem runSteps_append_eq (l₁ l₂ : List Step) (tr : ExecTrace) :
    runSteps (l₁ ++ l₂) tr = runSteps l₂ (runSteps l₁ tr) :=
  runSteps_append l₁ l₂ tr

theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr →
    (runSteps ss tr).Reachable reachability
  | [], _, htr, _ => htr
  | s :: ss, _, htr, ⟨hpre, _, hrest⟩ =>
    runSteps_reachable ss (DY.Trace.Reachable.Step s.toInput hpre htr) hrest

private theorem invert_prefix_snd {α : Type} (p : ExecTrace → Bool) (h : Nat)
    (f : DY.Bytes → Traceful α) (tr : ExecTrace)
    (hf : ∀ pk, ((f pk).run tr).2.val = tr ∨
      ∃ sk, ((f pk).run tr).2.val = ((DY.Network.sendMessage sk).run tr).2.val) :
    ((do DY.Libsignal.TripleRatchet.guardTrace p; let pk ← DY.Network.receiveMessage h; f pk).run
      tr).2.val = tr ∨
    ∃ sk, ((do DY.Libsignal.TripleRatchet.guardTrace p; let pk ← DY.Network.receiveMessage h; f pk).run
      tr).2.val = ((DY.Network.sendMessage sk).run tr).2.val := by
  have hgd : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
    unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
  have hrcv : ((DY.Network.receiveMessage h).run tr).2.val = tr :=
    Preserves.receiveMessage (Inv := (· = tr)) h tr rfl
  rw [run_bind_snd]
  cases ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 with
  | none => exact Or.inl hgd
  | some _ =>
    dsimp only; rw [hgd, run_bind_snd]
    cases ((DY.Network.receiveMessage h).run tr).1 with
    | none => exact Or.inl hrcv
    | some pk => dsimp only; rw [hrcv]; exact hf pk

theorem invertDH_next_eq_self_or_sendMessage (h : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.invertDH h).run tr).2.val = tr ∨
    ∃ sk, ((DY.Libsignal.PQXDH.invertDH h).run tr).2.val =
      ((DY.Network.sendMessage sk).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.invertDH
  exact invert_prefix_snd _ h _ tr fun pk => by
    cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
    | none => exact Or.inl (by rw [DY.Traceful.run_failure])
    | some sk => exact Or.inr ⟨sk, rfl⟩

theorem invertKEM_next_eq_self_or_sendMessage (h : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.invertKEM h).run tr).2.val = tr ∨
    ∃ sk, ((DY.Libsignal.PQXDH.invertKEM h).run tr).2.val =
      ((DY.Network.sendMessage sk).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.invertKEM
  exact invert_prefix_snd _ h _ tr fun pk => by
    rw [run_bind_snd]
    have hlift : ((liftM (DY.PQKem.invertKemPublicKey pk) : Traceful DY.Bytes).run tr).2.val = tr := by
      dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
      rw [DY.Traceful.run_mk]
    cases ((liftM (DY.PQKem.invertKemPublicKey pk) : Traceful DY.Bytes).run tr).1 with
    | none => exact Or.inl hlift
    | some sk => exact Or.inr ⟨sk, by dsimp only; rw [hlift]⟩

/-! ## 2. `dummySetupOfKg`, Append-Driven Setup/Step Lifters, & `availableStatesKeygen` -/

@[expose] def dummySetupOfKg (ks : KeygenSetup) : ProtocolSetup :=
  ⟨ks.alice, ks.bob, false, 0#32, 0#32, 1#32, 1#32, 1#32, [], fun _ _ => [], fun _ => []⟩

private theorem setupTrace_dummy_le_setupTraceN (ks : KeygenSetup) :
    DY.Libsignal.Composed.Refinement.setupTrace (dummySetupOfKg ks) ≤ setupTraceN ks := by
  have hstep : ∀ {α β γ : Type} (x : Traceful α) (f : α → Traceful β) (g : α → Traceful γ) (tr : ExecTrace),
      (∀ a, ((f a).run (x.run tr).2.val).2.val ≤ ((g a).run (x.run tr).2.val).2.val) →
      ((x >>= f).run tr).2.val ≤ ((x >>= g).run tr).2.val := fun x f g tr hfg => by
    rw [run_bind_snd, run_bind_snd]; cases (x.run tr).1 with | none => exact DY.Trace.le_refl _ | some a => exact hfg a
  unfold DY.Libsignal.Composed.Refinement.setupTrace DY.Libsignal.Composed.Refinement.setupAct
    setupTraceN setupActN dummySetupOfKg; dsimp only
  refine hstep (registerIdentity ks.alice) _ _ _ fun idA =>
    hstep (registerIdentity ks.bob) _ _ _ fun idB =>
    hstep (genSignedPrekey ks.bob idB) _ _ _ fun _ =>
    hstep (genPQPrekey ks.bob idB) _ _ _ fun _ => ?_
  change ((pure () : Traceful Unit).run _).2.val ≤ _
  rw [DY.Traceful.run_pure]; exact ((_ : Traceful Unit).run _).2.property

private theorem mem_availableStates_dummy_of_kg {ks : KeygenSetup} {tr : ExecTrace} {st : TRState}
    (hst : st ∈ availableStatesKeygen ks tr) :
    st ∈ DY.Libsignal.Composed.Refinement.availableStates (dummySetupOfKg ks) tr := by
  have hlen := DY.Trace.length_le _ _ (setupTrace_dummy_le_setupTraceN ks)
  unfold availableStatesKeygen storedStatesN DY.Libsignal.Composed.Refinement.newIndices at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, hj, hget⟩ := List.mem_filterMap.mp hls; rw [List.mem_range'_1] at hj
  exact List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr ⟨j, by unfold DY.Libsignal.Composed.Refinement.newIndices; rw [List.mem_range'_1]; omega, hget⟩, rfl⟩

private theorem preserves_setupActN_le {T : ExecTrace} {P : ExecTrace → Prop}
    (hreg : ∀ p tr, ((registerIdentity p).run tr).2.val ≤ T → P tr → P ((registerIdentity p).run tr).2.val)
    (hspk : ∀ b i tr, ((genSignedPrekey b i).run tr).2.val ≤ T → P tr → P ((genSignedPrekey b i).run tr).2.val)
    (hpq : ∀ b i tr, ((genPQPrekey b i).run tr).2.val ≤ T → P tr → P ((genPQPrekey b i).run tr).2.val)
    (hopk : ∀ b tr, ((genOneTimePrekey b).run tr).2.val ≤ T → P tr → P ((genOneTimePrekey b).run tr).2.val)
    (ks : KeygenSetup) {tr : ExecTrace}
    (hT : ((setupActN ks.alice ks.bob ks.nA ks.nB).run tr).2.val ≤ T) (h0 : P tr) :
    P ((setupActN ks.alice ks.bob ks.nA ks.nB).run tr).2.val := by
  have hbind : ∀ {α β : Type} (x : Traceful α) (f : α → Traceful β) (t : ExecTrace),
      ((x >>= f).run t).2.val ≤ T → P t →
      ((x.run t).2.val ≤ T → P t → P (x.run t).2.val) →
      (∀ a, ((f a).run (x.run t).2.val).2.val ≤ T → P (x.run t).2.val → P ((f a).run (x.run t).2.val).2.val) →
      P ((x >>= f).run t).2.val := fun x f t hle ht hx hf => by
    rw [run_bind_snd] at hle ⊢
    cases h : (x.run t).1 with
    | none => rw [h] at hle; exact hx hle ht
    | some a =>
      rw [h] at hle; exact hf a hle (hx (DY.Trace.le_trans _ _ _ ((f a).run (x.run t).2.val).2.property hle) ht)
  have hpairs : ∀ (p : Participant) (idH n : Nat) (t : ExecTrace),
      ((genPrekeyPairs p idH n).run t).2.val ≤ T → P t → P ((genPrekeyPairs p idH n).run t).2.val := by
    intro p idH n; induction n with
    | zero => intro t _ ht; unfold genPrekeyPairs; rw [DY.Traceful.run_pure]; exact ht
    | succ _ ih =>
      intro t hle ht; unfold genPrekeyPairs at hle ⊢
      exact hbind _ _ t hle ht (ih t) fun _ h1 p1 =>
        hbind _ _ _ h1 p1 (hopk p _) fun _ h2 p2 =>
          hbind _ _ _ h2 p2 (hpq p idH _) fun _ _ p3 => by rw [DY.Traceful.run_pure]; exact p3
  unfold setupActN at hT ⊢
  exact hbind _ _ tr hT h0 (hreg ks.alice _) fun idA h1 p1 =>
    hbind _ _ _ h1 p1 (hreg ks.bob _) fun idB h2 p2 =>
      hbind _ _ _ h2 p2 (hspk ks.bob idB _) fun _ h3 p3 =>
        hbind _ _ _ h3 p3 (hpq ks.bob idB _) fun _ h4 p4 =>
          hbind _ _ _ h4 p4 (hpairs ks.bob idB ks.nB _) fun _ h5 p5 =>
            hbind _ _ _ h5 p5 (hspk ks.alice idA _) fun _ h6 p6 =>
              hbind _ _ _ h6 p6 (hpq ks.alice idA _) fun _ h7 p7 => hpairs ks.alice idA ks.nA _ h7 p7

private theorem preserves_setup4_of_appends {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, (∀ p ik vk, ev ≠ .IdentityRegistered p ik vk false) →
      (∀ a b ikA ikB spk pqpk opk ek ct keys, ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys) →
      Inv tr → Inv (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st))) :
    (∀ p tr, Inv tr → Inv ((registerIdentity p).run tr).2.val) ∧
    (∀ b i tr, Inv tr → Inv ((genSignedPrekey b i).run tr).2.val) ∧
    (∀ b i tr, Inv tr → Inv ((genPQPrekey b i).run tr).2.val) ∧
    (∀ b tr, Inv tr → Inv ((genOneTimePrekey b).run tr).2.val) :=
  let hq {t ev} (h1 : ∀ p ik vk, ev ≠ .IdentityRegistered p ik vk false := by rintro _ _ _ ⟨⟩)
      (h2 : ∀ a b ikA ikB spk pqpk opk ek ct keys, ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys := by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩) :=
    hpqEv t ev h1 h2
  ⟨fun p => preserves_registerIdentity hnet hrnd (fun _ _ _ _ => hq) (fun t q _ => hpqSt t q _) p,
   fun b i => preserves_genSignedPrekey hnet hrnd (fun _ _ _ => hq) (fun t q _ => hpqSt t q _) b i,
   fun b i => preserves_genPQPrekey hnet hrnd (fun _ _ _ => hq) (fun t q _ => hpqSt t q _) b i,
   fun b => preserves_genOneTimePrekey hnet hrnd (fun _ _ _ => hq) (fun t q _ => hpqSt t q _) b⟩

private theorem preserves_setupActN_of_appends {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, (∀ p ik vk, ev ≠ .IdentityRegistered p ik vk false) →
      (∀ a b ikA ikB spk pqpk opk ek ct keys, ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys) →
      Inv tr → Inv (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st)))
    (ks : KeygenSetup) (h0 : Inv DY.Trace.nil) : Inv (setupTraceN ks) :=
  let ⟨h1, h2, h3, h4⟩ := preserves_setup4_of_appends hnet hrnd hpqEv hpqSt
  preserves_setupActN_le (T := setupTraceN ks) (fun p tr _ => h1 p tr) (fun b i tr _ => h2 b i tr)
    (fun b i tr _ => h3 b i tr) (fun b tr _ => h4 b tr) ks (DY.Trace.le_refl _) h0

private theorem traceStatesP_append_nonTR {P : TRState → Prop} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TrStE) = none)
    (h : TraceStatesP P tr) : TraceStatesP P (tr.append e) :=
  traceStatesP_of_at? fun i _ hat =>
    traceStatesP_at?_st h (by rwa [at?_append_non_entry tr e hnone i] at hat)

theorem traceStatesP_setupTraceN {P : TRState → Prop} (ks : KeygenSetup) :
    TraceStatesP P (setupTraceN ks) :=
  preserves_setupActN_of_appends (fun _ _ => traceStatesP_append_nonTR rfl)
    (fun _ _ => traceStatesP_append_nonTR rfl) (fun _ _ _ _ => traceStatesP_append_nonTR rfl)
    (fun _ _ _ => traceStatesP_append_nonTR rfl) ks
    (traceStatesP_of_at? fun _ _ hat => by
      have := lt_length_of_at?_some hat; rw [DY.Trace.length_eq_1] at this; omega)

theorem noTRStored_setupTraceN (ks : KeygenSetup) (p : Participant) (st : TRState) (i : Nat) :
    ((setupTraceN ks).at? i : Option TrStE) ≠ some ⟨⟨p, st⟩⟩ := fun hat =>
  traceStatesP_at?_st (traceStatesP_setupTraceN (P := fun _ => False) ks) hat

theorem mem_availableStatesKeygen_of_trStateStoredAt (ks : KeygenSetup) (ss : List Step)
    {p : Participant} {st : TRState} {i : Nat}
    (hat : ((runTraceN ks ss).at? i : Option TrStE) = some ⟨⟨p, st⟩⟩) :
    st ∈ availableStatesKeygen ks (runTraceN ks ss) := by
  have hlt : i < (runTraceN ks ss).length := lt_length_of_at?_some hat
  have hge : (setupTraceN ks).length ≤ i := by
    by_contra hlt0
    have hle : setupTraceN ks ≤ runTraceN ks ss := runSteps_le ss (setupTraceN ks)
    rw [at?_mono_of_le hle (Nat.lt_of_not_ge hlt0)] at hat
    exact noTRStored_setupTraceN ks p st i hat
  unfold availableStatesKeygen storedStatesN DY.Libsignal.Composed.Refinement.newIndices
  refine List.mem_map.mpr ⟨⟨p, st⟩, List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, rfl⟩
  · rw [List.mem_range'_1]; omega
  · unfold DY.ExecTrace.getLocalStateAt; rw [hat]; rfl

theorem mem_availableStatesKeygen_of_getLocalState {ks : KeygenSetup} {ss : List Step}
    {p : Participant} {i : Nat} {st : TRState}
    (hget : ((DY.PersistentLocalState.getLocalState p i : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    st ∈ availableStatesKeygen ks (runTraceN ks ss) :=
  mem_availableStatesKeygen_of_trStateStoredAt ks ss (at?_eq_some_of_getLocalState_some hget)

/-! ## 3. Universal `Step ↔ Move` Bridge -/

/-- Maps every non-setup, non-corrupt, non-invert `Step` to the `Move` with identical `next`. -/
@[expose] def stepToMove? : Step → Option Move
  | .network msg => some (.attackerSend msg)
  | .aliceStart a b idIdx regB bh => some (.aliceStart a b idIdx regB bh 0)
  | .bobStart b a kh regA mh pqIdx spqrIdx => some (.bobStart b a kh regA mh pqIdx spqrIdx 0)
  | .messageEncrypt me stIdx cLen pqIdx => some (.encrypt me stIdx cLen pqIdx none)
  | .messageEncryptAbort me stIdx => some (.encryptAbort me stIdx)
  | .messageDecrypt me stIdx msgIdx pqIdx spqrIdx =>
      some (.decrypt me stIdx msgIdx pqIdx spqrIdx false)
  | .messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx =>
      some (.decryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx false)
  | .exposeKey me stIdx k => some (.exposeKey me stIdx k)
  | .exposeSpqr me stIdx => some (.exposeSpqr me stIdx)
  | .exposeSkipped skIdx => some (.exposeSkipped skIdx)
  | .compromiseIK p stIdx => some (.compromiseIK p stIdx)
  | .compromiseSPK b stIdx => some (.compromiseSPK b stIdx)
  | .compromisePQSPK b stIdx => some (.compromisePQSPK b stIdx)
  | .compromiseOPK b stIdx => some (.compromiseOPK b stIdx)
  | .breakDH => some .brkDH
  | .breakKEM => some .brkKEM
  | _ => none

theorem step_next_eq_move_next {s : Step} {m : Move} (hm : stepToMove? s = some m)
    (tr : ExecTrace) : s.next tr = m.next tr := by
  cases s <;> simp only [stepToMove?, Option.some.injEq, reduceCtorEq] at hm
  all_goals
    subst hm; unfold Step.next Step.toInput Move.next Move.act
    first
    | exact (stepIn_next _ _ tr).trans (run_bind_pure_snd _ tr).symm
    | exact stepIn_next _ _ tr

theorem step_next_classify (s : Step) (tr : ExecTrace) :
    (∃ m : Move, s.next tr = m.next tr ∧ m.isSetup = false ∧
      (∀ a b i r h sh, s ≠ .aliceStart a b i r h → m ≠ .aliceStart a b i r h sh)) ∨
    s.next tr = tr ∨
    (∃ p, s = .registerIdentity p) ∨ (∃ b i, s = .genSignedPrekey b i) ∨
    (∃ b i, s = .genPQPrekey b i) ∨ (∃ b, s = .genOneTimePrekey b) ∨
    (∃ p i, s = .registerCorruptIdentity p i) := by
  have hinv {tr' : ExecTrace} (hs : s.next tr = tr')
      (h : tr' = tr ∨ ∃ sk, tr' = ((DY.Network.sendMessage sk).run tr).2.val)
      (hnot : ∀ a b i r h sh, s ≠ .aliceStart a b i r h →
        ∀ sk, Move.attackerSend sk ≠ .aliceStart a b i r h sh) :
      (∃ m : Move, s.next tr = m.next tr ∧ m.isSetup = false ∧
        (∀ a b i r h sh, s ≠ .aliceStart a b i r h → m ≠ .aliceStart a b i r h sh)) ∨
      s.next tr = tr :=
    h.elim (fun h0 => .inr (hs.trans h0)) fun ⟨sk, hsend⟩ =>
      .inl ⟨.attackerSend sk, hs.trans (hsend.trans (run_bind_pure_snd _ tr).symm), rfl,
        fun a b i r h sh hne => hnot a b i r h sh hne sk⟩
  cases s with
  | registerIdentity p => exact .inr (.inr (.inl ⟨p, rfl⟩))
  | registerCorruptIdentity p i => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨p, i, rfl⟩)))))
  | genSignedPrekey b i => exact .inr (.inr (.inr (.inl ⟨b, i, rfl⟩)))
  | genPQPrekey b i => exact .inr (.inr (.inr (.inr (.inl ⟨b, i, rfl⟩))))
  | genOneTimePrekey b => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, rfl⟩)))))
  | invertDH h =>
    exact (hinv (stepIn_next DY.Libsignal.PQXDH.invertDH.reachability h tr)
      (invertDH_next_eq_self_or_sendMessage h tr) (by rintro _ _ _ _ _ _ _ _ ⟨⟩)).imp_right .inl
  | invertKEM h =>
    exact (hinv (stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability h tr)
      (invertKEM_next_eq_self_or_sendMessage h tr) (by rintro _ _ _ _ _ _ _ _ ⟨⟩)).imp_right .inl
  | aliceStart a b i r h =>
    exact .inl ⟨.aliceStart a b i r h 0, step_next_eq_move_next rfl tr, rfl,
      fun _ _ _ _ _ _ hne hc => by cases hc; exact hne rfl⟩
  | _ => exact .inl ⟨_, step_next_eq_move_next rfl tr, rfl, by rintro _ _ _ _ _ _ _ ⟨⟩⟩

@[dylean_trace_simps]
theorem step_next_bobStart (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
    (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrIdx : UInt32)
    (tr : ExecTrace) :
    (Step.bobStart b a kh regA mh pqIdx spqrIdx).next tr =
      ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrIdx).run tr).2.val :=
  stepIn_next DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrIdx) tr

private theorem runSteps_lift_le {T : ExecTrace} {P : ExecTrace → Prop}
    (hstep : ∀ (s : Step) (tr : ExecTrace),
      (∀ p i, s ≠ .registerCorruptIdentity p i) → s.next tr ≤ T → P tr → P (s.next tr))
    {ss : List Step} (hnc : ∀ s ∈ ss, ∀ p i, s ≠ .registerCorruptIdentity p i)
    {tr : ExecTrace} (hT : runSteps ss tr ≤ T) (h0 : P tr) : P (runSteps ss tr) := by
  induction ss generalizing tr with
  | nil => exact h0
  | cons s l ih =>
    exact ih (fun x hx => hnc x (List.mem_cons_of_mem _ hx)) hT
      (hstep s tr (hnc s List.mem_cons_self) (DY.Trace.le_trans _ _ _ (runSteps_le l _) hT) h0)

private theorem runTraceN_of_nonCorrupt_le {P : ExecTrace → Prop} {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hnil : P DY.Trace.nil)
    (hmove : ∀ (m : Move) (tr : ExecTrace), m.next tr ≤ runTraceN ks ss → P tr → P (m.next tr))
    (hreg : ∀ p tr, ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val ≤ runTraceN ks ss →
      P tr → P ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val)
    (hspk : ∀ b i tr, ((DY.Libsignal.PQXDH.genSignedPrekey b i).run tr).2.val ≤ runTraceN ks ss →
      P tr → P ((DY.Libsignal.PQXDH.genSignedPrekey b i).run tr).2.val)
    (hpq : ∀ b i tr, ((DY.Libsignal.PQXDH.genPQPrekey b i).run tr).2.val ≤ runTraceN ks ss →
      P tr → P ((DY.Libsignal.PQXDH.genPQPrekey b i).run tr).2.val)
    (hopk : ∀ b tr, ((DY.Libsignal.PQXDH.genOneTimePrekey b).run tr).2.val ≤ runTraceN ks ss →
      P tr → P ((DY.Libsignal.PQXDH.genOneTimePrekey b).run tr).2.val) :
    P (runTraceN ks ss) := by
  refine runSteps_lift_le (fun s tr hnc' hT htr => ?_) hnc (DY.Trace.le_refl _)
    (preserves_setupActN_le hreg hspk hpq hopk ks (runSteps_le ss (setupTraceN ks)) hnil)
  rcases step_next_classify s tr with
    ⟨m, hm, _, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm] at hT ⊢; exact hmove m tr hT htr
  · rw [hself]; exact htr
  · exact hreg p tr hT htr
  · exact hspk b i tr hT htr
  · exact hpq b i tr hT htr
  · exact hopk b tr hT htr
  · exact absurd rfl (hnc' p i)

private theorem runTraceN_of_move_appends {P : ExecTrace → Prop}
    (hnil : P DY.Trace.nil) (hmove : ∀ (m : Move) (tr : ExecTrace), P tr → P (m.next tr))
    (hnet : ∀ tr msg, P tr → P (tr.append (NetE msg)))
    (hrnd : ∀ tr n, P tr → P (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, P tr → P (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, P tr → P (tr.append (PQStE p st)))
    (ks : KeygenSetup) (ss : List Step) : P (runTraceN ks ss) := by
  have ⟨hreg, hspk, hpq, hopk⟩ := preserves_setup4_of_appends hnet hrnd (fun t ev _ _ => hpqEv t ev) hpqSt
  have hstep : ∀ (s : Step) (tr : ExecTrace), P tr → P (s.next tr) := fun s tr htr => by
    rcases step_next_classify s tr with
      ⟨m, hm, _, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
    · rw [hm]; exact hmove m tr htr
    · rw [hself]; exact htr
    · exact hreg p tr htr
    · exact hspk b i tr htr
    · exact hpq b i tr htr
    · exact hopk b tr htr
    · exact preserves_registerCorruptIdentity (fun t _ _ _ => hpqEv t _) (fun t _ _ => hpqEv t _) p i tr htr
  have h0 := preserves_setupActN_of_appends hnet hrnd (fun t ev _ _ => hpqEv t ev) hpqSt ks hnil
  unfold runTraceN; generalize setupTraceN ks = tr at h0 ⊢
  induction ss generalizing tr with
  | nil => exact h0
  | cons x _ ih => exact ih (x.next tr) (hstep x tr h0)

/-! ## 4. Universal Lifters of `Swarm.CREF` Trace Invariants onto `runTraceN ks ss` -/

section KeygenMatches

variable {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
  {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}

theorem envMatches_cls_and_nc {tr : ExecTrace} {s : Step}
    {ev : DY.Libsignal.HwEvents.EnvEvent} {v : List VisEntry}
    (hem : DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v) :
    s.cls = .env ∧ ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx := by
  cases ev with
  | leak _ _ => exact ⟨hem.1, fun _ _ h => by have hlk := hem.2.1; rw [h] at hlk; cases hlk⟩
  | breakDH | breakKEM => rw [hem.1]; exact ⟨rfl, by rintro _ _ ⟨⟩⟩
  | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hem; exact ⟨rfl, by rintro _ _ ⟨⟩⟩
  | registerCorrupt _ _ => exact False.elim hem

theorem noCorruptReg_of_matchesEventsAtKeygen :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx
  | _, _, _, _, _, _, .nil hinv, _, hs, _, _ => fun h => by have := hinv _ hs; rw [h] at this; cases this
  | _, _, _, _, _, _, .clear hrest, s, hs, p, i => noCorruptReg_of_matchesEventsAtKeygen hrest s hs p i
  | _, _, _, _, _, _, .run0 hpre _ hrest, s, hs, p, i =>
    (List.mem_append.mp hs).elim (fun h1 h => by subst h; cases hpre _ h1)
      (fun h2 => noCorruptReg_of_matchesEventsAtKeygen hrest s h2 p i)
  | _, _, _, _, _, _, .run1 hpre hrm hrest, s, hs, p, i =>
    (List.mem_append.mp hs).elim (fun h1 h => by subst h; cases hpre _ h1)
      (fun h2 => (List.mem_cons.mp h2).elim
        (fun h1 h => by subst h1; have := hrm.1; rw [h] at this; cases this)
        (fun h3 => noCorruptReg_of_matchesEventsAtKeygen hrest s h3 p i))
  | _, _, _, _, _, _, .env hpre hem hrest, s, hs, p, i =>
    (List.mem_append.mp hs).elim (fun h1 h => by subst h; cases hpre _ h1)
      (fun h2 => (List.mem_cons.mp h2).elim
        (fun h1 => h1 ▸ (envMatches_cls_and_nc hem).2 p i)
        (fun h3 => noCorruptReg_of_matchesEventsAtKeygen hrest s h3 p i))

end KeygenMatches

private theorem skippedKeySrcLt_append_nonTR {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none)
    (h : SkippedKeySrcLt tr) : SkippedKeySrcLt (tr.append e) := fun s pk n seed rIdx src i hlog => by
  rw [DY.Trace.EventLoggedAt_eq_1, at?_append_non_entry tr e hnone i] at hlog
  exact Nat.lt_of_lt_of_le (h s pk n seed rIdx src i (by rwa [DY.Trace.EventLoggedAt_eq_1]))
    (DY.Trace.length_le _ _ (DY.Trace.append_le tr e))

theorem skippedKeySrcLt_runTraceN (ks : KeygenSetup) (ss : List Step) :
    SkippedKeySrcLt (runTraceN ks ss) :=
  runTraceN_of_move_appends
    (fun _ _ _ _ _ _ _ h => by
      rw [DY.Trace.EventLoggedAt_eq_1] at h
      have := lt_length_of_at?_some h; rw [DY.Trace.length_eq_1] at this; omega)
    (fun m _ => skippedKeySrcLt_move_next m)
    (fun _ _ => skippedKeySrcLt_append_nonTR rfl)
    (fun _ _ => skippedKeySrcLt_append_nonTR rfl)
    (fun _ _ => skippedKeySrcLt_append_nonTR rfl)
    (fun _ _ _ => skippedKeySrcLt_append_nonTR rfl)
    ks ss

/-! ### `TraceOkRK`, `TraceOkR`, `TraceIkOk`, `SpqrInitA2BKdf`, `SpqrInitDirOK` -/

private theorem traceOkRK_runTraceN (ks : KeygenSetup) (ss : List Step)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    TraceOkRK (runTraceN ks ss) (runTraceN ks ss) :=
  have hrun : ∀ {α : Type} {x : Traceful α} {T tr : ExecTrace},
      TracefulFK T 0 (fun _ _ => True) x → (x.run tr).2.val ≤ T → TraceOkRK T tr → TraceOkRK T (x.run tr).2.val :=
    fun hx hT htr => by rw [← run_bind_pure_snd] at hT ⊢; exact tracefulFK_run_snd hx hT htr
  runTraceN_of_nonCorrupt_le hnc (traceOkRK_nil _) (fun _ _ => traceOkRK_move_next)
    (fun p _ => hrun (tracefulFK_registerIdentity p)) (fun b i _ => hrun (tracefulFK_genSignedPrekey b i))
    (fun b i _ => hrun (tracefulFK_genPQPrekey b i)) (fun b _ => hrun (tracefulFK_genOneTimePrekey b))

theorem traceOkR_runTraceN (ks : KeygenSetup) (ss : List Step)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    TraceOkR (runTraceN ks ss) (runTraceN ks ss) :=
  have hrun : ∀ {α : Type} {x : Traceful α} {T tr : ExecTrace},
      TracefulF T 0 (fun _ _ => True) x → (x.run tr).2.val ≤ T → TraceOkR T tr → TraceOkR T (x.run tr).2.val :=
    fun hx hT htr => by rw [← run_bind_pure_snd] at hT ⊢; exact tracefulF_run_snd hx hT htr
  runTraceN_of_nonCorrupt_le hnc (traceOkR_nil _) (fun _ _ => traceOkR_move_next)
    (fun p _ => hrun (tracefulF_registerIdentity p)) (fun b i _ => hrun (tracefulF_genSignedPrekey b i))
    (fun b i _ => hrun (tracefulF_genPQPrekey b i)) (fun b _ => hrun (tracefulF_genOneTimePrekey b))

theorem traceIkOk_runTraceN (ks : KeygenSetup) (ss : List Step)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    TraceIkOk (runTraceN ks ss) :=
  have hrun : ∀ {α : Type} {x : Traceful α} {tr : ExecTrace},
      TracefulIk (fun _ => True) x → TraceIkOk tr → TraceIkOk (x.run tr).2.val :=
    fun hx htr => by rw [← run_bind_pure_snd]; exact tracefulIk_run_snd hx htr
  runTraceN_of_nonCorrupt_le hnc traceIkOk_nil (fun _ _ _ => traceIkOk_move_next)
    (fun p _ _ => hrun (tracefulIk_registerIdentity p)) (fun b i _ _ => hrun (tracefulIk_genSignedPrekey b i))
    (fun b i _ _ => hrun (tracefulIk_genPQPrekey b i)) (fun b _ _ => hrun (tracefulIk_genOneTimePrekey b))

private theorem traceStatesP_runTraceN_of_move {P : TRState → Prop}
    (hmove : ∀ (m : Move) (tr : ExecTrace), TraceStatesP P tr → TraceStatesP P (m.next tr))
    (ks : KeygenSetup) (ss : List Step) : TraceStatesP P (runTraceN ks ss) :=
  runTraceN_of_move_appends
    (traceStatesP_of_at? fun _ _ hat => by
      have := lt_length_of_at?_some hat; rw [DY.Trace.length_eq_1] at this; omega)
    hmove
    (fun _ _ => traceStatesP_append_nonTR rfl)
    (fun _ _ => traceStatesP_append_nonTR rfl)
    (fun _ _ => traceStatesP_append_nonTR rfl)
    (fun _ _ _ => traceStatesP_append_nonTR rfl)
    ks ss

theorem spqrInitA2BKdf_of_getLocalState_runTraceN {ks : KeygenSetup} {ss : List Step}
    (_hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    SpqrInitA2BKdf st.spqr :=
  traceStatesP_at?_st (traceStatesP_runTraceN_of_move traceStatesP_kdf_move_next ks ss)
    (at?_eq_some_of_getLocalState_some hst)

theorem spqrInitDirOK_of_getLocalState_runTraceN (ks : KeygenSetup) (ss : List Step)
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    SpqrInitDirOK st.spqr :=
  traceStatesP_at?_st (traceStatesP_runTraceN_of_move traceStatesP_dir_move_next ks ss)
    (at?_eq_some_of_getLocalState_some hst)

/-! ## 5. `NoAliceDone`, `AliceKemLen32`, Plaintext Randomness, & `spqrEmptyMsg` -/

private theorem noAliceDoneFrom_self (tr : ExecTrace) : NoAliceDoneFrom tr.length tr := by
  unfold NoAliceDoneFrom; intro i _ hi hev; rw [DY.Trace.getEventAt_eq_1] at hev
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) <;> rw [hat] at hev
  · cases hev
  · have := lt_length_of_at?_some hat; omega

private theorem noAliceDoneFrom_append_other {k : Nat} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none)
    (h : NoAliceDoneFrom k tr) : NoAliceDoneFrom k (tr.append e) := by
  unfold NoAliceDoneFrom at h ⊢; intro i ev hi hev
  rw [DY.Trace.getEventAt_eq_1, at?_append_non_entry tr e hnone i] at hev
  exact h i ev hi (by rw [DY.Trace.getEventAt_eq_1]; exact hev)

private theorem noAliceDoneFrom_append_pq {k : Nat} {tr : ExecTrace} {ev0 : PQXDHEvent}
    (hna : ∀ a b ikA ikB spk pqpk opk ek ct keys, ev0 ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys)
    (h : NoAliceDoneFrom k tr) : NoAliceDoneFrom k (tr.append (PQEvE ev0)) := by
  unfold NoAliceDoneFrom at h ⊢; intro i ev hi hev
  rw [DY.Trace.getEventAt_eq_1] at hev
  rcases hat : ((tr.append (PQEvE ev0)).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with _ | e <;>
    rw [hat] at hev
  · cases hev
  · cases Option.some.inj hev
    rcases eventLoggedAt_append_same (by rwa [DY.Trace.EventLoggedAt_eq_1] :
        (tr.append (PQEvE ev0)).EventLoggedAt e.ev i) with ⟨_, h0⟩ | ⟨_, rfl⟩
    · rw [DY.Trace.EventLoggedAt_eq_1] at h0; exact h i e.ev hi (by rw [DY.Trace.getEventAt_eq_1, h0])
    · cases hev' : e.ev with
      | AliceDone _ _ _ _ _ _ _ _ _ _ => exact absurd hev' (hna _ _ _ _ _ _ _ _ _ _)
      | _ => rfl

private theorem noAliceDone_setupTraceN (ks : KeygenSetup) : NoAliceDoneFrom 0 (setupTraceN ks) :=
  preserves_setupActN_of_appends (fun _ _ => noAliceDoneFrom_append_other rfl)
    (fun _ _ => noAliceDoneFrom_append_other rfl) (fun _ _ _ hna => noAliceDoneFrom_append_pq hna)
    (fun _ _ _ => noAliceDoneFrom_append_other rfl) ks
    (by simpa [DY.Trace.length_eq_1] using noAliceDoneFrom_self DY.Trace.nil)

private theorem noAliceDone_step_nonAlice {s : Step}
    (hnotA : ∀ a b i r h, s ≠ .aliceStart a b i r h)
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (tr : ExecTrace) : NoAliceDoneFrom tr.length (s.next tr) := by
  have h0 := noAliceDoneFrom_self tr
  have ⟨hreg, hspk, hpq, hopk⟩ := preserves_setup4_of_appends (Inv := NoAliceDoneFrom tr.length)
    (fun _ _ => noAliceDoneFrom_append_other rfl) (fun _ _ => noAliceDoneFrom_append_other rfl)
    (fun _ _ _ hna => noAliceDoneFrom_append_pq hna) (fun _ _ _ => noAliceDoneFrom_append_other rfl)
  rcases step_next_classify s tr with
    ⟨m, hm, _, hmNotA⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm]; exact noAliceDone_nonAlice (fun a b i r h sh => hmNotA a b i r h sh (hnotA a b i r h)) tr
  · rw [hself]; exact h0
  · exact hreg p tr h0
  · exact hspk b i tr h0
  · exact hpq b i tr h0
  · exact hopk b tr h0
  · exact absurd rfl (hnc p i)

private theorem aliceStart_kyberCoin_mem_stepView
    (a b : Participant) (idH regB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) (w : Bool)
    {tr : ExecTrace} {t : Nat} {ev : PQXDHEvent}
    (hok : (Step.aliceStart a b idH regB bh).ok tr = true)
    (hnot : ¬ tr.EventLoggedAt ev (t + 5))
    (hev : ((Step.aliceStart a b idH regB bh).next tr).EventLoggedAt ev (t + 5)) :
    (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈
      stepView (.aliceStart a b idH regB bh) tr w := by
  let s := Step.aliceStart a b idH regB bh
  let P : ExecTrace → Prop := fun tr' =>
    tr' = tr ∨ tr' = tr.append (RndE 32) ∨
      ∃ (hs : DY.Libsignal.PQXDH.AliceHandshakeOut) (dhsA : DY.Bytes) (stA : TRState),
        tr' = ((((((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
          (NetE hs.ek)).append (NetE hs.ct)).append
          (PQEvE (.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys))).append
          (TREvE (.InitSession a b (DY.DiffieHellman.dhPk dhsA) hs.spk))).append
          (CEvE (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append (TRStE a stA)
  have hInv : P (s.next tr) := by
    rw [show s.next tr = ((DY.Libsignal.Composed.aliceStart a b idH regB bh).run tr).2.val from rfl]
    unfold DY.Libsignal.Composed.aliceStart
    refine Symbolic.Swarm.COMPOSED.CompPresPQXDH.bind_aliceHandshake_at (Inv := P) a b idH regB bh tr
      (.inl rfl) (.inr (.inl rfl)) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        .inr (.inr ⟨_, _, _, by
          simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1,
            DY.Network.sendMessage_eq_1, DY.ProtocolEvent.logEvent_eq_1,
            DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
            DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_mk,
            DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]; rfl⟩)
  rcases hInv with hEq | hEq | ⟨_, _, _, hEq⟩
  · exact absurd (hEq ▸ hev) hnot
  · rw [hEq, DY.Trace.EventLoggedAt_eq_1, at?_append_non_entry _ _ rfl] at hev
    exact absurd (by rwa [DY.Trace.EventLoggedAt_eq_1]) hnot
  · have ht : t = tr.length := by
      by_contra hne; rw [hEq, DY.Trace.EventLoggedAt_eq_1] at hev
      iterate 3 rw [at?_append_non_entry _ _ rfl] at hev
      by_cases hlt : t + 5 < tr.length + 5
      · rw [at?_append_of_lt _ _ (by simp only [append_length]; omega)] at hev
        iterate 5 rw [at?_append_non_entry _ _ rfl] at hev
        exact hnot (by rwa [DY.Trace.EventLoggedAt_eq_1])
      · have := lt_length_of_at?_some hev; simp only [append_length] at this; omega
    subst ht
    have hnr : newRandoms tr (s.next tr) =
        [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32), (randTerm (tr.length + 2) 32, 32)] := by
      rw [hEq]
      iterate 6 rw [Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl]
      iterate 2 rw [Symbolic.Swarm.CREF.newRandoms_append_rnd (by simp only [append_length]; omega)]
      rw [Symbolic.Swarm.CREF.newRandoms_append_rnd (Nat.le_refl _), Symbolic.Swarm.CREF.newRandoms_self]
      simp only [append_length, List.nil_append, List.cons_append, Nat.add_assoc]
    unfold stepView; simp only [hok, ↓reduceIte]
    refine List.mem_append_left _ ?_
    change _ ∈ _ :: DY.Libsignal.Composed.Refinement.aliceDraws _ ((newRandoms tr (s.next tr)).map Prod.fst)
    rw [hnr]; dsimp only [List.map, DY.Libsignal.Composed.Refinement.aliceDraws]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)))

section Section56

variable {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
  {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}

private theorem aliceDone_kyberCoin_mem_vis_of_matches :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ {ev : PQXDHEvent} {t : Nat},
        isAliceDone ev = true → ¬ tr.EventLoggedAt ev (t + 5) →
        (runSteps ss tr).EventLoggedAt ev (t + 5) →
        (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ vis := by
  have hstep_back : ∀ {s : Step} {tr₀ : ExecTrace} {ev : PQXDHEvent} {t : Nat},
      (∀ a b i r h, s ≠ .aliceStart a b i r h) → (∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      isAliceDone ev = true → (s.next tr₀).EventLoggedAt ev (t + 5) → tr₀.EventLoggedAt ev (t + 5) := by
    intro s tr₀ ev t hna hnc had hs
    by_cases hlt : t + 5 < tr₀.length
    · rw [DY.Trace.EventLoggedAt_eq_1] at hs ⊢; rwa [at?_mono_of_le (step_le_next s tr₀) hlt] at hs
    · have hf := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim
        (noAliceDone_step_nonAlice hna hnc tr₀) (Nat.le_of_not_lt hlt)
        (by rw [DY.Trace.EventLoggedAt_eq_1] at hs; rw [DY.Trace.getEventAt_eq_1, hs])
      rw [had] at hf; cases hf
  have hpre_pres : ∀ (pre : List Step) (tr₀ : ExecTrace), (∀ x ∈ pre, x.cls = .invisible) →
      ∀ {ev t}, isAliceDone ev = true → (runSteps pre tr₀).EventLoggedAt ev (t + 5) →
        tr₀.EventLoggedAt ev (t + 5) := by
    intro pre; induction pre with
    | nil => exact fun _ _ _ _ _ h => h
    | cons x _ ih =>
      intro tr₀ hpre ev t had h; have hx := hpre x List.mem_cons_self
      exact hstep_back (fun _ _ _ _ _ heq => by rw [heq] at hx; cases hx)
        (fun _ _ heq => by rw [heq] at hx; cases hx) had
        (ih (x.next tr₀) (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) had h)
  intro initIds bobBk tr ss evs vis hM
  induction hM with
  | nil hinv => exact fun had hnot hev => False.elim (hnot (hpre_pres _ _ hinv had hev))
  | clear _ ih => exact ih
  | run0 hpre _ _ ih =>
    intro _ _ had hnot hev; rw [runSteps_append] at hev
    exact ih had (fun h => hnot (hpre_pres _ _ hpre had h)) hev
  | @env _ _ tr₀ pre₀ s₀ _ _ _ _ _ hpre hem _ ih =>
    intro _ _ had hnot hev; rw [runSteps_append] at hev
    obtain ⟨hcls, hnc⟩ := envMatches_cls_and_nc hem
    exact List.mem_append_right _ (ih had (fun hs => hnot (hpre_pres _ _ hpre had
      (hstep_back (fun _ _ _ _ _ h => by rw [h] at hcls; cases hcls) hnc had hs))) hev)
  | @run1 _ _ tr₀ pre₀ s₀ _ ev₀ _ _ _ hpre hrm _ ih =>
    intro ev t had hnot hev; rw [runSteps_append] at hev
    have hnot_pre : ¬ (runSteps pre₀ tr₀).EventLoggedAt ev (t + 5) := fun h => hnot (hpre_pres _ _ hpre had h)
    by_cases hs : (s₀.next (runSteps pre₀ tr₀)).EventLoggedAt ev (t + 5)
    · by_cases hA : ∃ a0 b0 id0 reg0 bh, s₀ = .aliceStart a0 b0 id0 reg0 bh
      · rcases hA with ⟨a0, b0, id0, reg0, bh, rfl⟩
        have hmem := aliceStart_kyberCoin_mem_stepView a0 b0 id0 reg0 bh
          (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev₀) hrm.2.2.2.2.1 hnot_pre hs
        rw [← hrm.2.2.2.2.2.2.1] at hmem; exact List.mem_append_left _ hmem
      · exfalso; have hcls := hrm.1
        exact hnot_pre (hstep_back (fun a0 b0 id0 reg0 bh h => hA ⟨a0, b0, id0, reg0, bh, h⟩)
          (fun _ _ h => by rw [h] at hcls; cases hcls) had hs)
    · exact List.mem_append_right _ (ih had hs hev)

theorem aliceKemLen32_of_matchesEventsKeygen {ss : List Step} {vis : List VisEntry}
    {evs : List CliEventKg} (hgwf : GhostWFKeygen ks g vis)
    (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis) :
    AliceKemLen32 interp S g (runTraceN ks ss) := by
  intro t a b ikA ikB spk pqpk opk ek ct keys hev
  have hnot0 : ¬ (setupTraceN ks).EventLoggedAt
      (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) := fun h0 => by
    rw [DY.Trace.EventLoggedAt_eq_1] at h0
    have hno := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim
      (noAliceDone_setupTraceN ks) (Nat.zero_le _) (by rw [DY.Trace.getEventAt_eq_1, h0])
    simp [isAliceDone] at hno
  have hmem := aliceDone_kyberCoin_mem_vis_of_matches hM rfl hnot0 hev
  have hlen := hgwf.1 _ hmem rfl (t + 1) 32 (by decide) (List.mem_singleton.mpr rfl)
  rw [Symbolic.Swarm.CREF.SendWire.gamma_randTerm_ne_zero interp S g (t + 1) 32 (by decide)]
  exact hlen

end Section56

private def Draws32First (tr tr' : ExecTrace) : Prop :=
  tr' = tr ∨ ∃ e : DY.Random.ExecEntryT,
    (tr'.at? tr.length : Option DY.Random.ExecEntryT) = some e ∧ e.length = 32

private theorem genRand_bind_draws32 {α : Type} (f : DY.Bytes → Traceful α) (tr : ExecTrace) :
    Draws32First tr ((DY.Random.genRand 32 >>= f).run tr).2.val := by
  right; rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd]
  let tr₁ := tr.append (RndE 32)
  refine ⟨{ length := 32 }, ?_, rfl⟩
  rw [at?_mono_of_le ((f (mkRand tr.length 32)).run tr₁).2.property
      (by simp only [tr₁, append_length]; omega)]
  exact at?_append_length tr ({ length := 32 } : DY.Random.ExecEntryT)

private theorem readOnly_bind_draws32 {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} (hx : (x.run tr).2.val = tr) (hf : ∀ a, Draws32First tr ((f a).run tr).2.val) :
    Draws32First tr ((x >>= f).run tr).2.val := by
  rw [run_bind_snd, hx]
  cases (x.run tr).1 with | none => exact .inl rfl | some a => exact hf a

private theorem newRandoms_head_32 {tr tr' : ExecTrace} (hd : Draws32First tr tr')
    {m : DY.Bytes} {k : Nat} {rest : List (DY.Bytes × Nat)}
    (h : newRandoms tr tr' = (m, k) :: rest) : m = randTerm tr.length 32 := by
  rcases hd with rfl | ⟨e, he, h32⟩
  · simp [newRandoms, DY.Libsignal.Composed.Refinement.newIndices] at h
  · have hlt := lt_length_of_at?_some he
    unfold newRandoms DY.Libsignal.Composed.Refinement.newIndices at h
    rw [show tr'.length - tr.length = (tr'.length - tr.length - 1) + 1 by omega,
      List.range'_succ, List.filterMap_cons, he] at h
    simp only [Option.map_some, List.cons.injEq, Prod.mk.injEq] at h
    rw [← h.1.1, h32]

private theorem encDraws_pt_is_randTerm32 {tr tr' : ExecTrace} (hd : Draws32First tr tr')
    {v : VisEntry} (hv : v ∈ DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr tr'))
    (hpt : v.kind = .pt) : ∃ ts, v.terms = [randTerm ts 32] := by
  cases hnr : newRandoms tr tr' with
  | nil => rw [hnr] at hv; cases hv
  | cons hd0 tl =>
    rw [hnr] at hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨tr.length, by rw [newRandoms_head_32 hd hnr]⟩
    · simp only [List.mem_map] at hv'; obtain ⟨_, _, rfl⟩ := hv'; cases hpt

theorem ptEntry_mem_vis_is_randTerm32
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ v ∈ vis, v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32] := by
  have hstep_pt : ∀ s tr w v, v ∈ stepView s tr w → v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32] := by
    intro s tr w v hv hpt
    rcases mem_stepView_cases hv with hv' | hv'
    · cases s with
      | aliceStart _ _ _ _ _ =>
        rcases List.mem_cons.mp hv' with rfl | hv'; · cases hpt
        generalize (newRandoms tr _).map Prod.fst = rs at hv'
        rcases rs with _ | ⟨_, _ | ⟨_, _⟩⟩
        · cases hv'
        · rw [List.mem_singleton.mp hv'] at hpt; cases hpt
        · simp only [DY.Libsignal.Composed.Refinement.aliceDraws, List.mem_cons, List.mem_append,
            DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.mem_map] at hv'
          rcases hv' with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hpt
      | bobStart _ _ _ _ _ _ _ =>
        simp only [DY.Libsignal.Composed.Refinement.bobVis, List.mem_cons, List.mem_append,
          List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at hv'
        rcases hv' with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hpt
      | messageEncrypt me stateIdx cl pq =>
        rcases List.mem_append.mp hv' with hv' | hv'
        · exact encDraws_pt_is_randTerm32 (readOnly_bind_draws32
            (Preserves.getLocalState_tr (Inv := (· = tr)) me stateIdx tr rfl) fun _ =>
            readOnly_bind_draws32 (Preserves.guardP (Inv := (· = tr)) _ tr rfl) fun _ =>
            genRand_bind_draws32 _ tr) hv' hpt
        · unfold DY.Libsignal.Composed.Refinement.encSendEntry at hv'
          split at hv' <;> [split at hv' <;> simp at hv' <;> (subst hv'; cases hpt); cases hv']
      | messageEncryptAbort me stateIdx =>
        exact encDraws_pt_is_randTerm32 (readOnly_bind_draws32
          (Preserves.getLocalState_tr (Inv := (· = tr)) me stateIdx tr rfl) fun _ =>
          genRand_bind_draws32 _ tr) hv' hpt
      | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
        simp only [DY.Libsignal.Composed.Refinement.decVis, List.mem_append, List.mem_map,
          Option.mem_toList, Option.map_eq_some_iff] at hv'
        rcases hv' with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hpt
      | _ => cases hv'
    · rcases List.mem_append.mp hv' with hv' | hv' <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hv' <;>
        (first | unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
               | unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj) <;>
        split at hj <;> (try cases hj) <;> cases hpt
  intro _ _ _ _ _ _ hM
  induction hM with
  | nil _ => exact fun _ hv => nomatch hv
  | clear _ ih | run0 _ _ _ ih => exact ih
  | @run1 _ _ tr₀ pre₀ s₀ _ _ _ _ _ _ hrm _ ih =>
    exact fun v hv hpt => (List.mem_append.mp hv).elim
      (fun h => hstep_pt s₀ (runSteps pre₀ tr₀) _ v (hrm.2.2.2.2.2.2.1 ▸ h) hpt) (fun h => ih v h hpt)
  | @env _ _ _ _ _ _ ev₀ _ _ _ _ hem _ ih =>
    refine fun v hv hpt => (List.mem_append.mp hv).elim (fun h => ?_) (fun h => ih v h hpt)
    cases ev₀ with
    | leak _ _ =>
      obtain ⟨_, _, _, _, _, rfl, hbm⟩ := hem; cases List.mem_singleton.mp h; have := hbm.1; rw [hpt] at this; cases this
    | breakDH | breakKEM => rw [hem.2] at h; cases h
    | invertDH _ _ | invertKEM _ _ =>
      obtain ⟨_, _, _, _, _, _, rfl, hbm⟩ := hem; cases List.mem_singleton.mp h; have := hbm.1; rw [hpt] at this; cases this
    | registerCorrupt _ _ => exact False.elim hem

theorem plaintextTermsKg_is_randTerm
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds bobBk tr ss evs vis}
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ u ∈ plaintextTermsKg vis, ∃ ts n, u = randTerm ts n := by
  intro u hu
  obtain ⟨v, hv, hu'⟩ := List.mem_flatMap.mp hu
  obtain ⟨hv_mem, hv_pt⟩ := List.mem_filter.mp hv
  obtain ⟨ts, hts⟩ := ptEntry_mem_vis_is_randTerm32 hM v hv_mem (beq_iff_eq.mp hv_pt)
  rw [hts, List.mem_singleton] at hu'
  exact ⟨ts, 32, hu'⟩

theorem trunc8_not_mem_plaintextTermsKg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds bobBk tr ss evs vis}
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (x : DY.Bytes) :
    DY.Trunc.trunc8 x ∉ plaintextTermsKg vis := by
  intro hmem
  obtain ⟨ts, n, heq⟩ := plaintextTermsKg_is_randTerm hM _ hmem
  have hv := congrArg (fun b => b.view? DY.Trunc.Trunc8.SubF) heq
  change (({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).view? DY.Trunc.Trunc8.SubF =
    (({ timestamp := ts, size := n } : DY.Random.Random DY.Bytes).pack).view? DY.Trunc.Trunc8.SubF at hv
  rw [DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF),
    DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF _] at hv
  cases hv

/-- Honestly constructed `trunc8` MAC carries a non-empty `Spqr.SendMsg` (`spqrEmptyMsg = false`). -/
theorem spqrEmptyMsg_false_of_honest_trunc8
    {T : ExecTrace} (hreach : T.Reachable reachability)
    {pqSalt' seed' myIk' peerIk' a' m' pqMsg' : DY.Bytes} {ns' pn' : UInt32}
    (htrunc_ak : (DY.Trunc.trunc8 (hmac (trMsgKeys pqSalt' seed').macKey
      (DY.Concat.concat myIk' (DY.Concat.concat peerIk'
        (trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
          (DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey
            (trMsgKeys pqSalt' seed').iv m')
          pqMsg'))))).AttackerKnows T)
    (hnot_inp : ¬ (hmac (trMsgKeys pqSalt' seed').macKey
      (DY.Concat.concat myIk' (DY.Concat.concat peerIk'
        (trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
          (DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey
            (trMsgKeys pqSalt' seed').iv m')
          pqMsg')))).AttackerKnows T) :
    DY.Spqr.spqrEmptyMsg pqMsg' = false := by
  have hvalid := (Symbolic.Swarm.CREF.TR.G1.macKdfSafeTRPq_trunc8_iff _).mp
    (Symbolic.Swarm.CREF.TR.G1.macKdfSafeTRPq_of_attackerKnows_reachable hreach htrunc_ak)
  rcases hvalid with hinp | ⟨pqSalt₂, seed₂, myIk₂, peerIk₂, a₂, ns₂, pn₂, m₂, st₂, coins₂, heq⟩
  · exact absurd hinp hnot_inp
  · have hwire := (Symbolic.Swarm.CREF.TR.concat_inj_parts
      (Symbolic.Swarm.CREF.TR.concat_inj_parts (kdfExtract_injective heq).2).2).2
    have hv := congrArg (fun b => b.view? DY.TrWire.TrWireMsg.SubF) hwire
    dsimp only [trHonestWireMsg, DY.TrWire.trWireMsg] at hv
    rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    have hpq_eq : pqMsg' = ({ st := st₂, coins := coins₂ } : DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
      congrArg DY.TrWire.TrWireMsg.SubF.pqRatchet (Option.some.inj hv)
    rw [hpq_eq]
    dsimp only [DY.Spqr.spqrEmptyMsg, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
    rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ st := st₂, coins := coins₂ } : DY.Spqr.SendMsg.SubF DY.Bytes)]

/-! ## 6. Receiver-Counter Freshness (`rfs_RF` / `TRRecvFreshAllKg`) -/

abbrev RkNodupP (st : TRState) : Prop :=
  (st.recv.map RecvChain.ratchetKey).Nodup

private theorem rfs_RF_and_rkNodup_of_appendsOnlyEnv {ks : KeygenSetup} {t t' : ExecTrace}
    (h : AppendsOnlyEnv t t')
    (hf : rfs_RF (dummySetupOfKg ks) t)
    (hnd : TraceStatesP RkNodupP t) :
    rfs_RF (dummySetupOfKg ks) t' ∧ TraceStatesP RkNodupP t' := by
  have hst_eq := at?_stE_eq_of_appendsOnlyEnv h
  have htr_imp : ∀ (ev : TREvent) i, ¬ Symbolic.Proofs.Keygen.SlotEnv.IsTrExposureEvKg ev →
      t'.EventLoggedAt ev i → t.EventLoggedAt ev i := fun ev i hne hlog => by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
    have hlt' := lt_length_of_at?_some hlog
    by_cases hlt : i < t.length
    · rwa [at?_mono_of_le h.1 hlt] at hlog
    · simp only [DY.Trace.at?, hlt', ↓reduceDIte] at hlog
      exact absurd ((h.2 i hlt' (Nat.le_of_not_lt hlt)).2.1 _ hlog) hne
  refine ⟨fun q stateIdx st hq hget hcur => ?_,
    traceStatesP_of_at? fun i _ hat => traceStatesP_at?_st hnd (by rwa [← hst_eq i])⟩
  have hget0 : ((DY.PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run t).1 = some st := by
    rw [getLocalState_tr_fst] at hget ⊢; rwa [hst_eq stateIdx] at hget
  obtain ⟨hcf, hsr⟩ := hf q stateIdx st hq hget0
    (Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_le_rfb1 h.1
      (lt_length_of_at?_some (Symbolic.Swarm.CREF.TR.at?_of_getLocalState_rfb1 hget0)) hcur)
  exact ⟨Symbolic.Swarm.CREF.TR.trRecvCountersFresh_of_imp
      (fun _ _ _ _ _ _ => htr_imp _ _ (by rintro ⟨⟩))
      (fun _ _ _ _ _ _ => htr_imp _ _ (by rintro ⟨⟩)) hcf,
    Symbolic.Swarm.CREF.TR.trSkippedRIdxChainRel_of_imp
      (fun _ _ _ _ _ _ => htr_imp _ _ (by rintro ⟨⟩)) hsr⟩

private theorem bobHandshake_run_keys_pqsk {T : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA ekIdx ctIdx : Nat}
    {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (ho : ((bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o) :
    DY.X25519.isCanonicalKey o.ek = true ∧ T.getMessageSentAt ekIdx = some o.ek ∧
    T.getMessageSentAt ctIdx = some o.ct ∧
    ∃ (sB sS sQ dh1 : DY.Bytes) (dh4 : Option DY.Bytes),
      Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt T b { kind := .pqPrekey, sk := sQ } kh.pqspk ∧
      o.keys = pqxdhKdf (pqxdhIkm dh1 (DY.X25519.agree o.ek sB) (DY.X25519.agree o.ek sS) dh4
        ((errToOption (DY.PQKem.kemDecap sQ o.ct)).getD (DY.PQKem.kemRejKey sQ o.ct))) := by
  classical
  let Q : Prop := DY.X25519.isCanonicalKey o.ek = true ∧ T.getMessageSentAt ekIdx = some o.ek ∧
    T.getMessageSentAt ctIdx = some o.ct ∧
    ∃ (sB sS sQ dh1 : DY.Bytes) (dh4 : Option DY.Bytes),
      Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt T b { kind := .pqPrekey, sk := sQ } kh.pqspk ∧
      o.keys = pqxdhKdf (pqxdhIkm dh1 (DY.X25519.agree o.ek sB) (DY.X25519.agree o.ek sS) dh4
        ((errToOption (DY.PQKem.kemDecap sQ o.ct)).getD (DY.PQKem.kemRejKey sQ o.ct)))
  let f (o' : DY.Libsignal.PQXDH.BobHandshakeOut) : Traceful Unit :=
    if o' = o then DY.Random.genRand 32 >>= fun _ => pure () else pure ()
  have hstep : (fun t => t = T ∨ Q) (((bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run T).2.val) :=
    Symbolic.Swarm.COMPOSED.CompTrace.bind_bobHandshake_at (Inv := fun t => t = T ∨ Q)
      b a kh regIdxA ekIdx ctIdx T (.inl rfl)
      fun ikB spkSk pqsk opkSk ikA _ ek ct _ _ _ _ hpq _ _ hek hct hcan hagree => by
        dsimp only [f]; split
        · rename_i heq; subst heq
          exact .inr ⟨hcan, by rw [DY.Trace.getMessageSentAt_eq_1, hek],
            by rw [DY.Trace.getMessageSentAt_eq_1, hct], ikB, spkSk, pqsk,
            DY.X25519.agree ikA spkSk, opkSk.map (DY.X25519.agree ek ·), hpq, (Option.some.inj hagree).symm⟩
        · exact .inl (by rw [DY.Traceful.run_eq_1]; rfl)
  rw [run_bind_snd, ho] at hstep; dsimp only [f] at hstep
  rw [Symbolic.Swarm.CREF.TR.bobHandshake_run_snd, ite_eq_left_iff.mpr fun h => absurd rfl h] at hstep
  have htr_eq : (((DY.Random.genRand 32 >>= fun _ => pure () : Traceful Unit).run T).2.val) = T.append (RndE 32) := by
    simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]; rfl
  rw [htr_eq] at hstep
  exact hstep.elim (fun heq => absurd (congrArg DY.Trace.length heq) (by simp [append_length])) id

private theorem bobStart_sid_fresh_of_runMatches
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ev : DY.Libsignal.HwEvents.RunEvent} {v : List VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} (hreach : T.Reachable reachability)
    (hrm : RunMatchesKeygen interp kemKeyGen ks S g T (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)
      ev v initIds bobBk)
    {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (ho : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA mh.ek mh.ct).run T).1 = some o)
    (rkey : DY.Bytes) :
    let s : SessionInfo :=
      ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
    ((∀ seed pqSalt n r pIdx i, ¬ T.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i) ∧
      (∀ pk n seed r srcIdx i, ¬ T.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed r srcIdx) i)) ∧
    (∀ q j st, ((DY.PersistentLocalState.getLocalState q j : Traceful TRState).run T).1 = some st →
      st.sessionInfo q ≠ s) := by
  intro s
  have hno : ∀ d, ¬ T.EventLogged (DY.Libsignal.Composed.ComposedEvent.HandshakeSession s d) := by
    intro d hhs
    obtain ⟨pk₁, a₁, ikB₁, ikA₁, spk₁, pqpk₁, ek₁, ct₁, opk₁, keys₁, hbd₁, hsid₁⟩ :=
      Symbolic.Swarm.CREF.TR.bobSessionSidInv_of_reachable hreach s d hhs rfl
    have hrk_eq : o.keys.rk = keys₁.rk := (Symbolic.Swarm.CREF.TR.concat_inj_parts hsid₁).2
    obtain ⟨hcan₂, hek₂_at, hct₂_at, sB₂, sS₂, sQ₂, dh1₂, dh4₂, hpq₂_at, hkeys₂⟩ := bobHandshake_run_keys_pqsk ho
    have hfacts₁ := (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach).bobDone _ _ _ _ _ _ _ _ _ _ _ hbd₁
    have hek_eq := Symbolic.Swarm.CREF.TR.bobDone_ek_eq_of_rk_eq_out hfacts₁ hcan₂ hkeys₂ hrk_eq.symm
    obtain ⟨sB₁, sS₁, sQ₁, o₁, e₁, _, _, _, _, _, hpqpk₁_eq, _, _, _, he₁_eq, hkeys₁, _, _⟩ := hfacts₁
    have hncat : ∀ sk ct : DY.Bytes, ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sk ct)).getD
        (DY.PQKem.kemRejKey sk ct)).view? DY.Concat.Concat.SubF = none := fun sk ct => by
      cases hdec : DY.PQKem.kemDecap sk ct with
      | none => exact view_concat_kemRejKey _ _
      | some _ =>
        obtain ⟨_, _, hss⟩ := kemDecap_eq_some_iff.mp hdec
        simpa only [DY.Libsignal.PQXDH.errToOption, Option.getD_some, hss] using view_concat_kemEncap_snd _ _
    have hss_eq := (pqxdhIkm_inj (hncat sQ₂ o.ct) (he₁_eq ▸ hncat sQ₁ ct₁)
      (pqxdhKdf_rk_inj (by rw [← hkeys₂, ← hkeys₁]; exact hrk_eq))).2.2.2.2
    rw [he₁_eq] at hss_eq
    have hpqpk_eq : pqpk₁ = DY.PQKem.kemPk sQ₂ := by
      rw [hpqpk₁_eq]
      cases h2 : DY.PQKem.kemDecap sQ₂ o.ct <;> cases h1 : DY.PQKem.kemDecap sQ₁ ct₁ <;>
        simp only [h2, h1, DY.Libsignal.PQXDH.errToOption, Option.getD_some, Option.getD_none] at hss_eq
      · rw [(kemRejKey_inj.mp hss_eq).1]
      · let ⟨_, _, hss₁⟩ := kemDecap_eq_some_iff.mp h1
        exact absurd (hss₁ ▸ hss_eq) (kemRejKey_ne_kemEncap_snd _ _ _ _)
      · let ⟨_, _, hss₂⟩ := kemDecap_eq_some_iff.mp h2
        exact absurd (hss₂ ▸ hss_eq).symm (kemRejKey_ne_kemEncap_snd _ _ _ _)
      · obtain ⟨_, _, hss₂⟩ := kemDecap_eq_some_iff.mp h2; obtain ⟨_, _, hss₁⟩ := kemDecap_eq_some_iff.mp h1
        exact (kemEncap_snd_inj (hss₂ ▸ hss₁ ▸ hss_eq)).1.symm
    have ⟨_, _, hfits, _, hok, _, hv_eq, inp, _, _, hv_cons, hinp_bm, _, _, _, hpath⟩ := hrm
    obtain ⟨peer, hcmd⟩ : ∃ peer, ev.cmd = .recv peer := by
      cases hc : ev.cmd <;> rw [hc] at hfits <;> first | exact ⟨_, rfl⟩ | exact False.elim hfits
    have hinp_eq : inp = ⟨.recv, DY.Libsignal.Composed.Refinement.received T [mh.ek, mh.ct, mh.msg] ++
        (DY.Libsignal.Composed.Refinement.bobOpkPk b kh T).toList, .preKeyRecv, none⟩ := by
      rw [hv_cons] at hv_eq; unfold stepView DY.Libsignal.Composed.Refinement.bobVis at hv_eq
      simp only [hok, ↓reduceIte] at hv_eq; exact (List.cons.inj hv_eq).1
    have ⟨msg_t, hrec_list⟩ : ∃ msg_t,
        DY.Libsignal.Composed.Refinement.received T [mh.ek, mh.ct, mh.msg] = [o.ek, o.ct, msg_t] := by
      unfold DY.Libsignal.Composed.Refinement.received
      simp only [List.filterMap_cons, List.filterMap_nil, hek₂_at, hct₂_at]
      cases hm_at : T.getMessageSentAt mh.msg with
      | some msg_t => exact ⟨msg_t, rfl⟩
      | none =>
        exfalso
        have hok' := (stepIn_ok DY.Libsignal.Composed.bobStart.reachability
          (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) T).symm.trans hok
        have hm_at' : (T.at? mh.msg : Option DY.Network.ExecEntryT) = none := by
          rw [DY.Trace.getMessageSentAt_eq_1] at hm_at
          cases hat : (T.at? mh.msg : Option DY.Network.ExecEntryT) <;> [rfl; (rw [hat] at hm_at; cases hm_at)]
        simp [DY.Libsignal.Composed.bobStart.reachability, DY.ReachabilityConfig.make,
          DY.Libsignal.Composed.bobStart_eq_inline, Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
          ho, Symbolic.Swarm.CREF.TR.bobHandshake_run_snd, DY.Libsignal.TripleRatchet.receiveSignalMsg,
          DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, DY.Traceful.run_mk, hm_at'] at hok'
    have hbm_pr : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen interp ks S g
        ev.input [o.ek, o.ct, msg_t] := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.BytesMatchEntryKeygen
        DY.Libsignal.Composed.Refinement.Keygen.inputKindKg at hinp_bm
      rw [hcmd, hinp_eq, hrec_list] at hinp_bm
      cases hbo : DY.Libsignal.Composed.Refinement.bobOpkPk b kh T <;> rw [hbo] at hinp_bm <;> exact hinp_bm.2.1
    obtain ⟨p, hp_parse, hp_bk, _⟩ := hbm_pr; obtain ⟨_, hfresh, hpq_key, _⟩ := hpath p hp_parse
    have hget_eq_pq : ∀ pqskTerm,
        ((DY.Libsignal.PQXDH.getKey ks.bob kh.pqspk .pqPrekey).run T).1 = some pqskTerm →
        sQ₂ = pqskTerm := fun _ hget => by
      unfold DY.Libsignal.PQXDH.getKey at hget
      rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst, hpq₂_at] at hget
      dsimp only at hget; split_ifs at hget
      simpa only [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, _root_.guard, ↓reduceIte,
        DY.Traceful.run_pure, Option.some.injEq] using hget
    unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg at hfresh
    rcases hkid : p.kyberPreKeyId with _ | kid <;> rw [hkid] at hfresh
    · exact hfresh
    · have hd_lt : d < T.length := by rw [DY.Trace.EventLoggedAt_eq_1] at hbd₁; exact lt_length_of_at?_some hbd₁
      have hget_bd : T.getEventAt PQXDHEvent d = some (.BobDone b a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁) := by
        rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 ..).mp hbd₁]
      by_cases h1 : kid = 1#32
      · subst h1; simp only [↓reduceIte] at hfresh
        have hsQ₂_eq := hget_eq_pq _ (hpq_key 1#32 (randTerm 16 64) hkid
          (by simp [DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm?]))
        exact hfresh ek₁ (List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, by rw [hget_bd, hpqpk_eq, hsQ₂_eq]; simp⟩)
          (hp_bk.trans (by rw [hek_eq]))
      · simp only [h1, ↓reduceIte] at hfresh
        rcases hpqt : DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks kid with _ | pqskTerm <;>
          rw [hpqt] at hfresh
        · exact hfresh
        · exact hfresh (List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt,
            by rw [hget_bd, hpqpk_eq, hget_eq_pq pqskTerm (hpq_key kid pqskTerm hkid hpqt)]⟩)
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  exact ⟨⟨fun _ _ _ _ _ i hev => let ⟨d, _, hd, _⟩ := horig.mkSession _ _ _ _ _ _ _ ⟨i, hev⟩; hno d hd,
          fun _ _ _ _ _ i hev => let ⟨d, _, hd, _⟩ := (horig.skippedOK _ _ _ _ _ _ ⟨i, hev⟩).2; hno d hd⟩,
         fun q j st hst hs => let ⟨d, _, hd, _⟩ := (horig.storedOK q st j (at?_eq_some_of_getLocalState_some hst)).2.2.1
           hno d (hs ▸ hd)⟩

theorem trRecvFreshAllKg_of_matchesEventsAtKeygen
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      tr.Reachable reachability → StepsWF ss tr →
      rfs_RF (dummySetupOfKg ks) tr → TraceStatesP RkNodupP tr →
      rfs_RF (dummySetupOfKg ks) (runSteps ss tr) ∧ TraceStatesP RkNodupP (runSteps ss tr)
  | _, _, tr, ss, _, _, .nil hinv, _, _, hf, hnd =>
    rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible ss tr hinv) hf hnd
  | _, _, _, _, _, _, .clear hrest, hreach, hwf, hf, hnd =>
    trRecvFreshAllKg_of_matchesEventsAtKeygen hrest hreach hwf hf hnd
  | _, _, tr, _, _, _, .run0 hpre _ hrest, hreach, hwf, hf, hnd => by
    rw [stepsWF_append_iff] at hwf
    obtain ⟨hf1, hnd1⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible _ tr hpre) hf hnd
    simpa only [runSteps_append] using
      trRecvFreshAllKg_of_matchesEventsAtKeygen hrest (runSteps_reachable _ hreach hwf.1) hwf.2 hf1 hnd1
  | _, _, tr, _, _, _, .env (s := s) hpre hem hrest, hreach, hwf, hf, hnd => by
    rw [stepsWF_append_iff] at hwf; obtain ⟨hwf1, hs_pre, _, hs_rest⟩ := hwf
    obtain ⟨hf1, hnd1⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible _ tr hpre) hf hnd
    obtain ⟨hf2, hnd2⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_envMatchesKeygen hem) hf1 hnd1
    simpa only [runSteps_append, runSteps] using
      trRecvFreshAllKg_of_matchesEventsAtKeygen hrest
        (DY.Trace.Reachable.Step s.toInput hs_pre (runSteps_reachable _ hreach hwf1)) hs_rest hf2 hnd2
  | _, _, tr, _, _, _, .run1 (pre := pre) (s := s) hpre hrm hrest, hreach, hwf, hf, hnd => by
    rw [stepsWF_append_iff] at hwf; obtain ⟨hwf1, hs_pre, _, hs_rest⟩ := hwf
    obtain ⟨hf1, hnd1⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible pre tr hpre) hf hnd
    have hreach1 := runSteps_reachable pre hreach hwf1; let tr1 := runSteps pre tr
    have hreach2 : (s.next tr1).Reachable reachability := DY.Trace.Reachable.Step s.toInput hs_pre hreach1
    have hnd2 : TraceStatesP RkNodupP (s.next tr1) := by
      have ⟨m, hm⟩ : ∃ m : Move, s.next tr1 = m.next tr1 := by
        have hcls := hrm.1
        cases s <;> first | exact ⟨_, step_next_eq_move_next rfl tr1⟩ | simp [Step.cls] at hcls
      exact hm.symm ▸ traceStatesP_rk_move_next m tr1 hnd1
    have hf2 : rfs_RF (dummySetupOfKg ks) (s.next tr1) := by
      cases s with
      | aliceStart a b idIdx regB bh =>
        exact Symbolic.Swarm.CREF.TR.rfs_RF_aliceStart (dummySetupOfKg ks) tr1 a b idIdx regB bh hf1
          fun L hL rk s hs => Symbolic.Swarm.CREF.TR.trRecvSid_fresh_of_not_stampsLt interp S g hreach1 hL
            (hs ▸ Symbolic.Swarm.CREF.TR.rfsi_not_stampsLt_aliceSid interp S g L rk)
      | bobStart b a kh regA mh pqIdx spqrIdx =>
        rw [step_next_bobStart]
        exact rfs_RF_bobStart (dummySetupOfKg ks) tr1 b a kh regA mh pqIdx spqrIdx hf1
          (fun o ho rkey => bobStart_sid_fresh_of_runMatches hreach1 hrm ho rkey)
      | messageEncrypt me stIdx cLen pqIdx =>
        rw [step_next_eq_move_next (s := .messageEncrypt me stIdx cLen pqIdx) rfl tr1] at hreach2 ⊢
        exact trRecvFreshAllAt_encrypt_next me stIdx cLen pqIdx none hreach2 hf1
      | messageEncryptAbort me stIdx =>
        rw [step_next_eq_move_next (s := .messageEncryptAbort me stIdx) rfl tr1]
        exact trRecvFreshAllAt_encryptAbort_next me stIdx hf1
      | messageDecrypt me stIdx msgIdx pqIdx spqrIdx =>
        rw [step_next_eq_move_next (s := .messageDecrypt me stIdx msgIdx pqIdx spqrIdx) rfl tr1] at hreach2 ⊢
        exact trRecvFreshAllAt_decrypt_next
          (fun _ hst => traceStatesP_at?_st hnd1 (at?_eq_some_of_getLocalState_some hst)) hreach2 hf1
      | messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx =>
        rw [step_next_eq_move_next (s := .messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx) rfl tr1] at hreach2 ⊢
        exact trRecvFreshAllAt_decryptSkipped_next hreach2 hf1
      | _ => exact False.elim (by have hcls := hrm.1; simp [Step.cls] at hcls)
    simpa only [runSteps_append, runSteps] using
      trRecvFreshAllKg_of_matchesEventsAtKeygen hrest hreach2 hs_rest hf2 hnd2

/-! ## 7. `SerIkRand32Ok`, `SpineRkK`, `HonestSkelUniq`, & KDF Inversion on `runTraceN` -/

theorem trStateStoredAt_of_mem_availableStatesKeygen {ks : KeygenSetup} {tr : ExecTrace}
    {st : TRState} (hst : st ∈ availableStatesKeygen ks tr) :
    ∃ p idx, TRStateStoredAt p st idx tr := by
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [DY.ExecTrace.getLocalStateAt, Option.map_eq_some_iff] at he
  obtain ⟨⟨⟨p, st'⟩⟩, hat, heq⟩ := he; subst heq; exact ⟨p, j, hat⟩

private def NoCorruptIdReg (tr : ExecTrace) : Prop :=
  ∀ p ikPk vk j, ¬ tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ikPk vk false) j

private def noCorruptSpec : EntrySpec where
  Bound _ := True
  PTR _ _ _ _ := True
  PPQ _ _ _ _ := True
  PEv _ _ ev := ∀ p ik vk, ev ≠ .IdentityRegistered p ik vk false
  bound_le := fun _ => id
  ptr_mono := fun _ => id
  ppq_mono := fun _ => id
  pev_mono := fun _ => id

private theorem noCorruptIdReg_runTraceN (ks : KeygenSetup) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    NoCorruptIdReg (runTraceN ks ss) := by
  have hnr : ∀ (tr' : ExecTrace) (ev : PQXDHEvent),
      (∀ p ik vk h, ev ≠ .IdentityRegistered p ik vk h) →
      noCorruptSpec.Bound (tr'.append (PQEvE ev)) →
      noCorruptSpec.PEv (tr'.append (PQEvE ev)) tr'.length ev := fun _ _ hne _ p ik vk => hne p ik vk false
  let H : MoveHooks noCorruptSpec :=
    ⟨hnr, fun _ a b i r bh => TracefulAt.aliceStart_of hnr a b i r bh (by intros; trivial),
     fun _ b a kh r mh p s => TracefulAt.bobStart_of hnr b a kh r mh p s (by intros; trivial),
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial⟩
  have hreg : ∀ tr p, TracefulAt noCorruptSpec tr (fun _ _ => True) (registerIdentity p) :=
    fun _ p => TracefulAt.registerIdentity_of p (fun _ _ _ _ _ _ h => by cases h) (by intros; trivial)
  have hspk : ∀ tr b i, TracefulAt noCorruptSpec tr (fun _ _ => True) (genSignedPrekey b i) :=
    fun _ b i => TracefulAt.genSignedPrekey_of b i (fun _ _ _ _ _ _ h => by cases h) (by intros; trivial)
  have hpq : ∀ tr b i, TracefulAt noCorruptSpec tr (fun _ _ => True) (genPQPrekey b i) :=
    fun _ b i => TracefulAt.genPQPrekey_of b i (fun _ _ _ _ _ _ h => by cases h) (by intros; trivial)
  have hopk : ∀ tr b, TracefulAt noCorruptSpec tr (fun _ _ => True) (genOneTimePrekey b) :=
    fun _ b => TracefulAt.genOneTimePrekey_of b (fun _ _ _ _ _ _ h => by cases h) (by intros; trivial)
  have hok : noCorruptSpec.TraceOk (runTraceN ks ss) :=
    runTraceN_of_nonCorrupt_le hnc (EntrySpec.TraceOk.nil noCorruptSpec)
      (fun _ _ _ htr => H.move_next (fun _ => TracefulAt.setupAct_of hreg hspk hpq hopk) htr trivial)
      (fun p tr _ htr => (hreg tr p htr trivial).1) (fun b i tr _ htr => (hspk tr b i htr trivial).1)
      (fun b i tr _ htr => (hpq tr b i htr trivial).1) (fun b tr _ htr => (hopk tr b htr trivial).1)
  intro p ik vk j hj; rw [DY.Trace.EventLoggedAt_eq_1] at hj; exact (hok.at?_ev hj).2 p ik vk rfl

theorem serIkRand32Ok_of_mem_availableStatesKeygen {ks : KeygenSetup} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : TRState} (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    (∃ t₁, st.myIk = DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm t₁ 32))) ∧
    (∃ t₂, st.peerIk = DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm t₂ 32))) ∧
    st.myIk.AttackerKnows (runTraceN ks ss) ∧ st.peerIk.AttackerKnows (runTraceN ks ss) := by
  obtain ⟨_, _, hstored⟩ := trStateStoredAt_of_mem_availableStatesKeygen hst
  obtain ⟨hPeerK, hMyK, ⟨_, _, honM, _, hMe, hmy⟩, ⟨_, _, honP, _, hPeer, hpeer⟩⟩ :=
    Symbolic.Swarm.CREF.TR.RecvDecStep.trState_ik_of_reachable hreach hstored
  have hno := noCorruptIdReg_runTraceN ks hnc
  have hInv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach
  cases honM with
  | false => exact absurd hMe (hno _ _ _ _)
  | true =>
    cases honP with
    | false => exact absurd hPeer (hno _ _ _ _)
    | true =>
      obtain ⟨_, ⟨t₁, hs₁, _, _⟩, hik₁, _⟩ := hInv.irHonest _ _ _ _ hMe
      obtain ⟨_, ⟨t₂, hs₂, _, _⟩, hik₂, _⟩ := hInv.irHonest _ _ _ _ hPeer
      exact ⟨⟨t₁, by rw [hmy, hik₁, hs₁]; rfl⟩, ⟨t₂, by rw [hpeer, hik₂, hs₂]; rfl⟩, hMyK, hPeerK⟩

theorem macKdfSafe_kg_trunc8_inv_strong (ks : KeygenSetup) (ss : List Step) (inp₀ : DY.Bytes)
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hknows : (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss)) :
    inp₀.AttackerKnows (runTraceN ks ss) ∨
    ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m pqMsg : DY.Bytes)
      (t_s : Nat) (st_s : TRState),
      inp₀ = hmac (trMsgKeys pqSalt seed).macKey
        (DY.Concat.concat myIk (DY.Concat.concat peerIk
          (trHonestWireMsg (DY.DiffieHellman.dhPk a) ns pn
            (DY.SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey
              (trMsgKeys pqSalt seed).iv m) pqMsg))) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      (DY.Concat.concat
        (trHonestWireMsg (DY.DiffieHellman.dhPk a) ns pn
          (DY.SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey
            (trMsgKeys pqSalt seed).iv m) pqMsg)
        (DY.Trunc.trunc8 inp₀)).AttackerKnows (runTraceN ks ss) ∧
      a = randTerm t_s 32 ∧ st_s ∈ availableStatesKeygen ks (runTraceN ks ss) ∧
      st_s.myIk = myIk ∧ st_s.peerIk = peerIk ∧ (kdfCk st_s.cks).2 = seed :=
  ((Symbolic.Swarm.CREF.TR.G1.truncSafeStrong_trunc8_iff inp₀).mp
    (Symbolic.Swarm.CREF.TR.G1.truncSafeStrong_of_attackerKnows_reachable hreach hknows)).elim .inl
    fun ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, _, _, st_s, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      .inr ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, st_s, h1, h2, h3, h4,
        mem_availableStatesKeygen_of_trStateStoredAt ks ss h5, h6, h7, h8⟩

private theorem kdfExtract_ak_of_shape_concat {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace} (hreach : T.Reachable reachability)
    {s i a b c : DY.Bytes} (hknows : (DY.KdfExtract.kdfExtract s i).AttackerKnows T)
    (hsh : (gamma' interp S g i).shape =
      DY.Concat.concat (gamma' interp S g a).shape
        (DY.Concat.concat (gamma' interp S g b).shape (gamma' interp S g c).shape))
    (hwr2 : ∀ t₁,
      i = DY.Concat.concat t₁ (DY.Concat.concat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
        (DY.Libsignal.TripleRatchet.litByte 0x02)) ∨
      i = DY.Concat.concat t₁ (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel
        (DY.Libsignal.TripleRatchet.litByte 0x02)) ∨
      i = DY.Concat.concat t₁ (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel
        (DY.Libsignal.TripleRatchet.litByte 0x03)) → False) : s.AttackerKnows T := by
  rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidTR_of_attackerKnows_reachable hreach hknows with
    ⟨h, _⟩ | ⟨h0, _⟩ | h0 | hwr1 | ⟨t₁, h3⟩
  · exact h
  · rw [h0] at hsh; unfold litByte at hsh
    rw [shape_literalToBytes] at hsh; exact absurd hsh (literal_ne_concat _ _ _)
  · rw [h0] at hsh; unfold litByte at hsh
    rw [shape_literalToBytes] at hsh; exact absurd hsh (literal_ne_concat _ _ _)
  · rw [hwr1, shape_concat_tr] at hsh; have h2 := (concat_injective hsh).2
    unfold litByte at h2; rw [shape_literalToBytes] at h2
    exact absurd h2 (literal_ne_concat _ _ _)
  · exact absurd h3 (hwr2 t₁)

theorem hmac_wire_attackerKnows_inv_memo_of_kdf {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace} (hreach : T.Reachable reachability)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    (hparse₀ : DY.Libsignal.TripleRatchet.parseTrSignalMsg t₀ = some msg₀)
    {salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes}
    (hseed_kdf : ∃ ck₁ : DY.Bytes,
      seed₁ = DY.KdfExtract.kdfExtract ck₁ (DY.Libsignal.TripleRatchet.litByte 0x01))
    (hinp_ak : inp₀.AttackerKnows T)
    (hsh : (gamma' interp S g inp₀).shape =
      (gamma' interp S g
        (hmac (trMsgKeys salt₁ seed₁).macKey
          (DY.Concat.concat peerIk (DY.Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes,
      salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T ∧
      (gamma' interp S g salt₀).shape = (gamma' interp S g salt₁).shape ∧
      (gamma' interp S g seed₀).shape = (gamma' interp S g seed₁).shape ∧
      (∀ e ∈ (gamma' interp S g seed₀).memo, e ∈ (gamma' interp S g inp₀).memo) := by
  obtain ⟨x₀, _, _, hpack, _, _, _⟩ := parseTrSignalMsg_unpack_c hparse₀
  have hpack_wire : msg₀.wire = DY.TrWire.trWireMsg x₀.version x₀.senderRatchetKey
      x₀.counter x₀.previousCounter x₀.ciphertext x₀.pqRatchet x₀.encodingVariation := hpack
  obtain ⟨s₀, i₀, hs₀_sh, hi₀_sh, hinp_eq⟩ := kdfExtract_shape_eq_inv_c interp S g hsh
  rw [shape_concat_tr, shape_concat_tr] at hi₀_sh
  have hs₀_ak := kdfExtract_ak_of_shape_concat hreach (hinp_eq ▸ hinp_ak) hi₀_sh fun _ h => by
    rcases h with h | h | h <;> {
      rw [h, shape_concat_tr, shape_concat_tr] at hi₀_sh
      have h3 := (concat_injective (concat_injective hi₀_sh).2).2
      unfold litByte at h3; rw [shape_literalToBytes, hpack_wire, shape_trWireMsg_tr] at h3
      exact literal_ne_trWireMsg _ _ _ _ _ _ _ _ h3 }
  obtain ⟨prk₀, info₂₀, hprk₀_sh, hinfo₂₀_sh, hs₀_eq⟩ := kdfExtract_shape_eq_inv_c interp S g hs₀_sh
  rw [shape_concat_tr, shape_concat_tr] at hinfo₂₀_sh
  have hprk₀_ak := kdfExtract_ak_of_shape_concat hreach (hs₀_eq ▸ hs₀_ak) hinfo₂₀_sh fun _ h => by
    rcases h with h | h | h <;> {
      rw [h, shape_concat_tr, shape_concat_tr] at hinfo₂₀_sh
      have h2 := (concat_injective (concat_injective hinfo₂₀_sh).2).1
      unfold pqxdhLabel lit at h2; rw [shape_literalToBytes, shape_literalToBytes] at h2
      first | exact lit_whisperRatchet_ne_whisperMessageKeys h2 | exact pqxdhLabel_ne_whisperMessageKeys h2 }
  obtain ⟨salt₀, seed₀, hsalt₀_sh, hseed₀_sh, hprk₀_eq⟩ := kdfExtract_shape_eq_inv_c interp S g hprk₀_sh
  obtain ⟨ck₁, hseed₁_eq⟩ := hseed_kdf
  have hseed₀_kdf : (gamma' interp S g seed₀).shape = DY.KdfExtract.kdfExtract (gamma' interp S g ck₁).shape
      (gamma' interp S g (litByte 0x01)).shape := by rw [hseed₀_sh, hseed₁_eq, shape_kdfExtract_tr]
  have hss : salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T := by
    rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidTR_of_attackerKnows_reachable hreach (hprk₀_eq ▸ hprk₀_ak) with
      h | ⟨h0, _⟩ | h0 | hwr | ⟨_, hwr | hwr | hwr⟩
    · exact h
    all_goals first
      | (rw [h0] at hseed₀_kdf; unfold litByte at hseed₀_kdf
         rw [shape_literalToBytes] at hseed₀_kdf; exact absurd hseed₀_kdf (literal_ne_kdfExtract _ _ _))
      | (rw [hwr, shape_concat_tr] at hseed₀_kdf; exact absurd hseed₀_kdf (concat_ne_kdfExtract _ _ _ _))
  exact ⟨salt₀, seed₀, hss.1, hss.2, hsalt₀_sh, hseed₀_sh, fun e he => by
    rw [hinp_eq, hs₀_eq]
    exact memo_mem_of_kdfExtract_left interp S g _ _
      (memo_mem_of_kdfExtract_left interp S g _ _ (hprk₀_eq ▸ memo_mem_of_kdfExtract_right interp S g _ _ he))⟩

private theorem spStateRkK_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : TRState} (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    SpStateRkK (·.AttackerKnows (runTraceN ks ss)) (LoggedIkmRk (runTraceN ks ss)) (runTraceN ks ss).length st :=
  spStateRkK_of_mem_availableStates (r₀ := dummySetupOfKg ks) (traceOkRK_runTraceN ks ss hnc) (mem_availableStates_dummy_of_kg hst)

theorem spineRkK_recvSeed_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes}
    (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss))
    (hpk : msg.ratchetKey.AttackerKnows (runTraceN ks ss))
    (hseed : DY.Libsignal.Composed.Refinement.recvSeed st msg = some seed) :
    SpineRkK (·.AttackerKnows (runTraceN ks ss)) (LoggedIkmRk (runTraceN ks ss)) false seed :=
  spineRkK_of_recvSeed (spStateRkK_runTraceN hnc hst) (attackerKnows_x25519Key hpk) hseed

theorem spineRkK_of_skippedKeyStored_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hreach : (runTraceN ks ss).Reachable reachability)
    {s : SessionInfo} {pk mkSeed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : (runTraceN ks ss).EventLoggedAt (TREvent.SkippedKeyStored s pk n mkSeed rIdx srcIdx) skIdx) :
    SpineRkK (·.AttackerKnows (runTraceN ks ss)) (LoggedIkmRk (runTraceN ks ss)) false mkSeed := by
  have hprov := Symbolic.Swarm.CREF.TR.RecvDecStep.provEvTR_reachable hreach s pk n mkSeed rIdx srcIdx skIdx hlog
  rcases hprov.2.2 with ⟨_, _, _, _, _, hst_src, _, hrc, hcmk⟩ | ⟨p_src, st_src, c₀, hst_src, hsinf, hinit, hc₀_mem, hrk₀, hrIdx₀, hlt⟩
  · rw [(Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcmk).1]
    exact .ckStep2 (spineRkK_chainKeyAt _ (spineRkK_recvChainFor
      (spStateRkK_runTraceN hnc (mem_availableStatesKeygen_of_trStateStoredAt ks ss hst_src))
      (attackerKnows_x25519Key hprov.1) hrc))
  · have hrIdx2 := rIdx_eq_two_of_provB hreach hlog hst_src hc₀_mem hrk₀ hlt
    have hInv := Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach
    obtain ⟨_, _, _, ⟨_, ikm₁, dh₁₁, hses₁, _, _, hrecv₁⟩, _⟩ := hInv.stateOK p_src st_src srcIdx hst_src
    obtain ⟨_, _, _, ck₀₁, hroot₁, hck₁⟩ := hrecv₁ c₀ hc₀_mem
    obtain ⟨_, _, _, ikm₂, dh₁₂, ck₀₂, hses₂, hroot₂, hmk⟩ := hInv.eventOK _ ⟨skIdx, hlog⟩
    obtain ⟨hikm_eq, hdh_eq⟩ := spb_compSessionAt_resp_ikm_dh_eq (hsinf ▸ hses₁) hses₂ (hsinf ▸ hinit)
    have hck₀_eq : ck₀₂ = ck₀₁ := by
      rw [hrIdx₀, hrIdx2] at hroot₁; rw [hrIdx2] at hroot₂
      dsimp only [Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1] at hroot₁ hroot₂
      rw [hroot₁, hroot₂, hikm_eq, hdh_eq]
    have hc₀_sp := (spStateRkK_runTraceN hnc (mem_availableStatesKeygen_of_trStateStoredAt ks ss hst_src)).recv c₀ hc₀_mem
    rw [hck₁] at hc₀_sp; rw [hmk, hck₀_eq]
    exact .ckStep2 (spineRkK_chainKeyAt _ (spineRkK_of_chainKeyAt c₀.index.toNat hc₀_sp))

theorem honestSkelUniq_of_good_runTraceN (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ks : KeygenSetup} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hKem32 : AliceKemLen32 interp S g (runTraceN ks ss))
    {st_s : TRState} {mkSeed : DY.Bytes}
    (hst_s : st_s ∈ availableStatesKeygen ks (runTraceN ks ss))
    (hgood : Good (runTraceN ks ss) mkSeed)
    (hsh : (gamma' interp S g (kdfCk st_s.cks).2).shape = (gamma' interp S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed := by
  let T := runTraceN ks ss
  obtain ⟨p_s, i_s, hst_s_at⟩ := trStateStoredAt_of_mem_availableStatesKeygen hst_s
  obtain ⟨rk1, k, j, hcks, hrk⟩ := Symbolic.Swarm.CREF.TR.G1.stCksIsCreateChain_of_stored hreach hst_s_at
  have hckOut : Symbolic.Swarm.CREF.TR.G1.Spine.ckOut true
      (DY.Libsignal.TripleRatchet.chainKeyAt (DY.Libsignal.TripleRatchet.createChain rk1 k st_s.dhs).2 j) =
      (kdfCk st_s.cks).2 := by rw [← hcks]; rfl
  have hRootTwin : Symbolic.Swarm.CREF.TR.G1.Spine.RootTwinStmt interp S g T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.rootTwin interp S g hreach hKem32
      (Symbolic.Swarm.CREF.TR.G1.Spine.rkTwin interp S g hreach
        (Symbolic.Swarm.CREF.TR.G1.Spine.aliceBobTwin_of_reachable interp S g hreach hKem32))
  rw [← hckOut]
  exact Symbolic.Swarm.CREF.TR.G1.Spine.twin_root interp S g hreach hRootTwin
    (.inl ⟨p_s, st_s, i_s, j, hst_s_at, hcks, rk1, k, rfl, hrk⟩) j true hgood
    (fun _ he => he) (fun _ he => he) (hckOut.symm ▸ hsh)

end Symbolic.Proofs.DyWP.TraceWP
