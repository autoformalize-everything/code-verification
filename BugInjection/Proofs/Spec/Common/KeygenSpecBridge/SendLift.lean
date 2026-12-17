/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase

/-!
# Direct Keygen Send-Collision Refutation & Non-Valid-Recv `SpecHalf` Lift (Blocks 2–3)

Proves:
1. `not_memoCollisionOnKeygen_send_lt32_of_noPriorSendRecv` and
   `not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv`: for any `keygen`-bootstrapped prefix
   `evs₁Kg` with no prior exit-0 `.send` or exit-0 `.recv` event, every attacker-unknown
   `assumedInjectiveKg` memo entry in `prefixTermsKeygen` has byte length `≥ 32`, directly refuting
   `NextEventCollidesKeygen` for any `.send` event whose plaintext has length `< 32`.
2. `checkCollisionFreeTraceKg` and `not_collisionAfterExplainedPrefixKeygen_of_check`: computable
   checker refuting `CollisionAfterExplainedPrefixKeygen` for traces without valid `.recv` or
   post-send/recv `.send`.
3. `specHalfKeygen_of_legacy_noValidRecv`: turnkey lift from legacy
   `cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0` to
   `(cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH
  (BundleHandles PQXDHState PQXDHEvent agree aliceAgreement encodeEC encodeKEM pqxdhIkm pqxdhKdf
   serializedIk)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire preKeyBundleByteLength)
open DY.Libsignal.TripleRatchet (TREvent TRState createChain initAliceState)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics Step StepsWF VisEntry VisEventKind aliceDraws aliceVis exposures
   gamma gamma' kyberKey lastSent randTerm received rngEntry runSteps stepView)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg CliEventKg CollisionAfterExplainedPrefixKeygen ExplainsKeygen
   ExternContractsHoldKeygen GhostAndSemMatchKeygenSetup GhostWFKeygen KeygenBoot KeygenSetup
   KeygenSetupWF MatchesEventsAtKeygen MemoCollisionOnKeygen NextEventCollidesKeygen
   RealPrimsMatchKg assumedInjectiveKg invertEntryKg plaintextTermsKg prefixTermsKeygen
   principalTermsKeygen ptEntryAtKg realOpaqueSem runTraceN setupRandomsAtN setupTraceN)
open Symbolic.BugInjection
  (KeygenFitsPinned PQXDHSpqrSetup cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (NetAt.baseAttackerKnows at?_append_cases baseAttackerKnows_append_cEv
   baseAttackerKnows_append_ev baseAttackerKnows_append_net baseAttackerKnows_append_rnd
   baseAttackerKnows_append_st baseAttackerKnows_append_trEv baseAttackerKnows_append_trSt
   kemPkInvert_eq_some)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr1 setupTr2 setupTr3 setupTr4 setupTr5)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_append runSteps_le step_le_next)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy appendGenPq appendGenSpk checkEventsCompat setupRandomsAtN_eq
   setupTr4_length setupTr5_length setupTraceNExplicit setupTraceN_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (CEvE TREvE TRStE aliceStart_newRandoms aliceStart_run_shape appendGenPq_len appendGenSpk_len
   expose_step_cases exposures_kind_leak getKey_run_cases run_bind_some run_bind_tr_eq
   run_getKey_some run_guardTrace_some run_logEvent_eq run_receiveMessage_some run_sendMessage_eq
   stepIn_next_eq stepIn_ok_exists stepsWF_append)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (MemoInv gamma'_randTerm_nz memoInv_agree memoInv_attackerKnows memoInv_concat
   memoInv_createChain memoInv_dhPk memoInv_encodeEC memoInv_encodeKEM memoInv_kemEncap
   memoInv_kemPk memoInv_literalToBytes memoInv_normalizeX25519Key memoInv_of_dhPk
   memoInv_of_kemPk memoInv_pqxdhIkm memoInv_pqxdhKdf memoInv_rand memoInv_serializedIk
   memoInv_sign memoInv_spqrInit memoInv_vk not_nextEventCollidesKeygen_init
   not_nextEventCollidesKeygen_keygen not_nextEventCollidesKeygen_recv_nonV4
   not_nextEventCollidesKeygen_recv_rejected serialize_localTR_memo_fields
   serialize_pqxdh_memo_elim trStateFields)

/-! ## 1. `MemoGe32` Invariant on Keygen Traces -/

section MemoGe32Sec

private abbrev MemoGe32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (u : DY.Bytes) : Prop :=
  MemoInv interp S g tr (fun x => 32 ≤ x.2.2.length) u

private abbrev hGe32 : ∀ x : DY.Bytes × DY.Bytes × HwBytes, x.2.2.length = 32 → 32 ≤ x.2.2.length :=
  fun _ h => by omega

private abbrev hGe1568 : ∀ x : DY.Bytes × DY.Bytes × HwBytes,
    x.2.2.length = 1568 → 32 ≤ x.2.2.length :=
  fun _ h => by omega

private def TrMemoGe32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (trN tr_k : ExecTrace) : Prop :=
  (∀ m, tr_k.BaseAttackerKnows m → MemoGe32 interp S g trN m) ∧
  (∀ i ls, tr_k.getLocalStateAt TRState i = some ls →
    ∀ f ∈ trStateFields ls.state, MemoGe32 interp S g trN f) ∧
  (∀ i ls, tr_k.getLocalStateAt PQXDHState i = some ls → MemoGe32 interp S g trN ls.state.sk) ∧
  (∀ i s pk n seed rIdx srcIdx,
    tr_k.getEventAt TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
    MemoGe32 interp S g trN seed) ∧
  (∀ i p ikPk vk hon,
    tr_k.getEventAt PQXDHEvent i = some (.IdentityRegistered p ikPk vk hon) →
    MemoGe32 interp S g trN ikPk)

private theorem trMemoGe32_getMessageSentAt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr_k : ExecTrace}
    (h : TrMemoGe32 interp S g trN tr_k) {i : Nat} {m : DY.Bytes}
    (hm : tr_k.getMessageSentAt i = some m) :
    MemoGe32 interp S g trN m := by
  rw [DY.Trace.getMessageSentAt_eq_1] at hm
  cases hat : (tr_k.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at hm; cases hm
  | some e =>
    rw [hat] at hm; injection hm with hm; subst hm
    exact h.1 e.msg (NetAt.baseAttackerKnows hat)

/-! ### 1a. `TrMemoGe32` Preservation Across Appends and Setup -/

private theorem trMemoGe32_append_gen {E : Type} [ExecTraceTypes.Has E]
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr : ExecTrace}
    (e : E) (h : TrMemoGe32 interp S g trN tr)
    (hBase : ∀ b, (tr.append e).BaseAttackerKnows b → MemoGe32 interp S g trN b)
    (hTrSt : ∀ ls x, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) = some x →
      some x.st = some ls → ∀ f ∈ trStateFields ls.state, MemoGe32 interp S g trN f :=
      by intro _ _ hp; cases hp)
    (hPqSt : ∀ ls x, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) = some x →
      some x.st = some ls → MemoGe32 interp S g trN ls.state.sk :=
      by intro _ _ hp; cases hp)
    (hTrEv : ∀ s pk n seed rIdx srcIdx x,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some x →
      some x.ev = some (.SkippedKeyStored s pk n seed rIdx srcIdx) → MemoGe32 interp S g trN seed :=
      by intro _ _ _ _ _ _ _ hp; cases hp)
    (hPqEv : ∀ p ikPk vk hon x,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some x →
      some x.ev = some (.IdentityRegistered p ikPk vk hon) → MemoGe32 interp S g trN ikPk :=
      by intro _ _ _ _ _ hp; cases hp) :
    TrMemoGe32 interp S g trN (tr.append e) := by
  refine ⟨hBase, ?_, ?_, ?_, ?_⟩
  · intro i ls hls; unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append e).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · exact hTrSt ls x hp (by simpa using hls)
  · intro i ls hls; unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append e).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · exact hPqSt ls x hp (by simpa using hls)
  · intro i s pk n seed rIdx srcIdx hev; rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append e).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · exact hTrEv s pk n seed rIdx srcIdx x hp hev
  · intro i p ikPk vk hon hev; rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append e).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i p ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · exact hPqEv p ikPk vk hon x hp hev

private theorem trMemoGe32_append_rnd {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (n : Nat) (h : TrMemoGe32 i S g trN tr) :
    TrMemoGe32 i S g trN (tr.append (RndE n)) :=
  trMemoGe32_append_gen (RndE n) h (fun m hm => h.1 m ((baseAttackerKnows_append_rnd tr n m).mp hm))

private theorem trMemoGe32_append_pqEv {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (ev : PQXDHEvent) (h : TrMemoGe32 i S g trN tr)
    (hid : ∀ p ikPk vk hon, ev = .IdentityRegistered p ikPk vk hon → MemoGe32 i S g trN ikPk :=
      by intro _ _ _ _ hc; cases hc) :
    TrMemoGe32 i S g trN (tr.append (EvE ev)) :=
  trMemoGe32_append_gen (EvE ev) h (fun m hm => h.1 m ((baseAttackerKnows_append_ev tr ev m).mp hm))
    (hPqEv := fun p ikPk vk hon x hp hev => by
      have hx : x = EvE ev := (Option.some.inj (hp : some (EvE ev) = some x)).symm
      subst hx; exact hid p ikPk vk hon (Option.some.inj hev))

private theorem trMemoGe32_append_cEv {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (ev : ComposedEvent) (h : TrMemoGe32 i S g trN tr) :
    TrMemoGe32 i S g trN (tr.append (CEvE ev)) :=
  trMemoGe32_append_gen (CEvE ev) h (fun m hm => h.1 m ((baseAttackerKnows_append_cEv tr ev m).mp hm))

private theorem trMemoGe32_append_trEv_nonSkipped {i : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr : ExecTrace} (ev : TREvent)
    (hns : ∀ s pk n seed rIdx srcIdx, ev ≠ .SkippedKeyStored s pk n seed rIdx srcIdx)
    (h : TrMemoGe32 i S g trN tr) :
    TrMemoGe32 i S g trN (tr.append (TREvE ev)) :=
  trMemoGe32_append_gen (TREvE ev) h (fun m hm => h.1 m ((baseAttackerKnows_append_trEv tr ev m).mp hm))
    (hTrEv := fun s pk n seed rIdx srcIdx x hp hev => by
      have hx : x = TREvE ev := (Option.some.inj (hp : some (TREvE ev) = some x)).symm
      subst hx; exact absurd (Option.some.inj hev) (hns s pk n seed rIdx srcIdx))

private theorem trMemoGe32_append_net {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} {m : DY.Bytes}
    (h : TrMemoGe32 i S g trN tr) (hm : MemoGe32 i S g trN m) :
    TrMemoGe32 i S g trN (tr.append (NetE m)) :=
  trMemoGe32_append_gen (NetE m) h
    (fun b hb => ((baseAttackerKnows_append_net tr m b).mp hb).elim (· ▸ hm) (h.1 b))

private theorem trMemoGe32_append_pqSt {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (p : Participant) (st : PQXDHState)
    (h : TrMemoGe32 i S g trN tr) (hsk : MemoGe32 i S g trN st.sk) :
    TrMemoGe32 i S g trN (tr.append (StE p st)) :=
  trMemoGe32_append_gen (StE p st) h (fun b hb => h.1 b ((baseAttackerKnows_append_st tr p st b).mp hb))
    (hPqSt := fun ls x hp hls => by
      have hx : x = StE p st := (Option.some.inj (hp : some (StE p st) = some x)).symm
      subst hx; have h' := Option.some.inj hls; subst h'; exact hsk)

private theorem trMemoGe32_append_trSt {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (p : Participant) (st : TRState)
    (h : TrMemoGe32 i S g trN tr) (hf : ∀ f ∈ trStateFields st, MemoGe32 i S g trN f) :
    TrMemoGe32 i S g trN (tr.append (TRStE p st)) :=
  trMemoGe32_append_gen (TRStE p st) h
    (fun b hb => h.1 b ((baseAttackerKnows_append_trSt tr p st b).mp hb))
    (hTrSt := fun ls x hp hls => by
      have hx : x = TRStE p st := (Option.some.inj (hp : some (TRStE p st) = some x)).symm
      subst hx; have h' := Option.some.inj hls; subst h'; exact hf)

private theorem keygenFresh_len_ge32 {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {ts sz : Nat} (hmem : (ts, sz) ∈ setupRandomsAtN ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1) :
    32 ≤ (ks.fresh ts sz).length := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hlenA : ks.coinsA.length = 452 := by have h := hwf.2.2.2.2.1; rw [hnA] at h; exact h
  have hslice32 : ∀ (c : HwBytes) (off : Nat), off + 32 ≤ c.length →
      32 ≤ (DY.Libsignal.Composed.Refinement.clamp
        (DY.Libsignal.Refinement.slice c off 32)).length := fun c off hoff => by
    unfold DY.Libsignal.Composed.Refinement.clamp DY.Libsignal.Refinement.slice
    have hlen : ((c.drop off).take 32).length = 32 := by rw [List.length_take, List.length_drop]; omega
    simp only [hlen, ↓reduceIte, List.length_mapIdx]; omega
  have hslice64 : ∀ (c : HwBytes) (off : Nat), off + 64 ≤ c.length →
      32 ≤ (DY.Libsignal.Refinement.slice c off 64).length := fun c off hoff => by
    unfold DY.Libsignal.Refinement.slice; rw [List.length_take, List.length_drop]; omega
  have hstride64 : ∀ (c : HwBytes) (off : Nat),
      32 ≤ (DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes c off 64).length := fun c off => by
    unfold DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes
    rw [List.length_map, List.length_range]; decide
  rcases hnB with hnB0 | hnB1
  · have hlenB : ks.coinsB.length = 452 := by have h := hwf.2.2.2.2.2; rw [hnB0] at h; exact h
    rw [setupRandomsAtN_eq ks (withOpk := false) hNe hnA (by simp [hnB0])] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh, hnB0,
        DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkNonce,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce,
        Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte] <;>
      first | exact hslice32 _ _ (by omega) | exact hslice64 _ _ (by omega) | exact hstride64 _ _
  · have hlenB : ks.coinsB.length = 804 := by have h := hwf.2.2.2.2.2; rw [hnB1] at h; exact h
    rw [setupRandomsAtN_eq ks (withOpk := true) hNe hnA (by simp [hnB1])] at hmem
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh, hnB1,
        DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkNonce,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce,
        DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed,
        DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce,
        Nat.mul_one, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte] <;>
      first | exact hslice32 _ _ (by omega) | exact hslice64 _ _ (by omega) | exact hstride64 _ _

private theorem trMemoGe32_appendGenSpk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (hc : ExternContractsHoldKeygen interp)
    (p : Participant) (idTerm : DY.Bytes) (h : TrMemoGe32 interp S g trN tr)
    (hid : MemoGe32 interp S g trN idTerm)
    (h0 : MemoGe32 interp S g trN (randTerm tr.length 32))
    (h1 : MemoGe32 interp S g trN (randTerm (tr.length + 1) 64)) :
    TrMemoGe32 interp S g trN (appendGenSpk tr p idTerm) :=
  let hspk := memoInv_dhPk hc hGe32 h0
  trMemoGe32_append_net (trMemoGe32_append_net (trMemoGe32_append_pqSt _ _
    (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h))) h0) hspk)
    (memoInv_sign hid h1 (memoInv_encodeEC hspk))

private theorem trMemoGe32_appendGenPq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (p : Participant) (idTerm : DY.Bytes)
    (h : TrMemoGe32 interp S g trN tr) (hid : MemoGe32 interp S g trN idTerm)
    (h0 : MemoGe32 interp S g trN (randTerm tr.length 64))
    (h1 : MemoGe32 interp S g trN (randTerm (tr.length + 1) 64)) :
    TrMemoGe32 interp S g trN (appendGenPq tr p idTerm) :=
  let hpq := memoInv_kemPk h0
  trMemoGe32_append_net (trMemoGe32_append_net (trMemoGe32_append_pqSt _ _
    (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h))) h0) hpq)
    (memoInv_sign hid h1 (memoInv_encodeKEM hpq))

private theorem trMemoGe32_setup {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {ks : KeygenSetup} {g : Ghost} {trN : ExecTrace}
    (hc : ExternContractsHoldKeygen interp) (hwf : KeygenSetupWF ks)
    (hgas : GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks S g)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1) :
    TrMemoGe32 interp S g trN (setupTraceN ks) := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hr : ∀ ts sz, (ts, sz) ∈ setupRandomsAtN ks → MemoGe32 interp S g trN (randTerm ts sz) :=
    fun ts sz hmem => memoInv_rand fun _ => by
      rw [hgas.1 (ts, sz) hmem]; exact keygenFresh_len_ge32 hwf hmem hnA hnB
  have hnil : TrMemoGe32 interp S g trN Trace.nil :=
    ⟨fun _ hm => by simp [DY.Trace.BaseAttackerKnows_eq_1] at hm,
     fun _ _ hls => by unfold DY.ExecTrace.getLocalStateAt at hls; simp [DY.Trace.at?] at hls,
     fun _ _ hls => by unfold DY.ExecTrace.getLocalStateAt at hls; simp [DY.Trace.at?] at hls,
     fun _ _ _ _ _ _ _ hev => by rw [DY.Trace.getEventAt_eq_1] at hev; simp [DY.Trace.at?] at hev,
     fun _ _ _ _ _ hev => by rw [DY.Trace.getEventAt_eq_1] at hev; simp [DY.Trace.at?] at hev⟩
  have h4 : ∀ (hr0 : MemoGe32 interp S g trN (randTerm 0 32))
      (hr5 : MemoGe32 interp S g trN (randTerm 5 32))
      (hr10 : MemoGe32 interp S g trN (randTerm 10 32))
      (hr11 : MemoGe32 interp S g trN (randTerm 11 64))
      (hr16 : MemoGe32 interp S g trN (randTerm 16 64))
      (hr17 : MemoGe32 interp S g trN (randTerm 17 64)),
      TrMemoGe32 interp S g trN (setupTr4 ks.alice ks.bob) := fun hr0 hr5 hr10 hr11 hr16 hr17 => by
    have h1 : TrMemoGe32 interp S g trN (setupTr1 ks.alice) := trMemoGe32_append_pqSt _ _
      (trMemoGe32_append_net (trMemoGe32_append_net
        (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ hnil)
          (fun _ _ _ _ h => by injection h with _ hik; subst hik; exact memoInv_dhPk hc hGe32 hr0))
        (memoInv_dhPk hc hGe32 hr0)) (memoInv_vk hr0)) hr0
    have h2 : TrMemoGe32 interp S g trN (setupTr2 ks.alice ks.bob) := trMemoGe32_append_pqSt _ _
      (trMemoGe32_append_net (trMemoGe32_append_net
        (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ h1)
          (fun _ _ _ _ h => by injection h with _ hik; subst hik; exact memoInv_dhPk hc hGe32 hr5))
        (memoInv_dhPk hc hGe32 hr5)) (memoInv_vk hr5)) hr5
    have h3 : TrMemoGe32 interp S g trN (setupTr3 ks.alice ks.bob) :=
      trMemoGe32_append_net (trMemoGe32_append_net (trMemoGe32_append_pqSt _ _
        (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h2))) hr10)
        (memoInv_dhPk hc hGe32 hr10)) (memoInv_sign hr5 hr11 (memoInv_encodeEC (memoInv_dhPk hc hGe32 hr10)))
    exact trMemoGe32_append_net (trMemoGe32_append_net (trMemoGe32_append_pqSt _ _
      (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h3))) hr16)
      (memoInv_kemPk hr16)) (memoInv_sign hr5 hr17 (memoInv_encodeKEM (memoInv_kemPk hr16)))
  rcases hnB with hnB0 | hnB1
  · have hr' : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64),
        (22, 32), (23, 64), (28, 64), (29, 64)],
        MemoGe32 interp S g trN (randTerm p.1 p.2) := fun p hp =>
      hr p.1 p.2 (by rw [setupRandomsAtN_eq ks (withOpk := false) hNe hnA (by simp [hnB0])]; simpa using hp)
    rw [setupTraceN_eq_explicit ks (withOpk := false) hNe hnA (by simp [hnB0])]; unfold setupTraceNExplicit
    have h4' := h4 (hr' (0, 32) (by decide)) (hr' (5, 32) (by decide)) (hr' (10, 32) (by decide))
      (hr' (11, 64) (by decide)) (hr' (16, 64) (by decide)) (hr' (17, 64) (by decide))
    have hlen4 := setupTr4_length ks.alice ks.bob
    have hspkA := trMemoGe32_appendGenSpk hc ks.alice (randTerm 0 32) h4' (hr' (0, 32) (by decide))
      (by rw [hlen4]; exact hr' (22, 32) (by decide)) (by rw [hlen4]; exact hr' (23, 64) (by decide))
    have hlenA : (appendGenSpk (setupTr4 ks.alice ks.bob) ks.alice (randTerm 0 32)).length = 28 := by
      rw [appendGenSpk_len, hlen4]
    exact trMemoGe32_appendGenPq ks.alice (randTerm 0 32) hspkA (hr' (0, 32) (by decide))
      (by rw [hlenA]; exact hr' (28, 64) (by decide)) (by rw [hlenA]; exact hr' (29, 64) (by decide))
  · have hr' : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64),
        (22, 32), (26, 64), (27, 64), (32, 32), (33, 64), (38, 64), (39, 64)],
        MemoGe32 interp S g trN (randTerm p.1 p.2) := fun p hp =>
      hr p.1 p.2 (by rw [setupRandomsAtN_eq ks (withOpk := true) hNe hnA (by simp [hnB1])]; simpa using hp)
    rw [setupTraceN_eq_explicit ks (withOpk := true) hNe hnA (by simp [hnB1])]; unfold setupTraceNExplicit
    have h4' := h4 (hr' (0, 32) (by decide)) (hr' (5, 32) (by decide)) (hr' (10, 32) (by decide))
      (hr' (11, 64) (by decide)) (hr' (16, 64) (by decide)) (hr' (17, 64) (by decide))
    have h5' : TrMemoGe32 interp S g trN (setupTr5 ks.alice ks.bob) :=
      trMemoGe32_append_net (trMemoGe32_append_pqSt _ _
        (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ h4')) (hr' (22, 32) (by decide)))
        (memoInv_dhPk hc hGe32 (hr' (22, 32) (by decide)))
    have hlen5 := setupTr5_length ks.alice ks.bob
    have hotB := trMemoGe32_appendGenPq ks.bob (randTerm 5 32) h5' (hr' (5, 32) (by decide))
      (by rw [hlen5]; exact hr' (26, 64) (by decide)) (by rw [hlen5]; exact hr' (27, 64) (by decide))
    have hlenOt : (appendGenPq (setupTr5 ks.alice ks.bob) ks.bob (randTerm 5 32)).length = 32 := by
      rw [appendGenPq_len, hlen5]
    have hspkA := trMemoGe32_appendGenSpk hc ks.alice (randTerm 0 32) hotB (hr' (0, 32) (by decide))
      (by rw [hlenOt]; exact hr' (32, 32) (by decide)) (by rw [hlenOt]; exact hr' (33, 64) (by decide))
    have hlenSpkA : (appendGenSpk (appendGenPq (setupTr5 ks.alice ks.bob) ks.bob (randTerm 5 32))
        ks.alice (randTerm 0 32)).length = 38 := by rw [appendGenSpk_len, hlenOt]
    exact trMemoGe32_appendGenPq ks.alice (randTerm 0 32) hspkA (hr' (0, 32) (by decide))
      (by rw [hlenSpkA]; exact hr' (38, 64) (by decide)) (by rw [hlenSpkA]; exact hr' (39, 64) (by decide))

/-! ### 1b. Step Preservation for `TrMemoGe32` -/

private theorem trMemoGe32_invisible {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} :
    ∀ {ss : List Step} {tr_k : ExecTrace},
      (∀ x ∈ ss, x.cls = .invisible) → StepsWF ss tr_k → runSteps ss tr_k ≤ trN →
      TrMemoGe32 interp S g trN tr_k → TrMemoGe32 interp S g trN (runSteps ss tr_k)
  | [], _, _, _, _, h => h
  | s :: ss, tr_k, hinv, hwf, hle, h => by
    have hs_inv := hinv s (List.mem_cons_self ..)
    cases s with
    | network m =>
      simp only [StepsWF] at hwf
      have hle_k : tr_k ≤ trN :=
        DY.Trace.le_trans _ _ _ (step_le_next _ _) (DY.Trace.le_trans _ _ _ (runSteps_le ss _) hle)
      have hnext : (Step.network m).next tr_k = tr_k.append (NetE m) := by
        unfold Step.next; dsimp only [Step.toInput]
        rw [stepIn_next_eq]; exact (run_sendMessage_eq m tr_k).2
      rw [runSteps, hnext] at hle ⊢; rw [hnext] at hwf
      exact trMemoGe32_invisible (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hwf.2.2 hle
        (trMemoGe32_append_net h (memoInv_attackerKnows hle_k h.1 hwf.1))
    | _ => simp [Step.cls] at hs_inv

private theorem trMemoGe32_aliceStart {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr_k : ExecTrace} (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp) {a b : Participant} {idStateIdx regIdxB : Nat}
    {hb : BundleHandles} (hinv : TrMemoGe32 interp S g trN tr_k)
    (hok : (Step.aliceStart a b idStateIdx regIdxB hb).ok tr_k = true)
    (hpq_len : ∀ pqpk, tr_k.getMessageSentAt hb.pqpk = some pqpk → (gamma interp S g pqpk).length = 1568)
    (hr0 : 32 ≤ (g.σ tr_k.length 32).length) (hr1 : 32 ≤ (g.σ (tr_k.length + 1) 32).length)
    (hr2 : 32 ≤ (g.σ (tr_k.length + 2) 32).length) :
    TrMemoGe32 interp S g trN ((Step.aliceStart a b idStateIdx regIdxB hb).next tr_k) := by
  obtain ⟨ikASk, ikB, vkB, spk, _, pqpk, _, opk, honB, _, _, _, hev1, hev2, hikA, hregB, hspk, _,
    hpq, _, _, _, hopk, htr⟩ := aliceStart_run_shape hok
  dsimp only [aliceAgreement] at htr; rw [htr]
  have hm_ek : MemoGe32 interp S g trN (randTerm tr_k.length 32) := memoInv_rand fun _ => hr0
  have hm_ent : MemoGe32 interp S g trN (randTerm (tr_k.length + 1) 32) := memoInv_rand fun _ => hr1
  have hm_dhs : MemoGe32 interp S g trN (randTerm (tr_k.length + 2) 32) := memoInv_rand fun _ => hr2
  have hm_ikASk := hinv.2.2.1 idStateIdx _ hikA
  have hm_ikB := hinv.2.2.2.2 regIdxB b ikB vkB honB hregB
  have hm_spk := trMemoGe32_getMessageSentAt hinv hspk
  have hm_pqpk := trMemoGe32_getMessageSentAt hinv hpq
  have hm_kem := memoInv_kemEncap hreal hGe1568 hGe32 (hpq_len pqpk hpq) hm_pqpk hm_ent
  have hm_keys := memoInv_pqxdhKdf hGe32 (memoInv_pqxdhIkm
    (dh4 := Option.map (agree · (randTerm tr_k.length 32)) opk)
    (memoInv_agree hc hGe32 hm_spk hm_ikASk) (memoInv_agree hc hGe32 hm_ikB hm_ek)
    (memoInv_agree hc hGe32 hm_spk hm_ek)
    (fun d hd => by
      cases opk with
      | none => cases hd
      | some p =>
        injection hd with hd; subst hd; obtain ⟨oi, _, hoi⟩ := hopk p rfl
        exact memoInv_agree hc hGe32 (trMemoGe32_getMessageSentAt hinv hoi) hm_ek)
    hm_kem.2)
  have hm_cc := memoInv_createChain hc hGe32 hm_keys.1 hm_spk hm_dhs
  refine trMemoGe32_append_trSt a _ (trMemoGe32_append_cEv _ (trMemoGe32_append_trEv_nonSkipped _ hev2
    (trMemoGe32_append_pqEv _ (trMemoGe32_append_net (trMemoGe32_append_net
      (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ hinv)))
      (memoInv_dhPk hc hGe32 hm_ek)) hm_kem.1) (fun _ _ _ _ h => absurd h (hev1 _ _ _ _))))) ?_
  intro f hf
  simp only [trStateFields, initAliceState, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf
  rcases hf with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · exact memoInv_serializedIk (memoInv_dhPk hc hGe32 hm_ikASk)
  · exact memoInv_serializedIk hm_ikB
  · exact hm_cc.1
  · exact hm_dhs
  · exact hm_cc.2
  · exact memoInv_concat (memoInv_dhPk hc hGe32 hm_dhs) hm_keys.1
  · exact memoInv_spqrInit hm_keys.2.2 (memoInv_literalToBytes _)
  · exact hm_spk
  · exact hm_keys.2.1

private theorem trMemoGe32_logSend_pq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr_k : ExecTrace} (ev : PQXDHEvent) (val : DY.Bytes)
    (hnid : ∀ q ikPk vk hon, ev ≠ .IdentityRegistered q ikPk vk hon)
    (hinv : TrMemoGe32 interp S g trN tr_k) (hval : MemoGe32 interp S g trN val) :
    TrMemoGe32 interp S g trN ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage val).run tr_k).2.val := by
  have ⟨h1, h2⟩ := run_logEvent_eq ev tr_k
  rw [run_bind_tr_eq h1 h2, (run_sendMessage_eq val _).2]
  exact trMemoGe32_append_net (trMemoGe32_append_pqEv _ hinv (fun q ikPk vk hon h => absurd h (hnid q ikPk vk hon))) hval

private theorem trMemoGe32_compromise_core {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr_k : ExecTrace}
    (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind) (mkEv : DY.Bytes → PQXDHEvent)
    (hnid : ∀ sk q ikPk vk hon, mkEv sk ≠ .IdentityRegistered q ikPk vk hon)
    (hinv : TrMemoGe32 interp S g trN tr_k) :
    TrMemoGe32 interp S g trN
      ((do let sk ← DY.Libsignal.PQXDH.getKey p idx k; DY.ProtocolEvent.logEvent (mkEv sk);
           DY.Network.sendMessage sk).run tr_k).2.val := by
  rw [DY.Traceful.run_bind]
  have hgk := getKey_run_cases p idx k tr_k
  cases h1 : (DY.Libsignal.PQXDH.getKey p idx k).run tr_k with
  | mk o tr1 =>
    rw [h1] at hgk; dsimp only at hgk
    cases o with
    | none => dsimp only; rw [hgk.1]; exact hinv
    | some sk =>
      dsimp only; rw [hgk.1]
      exact trMemoGe32_logSend_pq (mkEv sk) sk (hnid sk) hinv (hinv.2.2.1 idx _ (hgk.2 sk rfl))

private theorem trMemoGe32_envStep {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr_k : ExecTrace} {s : Step} {ev : EnvEvent}
    {v : List VisEntry} (hinv : TrMemoGe32 interp S g trN tr_k)
    (hEnv : DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks S g tr_k s ev v) :
    TrMemoGe32 interp S g trN (s.next tr_k) ∧ (∀ u ∈ v, u.kind ≠ .send ∧ u.kind ≠ .pt) := by
  have hinvert_vis : ∀ {s' : Step} {lay : DY.Libsignal.Composed.Refinement.VisByteLayout},
      v = invertEntryKg s' tr_k lay → ∀ u ∈ v, u.kind ≠ .send ∧ u.kind ≠ .pt := by
    intro s' lay hv u hu; rw [hv] at hu; unfold invertEntryKg at hu
    cases hls : lastSent tr_k (s'.next tr_k) with
    | none => rw [hls] at hu; cases hu
    | some m =>
      rw [hls] at hu; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hu
      subst hu; exact ⟨by dsimp only; decide, by dsimp only; decide⟩
  have hexpose : ((∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
      (∃ idx, s = .exposeSkipped idx)) → TrMemoGe32 interp S g trN (s.next tr_k) := fun hs => by
    rcases expose_step_cases (tr := tr_k) hs with ⟨_, hnext⟩ | ⟨_, tev, val, hnext, hns, hval⟩
    · rw [hnext]; exact hinv
    · rw [hnext]; refine trMemoGe32_append_net (trMemoGe32_append_trEv_nonSkipped tev hns hinv) ?_
      rcases hval with ⟨me, idx, st, hst, hf⟩ | ⟨idx, si, pk, n, rIdx, srcIdx, hev⟩
      · rcases hf with rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩
        · exact hinv.2.1 idx _ hst _ (by simp [trStateFields])
        · exact hinv.2.1 idx _ hst _ (by simp [trStateFields])
        · exact hinv.2.1 idx _ hst _ (by simp [trStateFields])
        · exact hinv.2.1 idx _ hst _ (by simp [trStateFields])
        · exact hinv.2.1 idx _ hst _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩))
      · exact hinv.2.2.2.1 idx si pk n val rIdx srcIdx hev
  cases ev with
  | leak p k =>
    obtain ⟨_, his, _, hv_eq, _, _, _⟩ := hEnv
    refine ⟨?_, fun u hu => by
      rw [hv_eq] at hu
      cases s <;> simp [DY.Libsignal.Composed.Refinement.Keygen.IsLeakKg] at his <;>
        simp [stepView] at hu
      all_goals (rw [exposures_kind_leak hu]; exact ⟨by decide, by decide⟩)⟩
    cases s with
    | compromiseIK q idx =>
      unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (q, idx) tr_k]
      exact trMemoGe32_compromise_core q idx .identity (fun sk => .CompromisedIK q (DY.DiffieHellman.dhPk sk))
        (fun _ _ _ _ _ h => by cases h) hinv
    | compromiseSPK b idx =>
      unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr_k]
      exact trMemoGe32_compromise_core b idx .signedPrekey (fun sk => .CompromisedSPK b (DY.DiffieHellman.dhPk sk))
        (fun _ _ _ _ _ h => by cases h) hinv
    | compromisePQSPK b idx =>
      unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr_k]
      exact trMemoGe32_compromise_core b idx .pqPrekey (fun sk => .CompromisedPQSPK b (DY.PQKem.kemPk sk))
        (fun _ _ _ _ _ h => by cases h) hinv
    | compromiseOPK b idx =>
      unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr_k]
      dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability]; unfold DY.Libsignal.PQXDH.compromiseOPK
      rw [DY.Traceful.run_bind]; have hgk := getKey_run_cases b idx .oneTimePrekey tr_k
      cases h1 : (DY.Libsignal.PQXDH.getKey b idx .oneTimePrekey).run tr_k with
      | mk o tr1 =>
        rw [h1] at hgk; dsimp only at hgk
        cases o with
        | none => dsimp only; rw [hgk.1]; exact hinv
        | some opk =>
          dsimp only; rw [hgk.1, DY.Traceful.run_bind]; unfold DY.Libsignal.TripleRatchet.guardTrace
          rw [DY.Traceful.run_mk]; split_ifs
          · exact trMemoGe32_logSend_pq _ opk (fun _ _ _ _ h => by cases h) hinv (hinv.2.2.1 idx _ (hgk.2 opk rfl))
          · exact hinv
    | exposeKey me idx comp => exact hexpose (Or.inl ⟨me, idx, comp, rfl⟩)
    | exposeSpqr me idx => exact hexpose (Or.inr (Or.inl ⟨me, idx, rfl⟩))
    | exposeSkipped skIdx => exact hexpose (Or.inr (Or.inr ⟨skIdx, rfl⟩))
    | _ => simp [DY.Libsignal.Composed.Refinement.Keygen.IsLeakKg] at his
  | breakDH =>
    rcases hEnv with ⟨rfl, rfl⟩; refine ⟨?_, fun _ hu => by cases hu⟩
    unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr_k]
    dsimp only [DY.Libsignal.PQXDH.breakDH.reachability]; unfold DY.Libsignal.PQXDH.breakDH
    rw [(run_logEvent_eq _ _).2]; exact trMemoGe32_append_pqEv _ hinv
  | breakKEM =>
    rcases hEnv with ⟨rfl, rfl⟩; refine ⟨?_, fun _ hu => by cases hu⟩
    unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr_k]
    dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability]; unfold DY.Libsignal.PQXDH.breakKEM
    rw [(run_logEvent_eq _ _).2]; exact trMemoGe32_append_pqEv _ hinv
  | invertDH pk sk =>
    obtain ⟨h, rfl, hok, _, hv_eq, _, _, _⟩ := hEnv; refine ⟨?_, hinvert_vis hv_eq⟩
    obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.invertDH.reachability hok
    unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.invertDH.reachability h tr_k]
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability] at hrun ⊢; unfold DY.Libsignal.PQXDH.invertDH at hrun ⊢
    obtain ⟨_, h1, h2, htr⟩ := run_bind_some hrun; rw [(run_guardTrace_some h1).2] at h2 htr
    obtain ⟨pkT, h3, h4, htr2⟩ := run_bind_some h2
    have hpk := run_receiveMessage_some h3; rw [hpk.2] at h4 htr2
    cases hex : DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pkT) with
    | none => rw [hex, DY.Traceful.run_failure] at h4; cases h4
    | some skT =>
      rw [hex] at h4 htr2; rw [(run_sendMessage_eq skT tr_k).2] at htr2; rw [htr, htr2]
      have hm_norm := memoInv_normalizeX25519Key (trMemoGe32_getMessageSentAt hinv hpk.1)
      unfold DY.Libsignal.PQXDH.extractDhSecretKey at hex
      cases hv : (DY.X25519.normalizeX25519Key pkT).view? DY.DiffieHellman.DhPk.SubF with
      | none => rw [hv] at hex; cases hex
      | some dp =>
        rw [hv] at hex; simp only [Option.some.injEq] at hex; subst hex
        have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key pkT)
        rw [hv] at hp; dsimp only at hp; rw [← hp] at hm_norm
        exact trMemoGe32_append_net hinv (memoInv_of_dhPk hm_norm)
  | invertKEM pk sk =>
    obtain ⟨h, rfl, hok, _, hv_eq, _, _, _⟩ := hEnv; refine ⟨?_, hinvert_vis hv_eq⟩
    obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.invertKEM.reachability hok
    unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.invertKEM.reachability h tr_k]
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability] at hrun ⊢; unfold DY.Libsignal.PQXDH.invertKEM at hrun ⊢
    obtain ⟨_, h1, h2, htr⟩ := run_bind_some hrun; rw [(run_guardTrace_some h1).2] at h2 htr
    obtain ⟨pkT, h3, h4, htr2⟩ := run_bind_some h2
    have hpk := run_receiveMessage_some h3; rw [hpk.2] at h4 htr2
    obtain ⟨skT, h5, h6, htr3⟩ := run_bind_some h4
    have hinvK : pkT = DY.PQKem.kemPk skT ∧
        ((liftM (DY.PQKem.invertKemPublicKey pkT) : Traceful DY.Bytes).run tr_k).2.val = tr_k := by
      dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h5 ⊢
      rw [DY.Traceful.run_mk] at h5 ⊢
      cases hkem : DY.PQKem.invertKemPublicKey pkT with
      | none => rw [hkem] at h5; cases h5
      | some sk' => rw [hkem] at h5; injection h5 with hsk; subst hsk; exact ⟨kemPkInvert_eq_some hkem, rfl⟩
    rw [hinvK.2] at h6 htr3; rw [(run_sendMessage_eq skT tr_k).2] at htr3; rw [htr, htr2, htr3]
    have hm_pk := trMemoGe32_getMessageSentAt hinv hpk.1; rw [hinvK.1] at hm_pk
    exact trMemoGe32_append_net hinv (memoInv_of_kemPk hm_pk)
  | registerCorrupt _ _ => exact hEnv.elim

/-! ### 1c. Induction on `MatchesEventsAtKeygen` for Prefixes With No Exit-0 `.send`/`.recv` -/

/-- Returns `true` iff `evs` contains no exit-0 `.send` and no exit-0 `.recv` event. -/
@[expose] def checkNoExit0SendRecv : List CliEventKg → Bool
  | [] => true
  | .clear _ :: rest => checkNoExit0SendRecv rest
  | .env _ :: rest => checkNoExit0SendRecv rest
  | .run ev :: rest =>
    let ok := match ev.cmd, ev.exit with
      | .send _, some (0, _) => false
      | .recv _, some (0, _) => false
      | _, _ => true
    ok && checkNoExit0SendRecv rest

private theorem trMemoGe32_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {trN : ExecTrace}
    {visN : List VisEntry} (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hgwf : GhostWFKeygen ks g visN) {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr_k : ExecTrace} {ss_rem : List Step} {evs_rem : List CliEventKg} {vis_rem : List VisEntry}
    (hm : MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g idsKg bobBk
      tr_k ss_rem evs_rem vis_rem) :
    StepsWF ss_rem tr_k → runSteps ss_rem tr_k ≤ trN → (∀ u ∈ vis_rem, u ∈ visN) →
    checkNoExit0SendRecv evs_rem = true → TrMemoGe32 interp S g trN tr_k →
    TrMemoGe32 interp S g trN (runSteps ss_rem tr_k) ∧ (∀ u ∈ vis_rem, u.kind ≠ .send ∧ u.kind ≠ .pt) := by
  induction hm with
  | nil hss => intro hwf hle _ _ hinv; exact ⟨trMemoGe32_invisible hss hwf hle hinv, fun _ hu => by cases hu⟩
  | @run0 _ _ _ pre ss' evKg evsKg' vs hpre _ hrest ih =>
    intro hwf hle hvis_sub hno hinv
    obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_append.mp hwf; rw [runSteps_append] at hle ⊢
    exact ih hwf_ss hle hvis_sub (Bool.and_eq_true _ _ |>.mp hno).2
      (trMemoGe32_invisible hpre hwf_pre (DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle) hinv)
  | clear _ ih => intro hwf hle hvis_sub hno hinv; exact ih hwf hle hvis_sub hno hinv
  | env hpre henv _ ih =>
    intro hwf hle hvis_sub hno hinv
    obtain ⟨hwf_pre, _, _, hwf_ss⟩ := stepsWF_append.mp hwf; rw [runSteps_append, runSteps] at hle ⊢
    obtain ⟨hinv_next, hvis_v⟩ := trMemoGe32_envStep
      (trMemoGe32_invisible hpre hwf_pre (DY.Trace.le_trans _ _ _ (step_le_next _ _)
        (DY.Trace.le_trans _ _ _ (runSteps_le _ _) hle)) hinv) henv
    obtain ⟨hinv_end, hvis_vs⟩ := ih hwf_ss hle (fun u hu => hvis_sub u (List.mem_append_right _ hu)) hno hinv_next
    exact ⟨hinv_end, fun u hu => (List.mem_append.mp hu).elim (hvis_v u) (hvis_vs u)⟩
  | run1 hpre hrun _hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre s ss' evKg evsKg' v vs
    intro hwf hle hvis_sub hno hinv
    obtain ⟨hwf_pre, _, _, hwf_ss⟩ := stepsWF_append.mp hwf; rw [runSteps_append, runSteps] at hle ⊢
    have hinv_pre := trMemoGe32_invisible hpre hwf_pre (DY.Trace.le_trans _ _ _ (step_le_next s _)
      (DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle)) hinv
    obtain ⟨_, _, hfits, _, hok, ⟨out, hexit⟩, hvis_eq, inp, drs, outs, hv_split, hbme_inp, _, _, _, _⟩ := hrun
    unfold checkNoExit0SendRecv at hno; rw [Bool.and_eq_true] at hno; obtain ⟨hok_ev, hno_rest⟩ := hno
    cases hcmd : evKg.cmd with
    | keygen _ _ => rw [hcmd] at hfits; cases s <;> cases hfits
    | send _ => rw [hcmd, hexit] at hok_ev; cases hok_ev
    | recv _ => rw [hcmd, hexit] at hok_ev; cases hok_ev
    | init peer dir =>
      rw [hcmd] at hfits
      cases s with
      | aliceStart a b idStateIdx regIdxB hb =>
        set tr1 := runSteps pre tr_k'
        have hnr := aliceStart_newRandoms hok
        have hv_alice : v = aliceVis tr1 ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1) hb ++
            exposures tr1 ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1) := by
          unfold stepView at hvis_eq; simp only [hok, ↓reduceIte] at hvis_eq; exact hvis_eq
        have hdraws_in : ∀ u ∈ aliceDraws
            (DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isAliceDone tr1
              ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1))
            [randTerm tr1.length 32, randTerm (tr1.length + 1) 32, randTerm (tr1.length + 2) 32],
            u ∈ visN := fun u hu => hvis_sub u (List.mem_append_left _ (by
          rw [hv_alice]; refine List.mem_append_left _ ?_; unfold aliceVis; rw [hnr]
          exact List.mem_cons_of_mem _ hu))
        have hr0 : 32 ≤ (g.σ tr1.length 32).length := by
          have := hgwf.1 (rngEntry (randTerm tr1.length 32)) (hdraws_in _ (by simp [aliceDraws])) rfl
            tr1.length 32 (by decide) (by simp [rngEntry]); omega
        have hr1 : 32 ≤ (g.σ (tr1.length + 1) 32).length := by
          have := hgwf.1 ⟨.rng, [randTerm (tr1.length + 1) 32], .kyberCoin 0, none⟩
            (hdraws_in _ (by simp [aliceDraws, DY.Libsignal.Composed.Refinement.kyberCoinEntries]))
            rfl (tr1.length + 1) 32 (by decide) (by simp); omega
        have hr2 : 32 ≤ (g.σ (tr1.length + 2) 32).length := by
          have := hgwf.1 { rngEntry (randTerm (tr1.length + 2) 32) with
            anchor := DY.Libsignal.Composed.Refinement.eventIdx
              DY.Libsignal.Composed.Refinement.isAliceDone tr1
              ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1) }
            (hdraws_in _ (by simp [aliceDraws])) rfl (tr1.length + 2) 32 (by decide) (by simp [rngEntry])
          omega
        have hpq_len : ∀ pqpk, tr1.getMessageSentAt hb.pqpk = some pqpk →
            (gamma interp S g pqpk).length = 1568 := by
          intro pqpk hpq_at
          have hinp_eq : inp = ⟨.recv,
              received tr1 ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList), .bundle, none⟩ := by
            rw [hv_split] at hv_alice; unfold aliceVis at hv_alice
            rw [List.cons_append] at hv_alice; exact (List.cons.inj hv_alice).1
          rw [hinp_eq] at hbme_inp
          have hbun : DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg interp S g
              evKg.input (received tr1 ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList)) := hbme_inp.2
          obtain ⟨_, _, _, t0, t1, _, t3, _, _, _, _, _, _, _, _, _, h0, h1', _, h3', _, _, _, _⟩ :=
            aliceStart_run_shape hok
          have ⟨hkpk_eq, hblen⟩ : DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input =
              kyberKey (gamma interp S g pqpk) ∧ evKg.input.length = preKeyBundleByteLength := by
            cases hopk_o : hb.opk with
            | none =>
              simp only [received, List.cons_append, List.nil_append, hopk_o, Option.toList_none,
                List.filterMap_cons, List.filterMap_nil, h0, h1', hpq_at, h3',
                DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
                DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbun
              exact ⟨hbun.1.2.2.2.1, hbun.1.1⟩
            | some oi =>
              cases hoi : tr1.getMessageSentAt oi <;> (
                simp only [received, List.cons_append, List.nil_append, hopk_o, Option.toList_some,
                  List.filterMap_cons, List.filterMap_nil, h0, h1', hpq_at, h3', hoi,
                  DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
                  DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbun
                exact ⟨hbun.1.2.2.2.1, hbun.1.1⟩)
          have h1569 : (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input).length = 1569 := by
            unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub DY.Libsignal.Refinement.slice
            rw [List.length_take, List.length_drop, hblen]; decide
          rw [hkpk_eq] at h1569; unfold kyberKey at h1569; simp only [List.length_cons] at h1569; omega
        obtain ⟨hinv_end, hvis_vs⟩ := ih hwf_ss hle
          (fun u hu => hvis_sub u (List.mem_append_right _ hu)) hno_rest
          (trMemoGe32_aliceStart hc hreal hinv_pre hok hpq_len hr0 hr1 hr2)
        refine ⟨hinv_end, fun u hu => ?_⟩
        rcases List.mem_append.mp hu with h1 | h2
        · rw [hv_alice] at h1
          rcases List.mem_append.mp h1 with h1a | h1b
          · unfold aliceVis at h1a; rw [hnr] at h1a
            simp only [List.mem_cons, aliceDraws, List.mem_append, rngEntry,
              DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.mem_map, List.mem_range,
              List.take_succ_cons, List.take_zero, List.not_mem_nil, or_false] at h1a
            rcases h1a with rfl | (rfl | ⟨j, _, rfl⟩) | ⟨_, rfl, rfl⟩ <;>
              exact ⟨by dsimp only; decide, by dsimp only; decide⟩
          · rw [exposures_kind_leak h1b]; exact ⟨by decide, by decide⟩
        · exact hvis_vs u h2
      | _ => cases hfits

end MemoGe32Sec

/-! ## 2. Direct Keygen `.send` Collision Refutation & Computable Non-Valid-Recv Checker -/

/-- **Block 2 Direct Keygen Theorem (Zero Legacy Send Proof Required!):**
If `evs₁Kg` has no prior exit-0 `.send` or exit-0 `.recv` event (`checkNoExit0SendRecv evs₁Kg = true`),
and `ptBytes.length < 32`, then `MemoCollisionOnKeygen` on `[randTerm trN.length 32]` is
unconditionally false for every explanation `(gN, ssN, visN)` of `evs₁Kg`! -/
theorem not_memoCollisionOnKeygen_send_lt32_of_noPriorSendRecv {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ptBytes : HwBytes}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks) (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hnoSR : checkNoExit0SendRecv evs₁Kg = true)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ptBytes) (hpt_lt32 : ptBytes.length < 32) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp) gN
      (fun u => u.AttackerKnows (runTraceN ks ssN)) (runTraceN ks ssN) visN
      [randTerm (runTraceN ks ssN).length 32] [randTerm (runTraceN ks ssN).length 32] := by
  intro hcol
  let trN := runTraceN ks ssN
  have hsetup_inv := trMemoGe32_setup (trN := trN) hc hwf hexp.2.1 hnA hnB
  obtain ⟨hinv_end, hvis_no⟩ := trMemoGe32_of_matchesEventsAtKeygen hc hreal hexp.2.2.1
    hexp.2.2.2.2 hexp.2.2.2.1.2.2.1 (DY.Trace.le_refl trN) (fun _ h => h) hnoSR hsetup_inv
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, _, _, hx₁_pt, _, hbytes_eq⟩ := hcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx₁_new
  rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hx₁_new
  simp only [List.mem_singleton] at hx₁_new; subst hx₁_new; dsimp only at hx₁_pt hbytes_eq
  have hx₁_in_pts : randTerm trN.length 32 ∈ plaintextTermsKg visN ++ [randTerm trN.length 32] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hx₂_not_pt, hx₂_inj, hx₂_not_know⟩ := hx₁_pt hx₁_in_pts
  have hx₂_pre : x₂ ∈ (prefixTermsKeygen ks trN visN).flatMap
      (fun t => (gamma' interp (realOpaqueSem interp) gN t).memo) :=
    (List.mem_append.mp hx₂_terms).resolve_right fun hmem => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem
      rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; exact hx₂_not_pt hx₁_in_pts
  obtain ⟨w_t, hw_mem, hx₂_in_w⟩ := List.mem_flatMap.mp hx₂_pre
  have hge32 : 32 ≤ x₂.2.2.length := by
    unfold prefixTermsKeygen principalTermsKeygen at hw_mem
    rcases List.mem_append.mp hw_mem with hprin | hpt_m
    · rcases List.mem_append.mp hprin with hss_m | hsec_m
      · rcases List.mem_append.mp hss_m with hsend_m | hst_m
        · obtain ⟨v, hv_f, _⟩ := List.mem_flatMap.mp hsend_m
          rw [List.mem_filter] at hv_f
          exact absurd (beq_iff_eq.mp hv_f.2) (hvis_no v hv_f.1).1
        · obtain ⟨ls, hls_in, rfl⟩ := List.mem_map.mp hst_m
          obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hls_in
          obtain ⟨f, hf, hxf⟩ := serialize_localTR_memo_fields interp (realOpaqueSem interp) gN ls hx₂_in_w hx₂_inj
          exact hinv_end.2.1 i ls hget f hf x₂ hxf hx₂_inj hx₂_not_know
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec_m
        cases hget : trN.getLocalStateAt PQXDHState i with
        | none => rw [hget] at hi; cases hi
        | some ls =>
          rw [hget] at hi; injection hi with hser; subst hser
          exact hinv_end.2.2.1 i ls hget x₂
            (serialize_pqxdh_memo_elim interp (realOpaqueSem interp) gN ls hx₂_in_w hx₂_inj)
            hx₂_inj hx₂_not_know
    · obtain ⟨v, hv_f, _⟩ := List.mem_flatMap.mp hpt_m
      rw [List.mem_filter] at hv_f
      exact absurd (beq_iff_eq.mp hv_f.2) (hvis_no v hv_f.1).2
  rw [← hbytes_eq, hpt_eq] at hge32; omega

/-- Direct refutation of `NextEventCollidesKeygen` on `.send` (`ev.input.length < 32`) whenever
`evs₁Kg` has no prior exit-0 `.send` or `.recv` event. -/
theorem not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : CryptoVerification.SignalSession.Address}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks) (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hnoSR : checkNoExit0SendRecv evs₁Kg = true) (hcmd : ev.cmd = .send peer)
    (hpt_lt32 : ev.input.length < 32)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gN ssN visN evs₁Kg ev := by
  intro hnext; unfold NextEventCollidesKeygen at hnext; rw [hcmd] at hnext
  obtain ⟨hbme, hcol_all⟩ := hnext
  have hcol_gN := hcol_all gN ⟨rfl, visN, hexp⟩
  obtain ⟨_, hmap⟩ := hbme
  simp only [ptEntryAtKg, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  have hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ev.input := by
    rw [← hmap]; unfold gamma; rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)]
  exact not_memoCollisionOnKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA hnB hnoSR
    hexp hpt_eq hpt_lt32 hcol_gN

/-- Computable checker guaranteeing that every run event in `evs` is either `.keygen`, `.init`,
rejected `.recv`, non-v4 `.recv`, or a `.send` of `< 32` bytes occurring before any exit-0 `.send`
or `.recv`. -/
@[expose] def checkCollisionFreeTraceKgGo (seenExit0SendRecv : Bool) : List CliEventKg → Bool
  | [] => true
  | .clear _ :: rest => checkCollisionFreeTraceKgGo seenExit0SendRecv rest
  | .env _ :: rest => checkCollisionFreeTraceKgGo seenExit0SendRecv rest
  | .run ev :: rest =>
    let thisOk := match ev.cmd with
      | .keygen _ _ => true
      | .init _ _ => true
      | .send _ => !seenExit0SendRecv && decide (ev.input.length < 32)
      | .recv _ =>
        match ev.exit with
        | some (0, _) =>
          (ev.input.head? != some wireWhisperTag) &&
          match parsePreKeyWire ev.input with
          | none => true
          | some p => p.version != 4
        | _ => true
    let nextSeen := seenExit0SendRecv || match ev.cmd, ev.exit with
      | .send _, some (0, _) => true
      | .recv _, some (0, _) => true
      | _, _ => false
    thisOk && checkCollisionFreeTraceKgGo nextSeen rest

/-- Top-level computable collision-freedom checker for non-valid-recv `keygen` traces. -/
@[expose] def checkCollisionFreeTraceKg (evs : List CliEventKg) : Bool :=
  checkCollisionFreeTraceKgGo false evs

private theorem checkCollisionFreeTraceKgGo_split :
    ∀ (seen : Bool) (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg),
      checkCollisionFreeTraceKgGo seen (evs₁ ++ .run ev :: evs₂) = true →
      (match ev.cmd with
       | .keygen _ _ => True
       | .init _ _ => True
       | .send _ => seen = false ∧ checkNoExit0SendRecv evs₁ = true ∧ ev.input.length < 32
       | .recv _ =>
         (∀ out, ev.exit ≠ some (0, out)) ∨
         (ev.input.head? ≠ some wireWhisperTag ∧
           ∀ p, parsePreKeyWire ev.input = some p → p.version ≠ 4)) := by
  intro seen evs₁ ev evs₂
  induction evs₁ generalizing seen with
  | nil =>
    intro hchk
    simp only [List.nil_append, checkCollisionFreeTraceKgGo, Bool.and_eq_true] at hchk
    have hthis := hchk.1
    cases hcmd : ev.cmd with
    | keygen _ _ => trivial
    | init _ _ => trivial
    | send _ =>
      rw [hcmd] at hthis
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hthis
      exact ⟨hthis.1, rfl, hthis.2⟩
    | recv _ =>
      rw [hcmd] at hthis
      cases hex : ev.exit with
      | none => exact Or.inl fun _ h => by cases h
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with
        | zero =>
          rw [hex] at hthis; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hthis
          refine Or.inr ⟨hthis.1, fun pk hpk => ?_⟩
          rw [hpk] at hthis; simpa [bne_iff_ne] using hthis.2
        | succ _ => exact Or.inl fun _ h => by injection h with h'; cases h'
  | cons e rest ih =>
    intro hchk; simp only [List.cons_append] at hchk
    cases e with
    | clear _ => exact ih seen hchk
    | env _ => exact ih seen hchk
    | run ev0 =>
      simp only [checkCollisionFreeTraceKgGo, Bool.and_eq_true] at hchk
      have hih := ih _ hchk.2
      cases hcmd : ev.cmd <;> rw [hcmd] at hih
      · trivial
      · trivial
      · rcases hih with ⟨hnext, hno, hlt⟩
        simp only [Bool.or_eq_false_iff] at hnext
        refine ⟨hnext.1, ?_, hlt⟩
        unfold checkNoExit0SendRecv; rw [Bool.and_eq_true]; refine ⟨?_, hno⟩
        have hsr := hnext.2
        cases h0 : ev0.cmd <;> cases h1 : ev0.exit <;> simp only [h0, h1] at hsr ⊢
        all_goals (rename_i p; rcases p with ⟨c, _⟩; cases c with | zero => cases hsr | succ _ => rfl)
      · exact hih

/-- Refutes `CollisionAfterExplainedPrefixKeygen` whenever `checkCollisionFreeTraceKg evsKg = true`! -/
theorem not_collisionAfterExplainedPrefixKeygen_of_check {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {evsKg : List CliEventKg} (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hchk : checkCollisionFreeTraceKg evsKg = true) :
    ¬ CollisionAfterExplainedPrefixKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) evsKg := by
  rintro ⟨evs₁, ev, evs₂, gN, ssN, visN, heq, hexp, hnext⟩
  rw [heq] at hchk
  have hsp := checkCollisionFreeTraceKgGo_split false evs₁ ev evs₂ hchk
  cases hcmd : ev.cmd with
  | keygen _ _ => exact not_nextEventCollidesKeygen_keygen hcmd hnext
  | init _ _ => exact not_nextEventCollidesKeygen_init hcmd hnext
  | send _ =>
    rw [hcmd] at hsp
    exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA hnB
      hsp.2.1 hcmd hsp.2.2 hexp hnext
  | recv _ =>
    rw [hcmd] at hsp
    exact hsp.elim (fun hrej => not_nextEventCollidesKeygen_recv_rejected hcmd hrej hnext)
      (fun ⟨hnw, hnv4⟩ => not_nextEventCollidesKeygen_recv_nonV4 hcmd hnw hnv4 hnext)

/-- **Turnkey `SpecHalf` Lift for All Non-Valid-Recv Bugs:**
Directly lifts any legacy `cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0` proof
to `(cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg` whenever
`KeygenCompatLegacy`, `checkEventsCompat`, and `checkCollisionFreeTraceKg` hold. -/
theorem specHalfKeygen_of_legacy_noValidRecv {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hcolFree : checkCollisionFreeTraceKg evsKg = true)
    (hlegacy : cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg := by
  intro interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol; subst hks
  have hcompat' : KeygenCompatLegacy ks' w kb.rawDirA kb.rawDirB := by rw [hdirA, hdirB]; exact hcompat
  have hnA : ks'.nA = 0 := hcompat'.2.2.2.2.1
  have hnB : ks'.nB = 0 ∨ ks'.nB = 1 := by
    have h := hcompat'.2.2.2.2.2.1
    cases hw : w.withOpk with
    | false => rw [hw] at h; exact Or.inl h
    | true => rw [hw] at h; exact Or.inr h
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ | hcol
  · refine not_explainsKeygen_of_legacy hc hreal hcompat' hevs ?_ gN ssN visN hexp
    intro interp' r0 S g0 ss0 vis0 hpinned hspqr hexp0
    exact (hlegacy (interp', realCliHooks) r0 hpinned).2 S hspqr (Or.inl ⟨g0, ss0, vis0, hexp0⟩)
  · exact not_collisionAfterExplainedPrefixKeygen_of_check hc hreal hwf hnA hnB hcolFree hcol

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
