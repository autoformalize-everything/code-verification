/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Gamma7003
public import Symbolic.Proofs.Tests.Shared.Composed.Runs
public import BugInjection.Proofs.Spec.Common443.CliEventBridge
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Prefix Pinning and Whole-Trace `Explains` Refutations for Seed 7003

Establishes:
1. `SemPinned2 S cl₁` from any model explanation of `[.run ev0, .run ev1_m1]` or `[.run ev0, .run ev1_m2]`.
2. `KnownBaseKeyOn` and `SemPinned2 S cl₁` from any explanation of `[.run ev0, .run ev1_m1, .run ev2_m1]`.
3. `¬ Explains compI7003 r S g ss vis m1Events` (`not_explains_m1`).
4. `SemPinned4_M2 S cl₁ cl₃` from any explanation of `[.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2]`.
5. `¬ Explains compI7003 r S g ss vis m2Events` (`not_explains_m2`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.Refinement (WireFields canonicalVariation)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys AliceHandshakeOut agree serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRState TREvent TRSignalMsg RecvChain SessionInfo parseTrSignalMsg computeMac trMsgKeys
   kdfCk createChain findRecvChain setRecvChain consumeMessageKey spqrA2B spqrB2A u32Max)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid bobUuid serializeAddresses)
open Symbolic.Swarm.COMPOSED.CompTrace (at?_append_of_lt)
open Symbolic.Swarm.CREF (b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4 b1_RndE b1_NetE b1_EvE b1_StE)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux (pack_of_view_eq_some)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs rnd RndE NetE EvP EvT EvC StP StT aliceOut aliceSt aliceTr aliceTrOpt encMsg encSig encSt
   parse_encMsg bobSt0 ratchetState skipTr notInit_recv)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge (runMatches_filter_send_send)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003

/-! ## 1. Pinned Semantics Predicates -/

/-- Semantics equations pinned by explaining the 2-call prefix `[ev0, ev1]`. -/
def SemPinned2 (S : OpaqueSymbolSemantics) (cl₁ : Nat) : Prop :=
  (cl₁ = 0 ∨ cl₁ = 32 ∨ cl₁ = 64) ∧
  spqrKeyBytes (S.chainKey pqrBytes [0#8] [1#8, 0#8, 0#8, 0#8]) = salt1Bytes ∧
  S.sendMsg (S.init pqrBytes [0#8]) (coins1Bytes.take cl₁) = pqMsg1Bytes

theorem SemPinned2.le64 {S : OpaqueSymbolSemantics} {cl₁ : Nat} (h : SemPinned2 S cl₁) :
    cl₁ ≤ 64 := by
  rcases h.1 with rfl | rfl | rfl <;> decide

/-- Semantics equations pinned by explaining the 4-call M2 prefix `[ev0, ev1_m2, ev2_m2, ev3_m2]`. -/
def SemPinned4_M2 (S : OpaqueSymbolSemantics) (cl₁ cl₃ : Nat) : Prop :=
  SemPinned2 S cl₁ ∧
  (cl₃ = 0 ∨ cl₃ = 32 ∨ cl₃ = 64) ∧
  spqrKeyBytes (S.sendKey (S.recvState (S.init pqrBytes [1#8]) pqMsg1Bytes)
    (coins3M2Bytes.take cl₃)) = salt3Bytes ∧
  S.sendMsg (S.recvState (S.init pqrBytes [1#8]) pqMsg1Bytes)
    (coins3M2Bytes.take cl₃) = pqMsg3Bytes

theorem SemPinned4_M2.le64 {S : OpaqueSymbolSemantics} {cl₁ cl₃ : Nat}
    (h : SemPinned4_M2 S cl₁ cl₃) : cl₃ ≤ 64 := by
  rcases h.2.1 with rfl | rfl | rfl <;> decide

/-! ## 2. Basic List, HMAC, and Trace Lookup Helpers -/

theorem if_pos' {c : Prop} [Decidable c] {α : Sort _} (hc : c) {t e : α} :
    (if c then t else e) = t := by simp [hc]

theorem if_neg' {c : Prop} [Decidable c] {α : Sort _} (hnc : ¬ c) {t e : α} :
    (if c then t else e) = e := by simp [hnc]

theorem kyberKey_inj {a b : HwBytes} (h : kyberKey a = kyberKey b) : a = b :=
  (List.cons.inj h).2

theorem append_inj_of_right_len {a₁ b₁ a₂ b₂ : HwBytes}
    (hb₁ : b₁.length = 8) (hb₂ : b₂.length = 8) (heq : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlen := congrArg List.length heq
  simp only [List.length_append, hb₁, hb₂] at hlen
  exact List.append_inj heq (by omega)

theorem ghostWF_append {g : Ghost} {v₁ v₂ : List VisEntry} (h : GhostWF g (v₁ ++ v₂)) :
    GhostWF g v₁ ∧ GhostWF g v₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨fun v hv => h1 v (List.mem_append_left _ hv), h2,
          fun v hv => h3 v (List.mem_append_left _ hv)⟩,
         ⟨fun v hv => h1 v (List.mem_append_right _ hv), h2,
          fun v hv => h3 v (List.mem_append_right _ hv)⟩⟩

theorem stepsWF_append :
    ∀ (a b : List Step) (tr : ExecTrace),
      StepsWF (a ++ b) tr ↔ StepsWF a tr ∧ StepsWF b (runSteps a tr)
  | [], b, tr => by simp [StepsWF, runSteps]
  | s :: a, b, tr => by
    simp only [List.cons_append, StepsWF, runSteps]
    rw [stepsWF_append a b (s.next tr)]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
           fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem matchesEventsAt_run_exit0_inv
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry} {out : HwBytes}
    (hexit : ev.exit = some (0, out))
    (hm : MatchesEventsAt i r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs',
      ss = pre ++ s :: ss' ∧
      vis = v ++ vs' ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches i r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt i r S g (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss' evs vs' := by
  cases hm with
  | run1 hinv hrm hrest => exact ⟨_, _, _, _, _, rfl, rfl, hinv, hrm, hrest⟩
  | run0 _ hrej _ => exact absurd hexit (hrej out)

theorem length_append_eq {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem at?_nil_eq {E : Type} [ExecTraceTypes.Has E] (i : Nat) :
    ((Trace.nil : ExecTrace).at? i : Option E) = none := by
  have h0 : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  simp [DY.Trace.at?, h0]

theorem at?_ge_length_eq {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat}
    (h : tr.length ≤ i) : (tr.at? i : Option E) = none := by
  have hnlt : ¬ i < tr.length := by omega
  simp [DY.Trace.at?, hnlt]

theorem at?_append_same_eq {E : Type} [ExecTraceTypes.Has E]
    (hproj : ∀ x : E, (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option E) = some x)
    (tr : ExecTrace) (e : E) (i : Nat) :
    ((tr.append e).at? i : Option E) = if i = tr.length then some e else tr.at? i := by
  by_cases hi : i < tr.length
  · have hne : i ≠ tr.length := by omega
    rw [if_neg' hne]
    exact at?_append_of_lt tr e hi
  · by_cases heq : i = tr.length
    · subst heq
      rw [if_pos' rfl]
      have hlt : tr.length < (tr.append e).length := by rw [length_append_eq]; omega
      have hnlt : ¬ tr.length < tr.length := Nat.lt_irrefl _
      simp only [DY.Trace.at?, hlt, ↓reduceDIte]
      simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2,
        hnlt, ↓reduceDIte]
      exact hproj e
    · rw [if_neg' heq, at?_ge_length_eq (tr.append e) (by rw [length_append_eq]; omega),
          at?_ge_length_eq tr (by omega)]

theorem at?_append_other_eq {E₁ E₂ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    {e : E₁}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E₂) = none)
    (tr : ExecTrace) (i : Nat) :
    ((tr.append e).at? i : Option E₂) = tr.at? i := by
  by_cases hi : i < tr.length
  · exact at?_append_of_lt tr e hi
  · by_cases heq : i = tr.length
    · subst heq
      have hlt : tr.length < (tr.append e).length := by rw [length_append_eq]; omega
      have hnlt : ¬ tr.length < tr.length := Nat.lt_irrefl _
      simp only [DY.Trace.at?, hlt, ↓reduceDIte]
      simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2,
        hnlt, ↓reduceDIte, hnone]
    · rw [at?_ge_length_eq (tr.append e) (by rw [length_append_eq]; omega),
          at?_ge_length_eq tr (by omega)]

/-! ## 3. Monadic Inversion Helpers -/

theorem bind_some_inv {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace} {b : β}
    (h : ((x >>= f).run tr).1 = some b) :
    ∃ a tr₁, (x.run tr).1 = some a ∧ (x.run tr).2.val = tr₁ ∧
      ((f a).run tr₁).1 = some b ∧ ((x >>= f).run tr).2.val = ((f a).run tr₁).2.val := by
  rw [Traceful.run_bind] at h ⊢
  rcases hx : x.run tr with ⟨_ | a, ⟨t₁, _⟩⟩
  · simp [hx] at h
  · rw [hx] at h
    dsimp only at h ⊢
    rcases hf : (f a).run t₁ with ⟨_ | b', ⟨t₂, _⟩⟩
    · rw [hf] at h; cases h
    · rw [hf] at h
      refine ⟨a, t₁, rfl, rfl, ?_, ?_⟩
      · rw [hf]; exact h
      · rw [hf]

theorem isSome_iff_exists {α : Type} {o : Option α} : o.isSome = true ↔ ∃ a, o = some a := by
  cases o <;> simp

theorem guard_some_inv {p : Prop} [Decidable p] {tr : ExecTrace} {u : Unit}
    (h : ((_root_.guard p : Traceful Unit).run tr).1 = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [_root_.guard, hp, Traceful.run_failure] at h

theorem getEntry_some_inv {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {e : E}
    (h : ((DY.getEntry i : Traceful E).run tr).1 = some e) :
    tr.at? i = some e ∧ ((DY.getEntry i : Traceful E).run tr).2.val = tr := by
  rw [DY.getEntry_eq_1, Traceful.run_mk] at h ⊢
  exact ⟨h, rfl⟩

theorem receiveMessage_some_inv {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : ((DY.Network.receiveMessage i).run tr).1 = some b) :
    tr.at? i = some (NetE b) ∧ ((DY.Network.receiveMessage i).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1] at h ⊢
  obtain ⟨⟨m⟩, tr₁, he, htr₁, hp, hval⟩ := bind_some_inv h
  obtain ⟨hat, htr_e⟩ := getEntry_some_inv he
  rw [htr_e] at htr₁; subst htr₁
  rw [Traceful.run_pure] at hp hval
  cases hp
  exact ⟨hat, hval⟩

theorem getLocalState_tr_some_inv {tr : ExecTrace} {me : Participant} {i : Nat} {st : TRState}
    (h : ((DY.PersistentLocalState.getLocalState me i : Traceful TRState).run tr).1 = some st) :
    tr.at? i = some (StT me st) ∧
    ((DY.PersistentLocalState.getLocalState me i : Traceful TRState).run tr).2.val = tr := by
  simp only [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1] at h ⊢
  obtain ⟨ls, tr₁, hg, htr₁, hrest, hval₁⟩ := bind_some_inv h
  obtain ⟨⟨ls'⟩, tr₀, he, htr₀, hp₀, hval₀⟩ := bind_some_inv hg
  obtain ⟨hat, htr_e⟩ := getEntry_some_inv he
  rw [htr_e] at htr₀; subst htr₀
  rw [Traceful.run_pure] at hp₀ hval₀
  cases hp₀; subst htr₁; rw [hval₀] at hrest hval₁
  obtain ⟨_, tr₂, hgd, htr₂, hp₂, hval₂⟩ := bind_some_inv hrest
  have hpart : ls'.participant = me := guard_some_inv hgd
  rw [_root_.guard, if_pos' hpart, Traceful.run_pure] at htr₂
  subst htr₂
  rw [Traceful.run_pure] at hp₂ hval₂
  cases hp₂
  rcases ls' with ⟨p', st'⟩
  dsimp only at hpart; subst hpart
  exact ⟨hat, hval₁.trans hval₂⟩

theorem getKey_some_inv {tr : ExecTrace} {me : Participant} {i : Nat}
    {kind : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes}
    (h : ((DY.Libsignal.PQXDH.getKey me i kind).run tr).1 = some sk) :
    tr.at? i = some (StP me { kind, sk }) ∧
    ((DY.Libsignal.PQXDH.getKey me i kind).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey at h ⊢
  simp only [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1] at h ⊢
  obtain ⟨pst, tr₁, hg, htr₁, hrest, hval₁⟩ := bind_some_inv h
  obtain ⟨ls, tr₀a, hg₀, htr₀a, hrest₀, hval₀a⟩ := bind_some_inv hg
  obtain ⟨⟨ls'⟩, tr₀, he, htr₀, hp₀, hval₀⟩ := bind_some_inv hg₀
  obtain ⟨hat, htr_e⟩ := getEntry_some_inv he
  rw [htr_e] at htr₀; subst htr₀
  rw [Traceful.run_pure] at hp₀ hval₀; cases hp₀; subst htr₀a; rw [hval₀] at hrest₀ hval₀a
  obtain ⟨_, tr₀b, hgd₀, htr₀b, hp₀b, hval₀b⟩ := bind_some_inv hrest₀
  have hpart : ls'.participant = me := guard_some_inv hgd₀
  rw [_root_.guard, if_pos' hpart, Traceful.run_pure] at htr₀b; subst htr₀b
  rw [Traceful.run_pure] at hp₀b hval₀b; cases hp₀b; subst htr₁
  rw [hval₀a, hval₀b] at hrest hval₁
  obtain ⟨_, tr₂, hgd₁, htr₂, hp₂, hval₂⟩ := bind_some_inv hrest
  have hkind : ls'.state.kind = kind := guard_some_inv hgd₁
  rw [_root_.guard, if_pos' hkind, Traceful.run_pure] at htr₂; subst htr₂
  rw [Traceful.run_pure] at hp₂ hval₂; cases hp₂
  rcases ls' with ⟨p', k', sk'⟩
  dsimp only at hpart hkind; subst hpart; subst hkind
  exact ⟨hat, hval₁.trans hval₂⟩

theorem lookupIdentity_some_inv {tr : ExecTrace} {p : Participant} {i : Nat} {ik vk : DY.Bytes}
    (h : ((DY.Libsignal.PQXDH.lookupIdentity p i).run tr).1 = some (ik, vk)) :
    ∃ honest, tr.at? i = some (EvP (.IdentityRegistered p ik vk honest)) ∧
      ((DY.Libsignal.PQXDH.lookupIdentity p i).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.lookupIdentity at h ⊢
  obtain ⟨⟨ev⟩, tr₁, he, htr₁, hrest, hval₁⟩ := bind_some_inv h
  obtain ⟨hat, htr_e⟩ := getEntry_some_inv he
  rw [htr_e] at htr₁; subst htr₁
  cases ev with
  | IdentityRegistered q ik' vk' honest =>
    dsimp only at hrest hval₁
    obtain ⟨_, tr₂, hgd, htr₂, hp, hval₂⟩ := bind_some_inv hrest
    have hpq : q = p := guard_some_inv hgd
    rw [_root_.guard, if_pos' hpq, Traceful.run_pure] at htr₂; subst htr₂; subst hpq
    rw [Traceful.run_pure] at hp hval₂
    injection hp with hp'
    injection hp' with hik hvk; subst hik; subst hvk
    exact ⟨honest, hat, hval₁.trans hval₂⟩
  | _ => simp [Traceful.run_failure] at hrest

theorem receiveSignalMsg_some_inv {tr : ExecTrace} {i : Nat} {msg : TRSignalMsg}
    (h : ((DY.Libsignal.TripleRatchet.receiveSignalMsg i).run tr).1 = some msg) :
    ∃ raw, tr.at? i = some (NetE raw) ∧ parseTrSignalMsg raw = some msg ∧
      msg.version = DY.Libsignal.TripleRatchet.messageVersion ∧
      ((DY.Libsignal.TripleRatchet.receiveSignalMsg i).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg at h ⊢
  obtain ⟨raw, tr₁, hm, htr₁, hrest, hval₁⟩ := bind_some_inv h
  obtain ⟨hat, htr_e⟩ := receiveMessage_some_inv hm
  rw [htr_e] at htr₁; subst htr₁
  rcases hp : parseTrSignalMsg raw with _ | m <;> rw [hp] at hrest hval₁
  · simp [Traceful.run_failure] at hrest
  · dsimp only at hrest hval₁
    obtain ⟨_, tr₂, hgd, htr₂, hpure, hval₂⟩ := bind_some_inv hrest
    have hv : m.version = DY.Libsignal.TripleRatchet.messageVersion := guard_some_inv hgd
    rw [_root_.guard, if_pos' hv, Traceful.run_pure] at htr₂; subst htr₂
    rw [Traceful.run_pure] at hpure hval₂
    cases hpure
    exact ⟨raw, hat, hp, hv, hval₁.trans hval₂⟩

/-! ## 4. Setup Trace (`b1_setupTr4 "alice" "bob"`) Characterization -/

theorem setupTr4_pqxdhState_eq (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) =
    if i = 19 then some (StP "bob" { kind := .pqPrekey, sk := randTerm 16 64 })
    else if i = 13 then some (StP "bob" { kind := .signedPrekey, sk := randTerm 10 32 })
    else if i = 9 then some (StP "bob" { kind := .identity, sk := randTerm 5 32 })
    else if i = 4 then some (StP "alice" { kind := .identity, sk := randTerm 0 32 })
    else none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  rw [at?_nil_eq]
  simp only [length_append_eq]
  have hnil : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hnil]

theorem setupTr4_pqxdhEvent_eq (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
    if i = 18 then some (EvP (.PQPrekeyPublished "bob" (DY.PQKem.kemPk (randTerm 16 64))))
    else if i = 12 then some (EvP (.SignedPrekeyPublished "bob" (DY.DiffieHellman.dhPk (randTerm 10 32))))
    else if i = 6 then some (EvP (.IdentityRegistered "bob" (DY.DiffieHellman.dhPk (randTerm 5 32))
      (DY.Signature.vk (randTerm 5 32)) true))
    else if i = 1 then some (EvP (.IdentityRegistered "alice" (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true))
    else none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  rw [at?_nil_eq]
  simp only [length_append_eq]
  have hnil : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hnil]

theorem setupTr4_trState_none (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState TRState)) rfl]
  exact at?_nil_eq i

theorem setupTr4_trEvent_none (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl]
  exact at?_nil_eq i

theorem setupTr4_compEvent_none (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT ComposedEvent) rfl]
  exact at?_nil_eq i

theorem setupTr4_bobDone_nil :
    bobDoneBaseKeys (b1_setupTr4 "alice" "bob") = [] := by
  unfold bobDoneBaseKeys
  rw [List.filterMap_eq_nil_iff]
  intro i _
  rw [DY.Trace.getEventAt_eq_1, setupTr4_pqxdhEvent_eq]
  by_cases h18 : i = 18 <;> simp [h18]
  by_cases h12 : i = 12 <;> simp [h12]
  by_cases h6 : i = 6 <;> simp [h6]
  by_cases h1 : i = 1 <;> simp [h1]

/-! ## 5. Step 0 (`ev0`, `alice init`) Pinning -/

theorem getMessageSentAt_of_at?_net {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : tr.at? i = some (NetE b)) : tr.getMessageSentAt i = some b := by
  rw [DY.Trace.getMessageSentAt_eq_1, h]

theorem forall₂_append_inv {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs (ys₁ ++ ys₂) →
      ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂
  | xs, [], _ys₂, h => ⟨[], xs, rfl, .nil, h⟩
  | _ :: _, _ :: _, _, .cons hr hrest =>
    let ⟨xs₁, xs₂, heq, h1, h2⟩ := forall₂_append_inv hrest
    ⟨_ :: xs₁, xs₂, congrArg (_ :: ·) heq, .cons hr h1, h2⟩

/-! ## 6. Step 1 (`ev1_m1` / `ev1_m2`, `alice send`) Pinning -/

/-- General trace shape of `messageEncrypt me stH cl (tr.length + 2)`. -/
def encTrCl (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (cl : Nat) :
    ExecTrace :=
  let m := randTerm tr.length 32
  let coins := randTerm (tr.length + 1) cl
  let pq := (DY.Spqr.spqrSend st.spqr coins).2.1
  ((((((tr.append (RndE 32)).append (RndE cl)).append
    (NetE pq)).append
    (EvT (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m))).append
    (EvT (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pq st.ns
      st.rIdx stH))).append
    (StT me (encSt st coins))).append
    (NetE (encMsg st coins pq m))

theorem messageEncrypt_pin_aux {tr : ExecTrace} {me : Participant}
    {stH cl pqH : Nat}
    (hlok : (Step.messageEncrypt me stH cl pqH).LocalOk tr)
    (hok : (Step.messageEncrypt me stH cl pqH).ok tr = true) :
    ∃ st, tr.at? stH = some (StT me st) ∧ pqH = tr.length + 2 ∧
      (Step.messageEncrypt me stH cl pqH).next tr = encTrCl tr me stH st cl ∧
      lastSent tr ((Step.messageEncrypt me stH cl pqH).next tr) =
        some (encMsg st (randTerm (tr.length + 1) cl)
          (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1
          (randTerm tr.length 32)) ∧
      exposures tr ((Step.messageEncrypt me stH cl pqH).next tr) = [] ∧
      encDraws (newRandoms tr ((Step.messageEncrypt me stH cl pqH).next tr)) =
        ⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
          (if cl = 0 then [] else [rngEntry (randTerm (tr.length + 1) cl)]) := by
  have hok' : ((DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pqH).run tr).1.isSome = true := by
    dsimp only [Step.ok, Step.toInput] at hok
    erw [stepIn_ok] at hok
    exact hok
  obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hrun
  obtain ⟨st, _, hst, htr_st, hr1, _⟩ := bind_some_inv hrun
  obtain ⟨hat_st, htr_st'⟩ := getLocalState_tr_some_inv hst; rw [htr_st'] at htr_st; subst htr_st
  obtain ⟨_, _, hgd_ns, htr_ns, hr2, _⟩ := bind_some_inv hr1
  have hns : st.ns ≠ u32Max := guard_some_inv hgd_ns
  rw [_root_.guard, if_pos' hns, Traceful.run_pure] at htr_ns; subst htr_ns
  obtain ⟨m, tr_m, hgm, htr_m, hr3, _⟩ := bind_some_inv hr2
  rw [(Runs.genRand tr 32).1] at hgm; injection hgm with hm_eq; subst hm_eq
  rw [(Runs.genRand tr 32).2] at htr_m; subst htr_m
  obtain ⟨coins, tr_c, hgc, htr_c, hr4, _⟩ := bind_some_inv hr3
  rw [(Runs.genRand (tr.append (RndE 32)) cl).1] at hgc; injection hgc with hc_eq; subst hc_eq
  rw [(Runs.genRand (tr.append (RndE 32)) cl).2] at htr_c; subst htr_c
  obtain ⟨_, tr_k, hsk, htr_k, hr5, _⟩ := bind_some_inv hr4
  rw [(Runs.sendMessage _ _).2] at htr_k; subst htr_k
  obtain ⟨pq, _, hrpq, _, _, _⟩ := bind_some_inv hr5
  obtain ⟨hat_pq, _⟩ := receiveMessage_some_inv hrpq
  have hpq_eq : pqH = tr.length + 2 := by
    rcases hlok.2 with h2 | h3
    · exact h2
    · change pqH = tr.length + 3 at h3
      subst h3
      have hge_none {E : Type} [ExecTraceTypes.Has E] {t : ExecTrace} {i : Nat} {e : E}
          (hle : t.length ≤ i) (hat : t.at? i = some e) : False := by
        rw [at?_ge_length_eq t hle] at hat; cases hat
      exact False.elim (hge_none (by simp [RndE, NetE, length_append_eq]) hat_pq)
  subst hpq_eq
  -- Now run TripleRatchet.messageEncrypt forward cleanly
  have hlen1 : (tr.append (RndE 32)).length = tr.length + 1 := length_append_eq _ _
  have h_rnd_eq : ∀ t n, rnd t n = randTerm t n := fun _ _ => rfl
  have hpq_at : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1)).at? (tr.length + 2) =
      some (NetE (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1) := by
    rw [at?_append_same_eq (fun _ => rfl), if_pos' (by simp [length_append_eq, Nat.add_assoc])]
  have hruns_enc : Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl (tr.length + 2)) tr
      (tr.length + 6) (encTrCl tr me stH st cl) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    refine Runs.bind (Runs.getLocalState hat_st) ?_
    refine Runs.bind (Runs.guard _ hns) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    rw [hlen1, h_rnd_eq, h_rnd_eq]
    refine Runs.bind (Runs.receiveMessage hpq_at) ?_
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) ?_
    refine ⟨?_, ?_⟩
    · rw [(Runs.sendMessage _ _).1]
      simp [RndE, NetE, EvT, StT, length_append_eq, Nat.add_assoc]
    · rw [(Runs.sendMessage _ _).2]
      simp only [encTrCl, encSt, encMsg, RndE, NetE, EvT, StT, length_append_eq]
      dsimp only [kdfCk, DY.Spqr.spqrSend, rnd]
  have hnext : (Step.messageEncrypt me stH cl (tr.length + 2)).next tr = encTrCl tr me stH st cl := by
    dsimp only [Step.next, Step.toInput]
    erw [stepIn_next]
    exact hruns_enc.2
  have hlen_enc : (encTrCl tr me stH st cl).length = tr.length + 7 := by
    simp only [encTrCl, length_append_eq, Nat.add_assoc]
  have hls : lastSent tr (encTrCl tr me stH st cl) =
      some (encMsg st (randTerm (tr.length + 1) cl)
        (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1
        (randTerm tr.length 32)) := by
    unfold lastSent
    rw [hlen_enc, if_pos' (by omega), show tr.length + 7 - 1 = tr.length + 6 by omega]
    apply getMessageSentAt_of_at?_net
    dsimp only [encTrCl]
    rw [at?_append_same_eq (fun _ => rfl), if_pos' (by simp [length_append_eq, Nat.add_assoc])]
  have hexp : exposures tr (encTrCl tr me stH st cl) = [] := by
    unfold exposures newIndices
    rw [hlen_enc, Nat.add_sub_cancel_left]
    have hpq_nil : (List.range' tr.length 7).filterMap (pqExposureAt (encTrCl tr me stH st cl)) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro j hj; rw [List.mem_range'_1] at hj
      unfold pqExposureAt; rw [DY.Trace.getEventAt_eq_1]
      dsimp only [encTrCl]
      repeat rw [at?_append_other_eq rfl]
      rw [at?_ge_length_eq tr (by omega)]
    have htr_nil : (List.range' tr.length 7).filterMap (trExposureAt (encTrCl tr me stH st cl)) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro j hj; rw [List.mem_range'_1] at hj
      unfold trExposureAt; rw [DY.Trace.getEventAt_eq_1]
      dsimp only [encTrCl]
      repeat first
        | rw [at?_append_other_eq rfl]
        | rw [at?_append_same_eq (fun _ => rfl)]
      simp only [length_append_eq, Nat.add_assoc]
      by_cases hj4 : j = tr.length + 4
      · subst hj4; simp
      · by_cases hj3 : j = tr.length + 3
        · subst hj3; simp
        · rw [if_neg' hj4, if_neg' hj3, at?_ge_length_eq tr (by omega)]
    rw [hpq_nil, htr_nil]; rfl
  have hnr : newRandoms tr (encTrCl tr me stH st cl) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) cl, cl)] := by
    unfold newRandoms newIndices
    rw [hlen_enc, Nat.add_sub_cancel_left]
    have hat_r : ∀ k : Nat, k < 7 →
        ((encTrCl tr me stH st cl).at? (tr.length + k) : Option DY.Random.ExecEntryT) =
        if k = 0 then some (RndE 32) else if k = 1 then some (RndE cl) else none := by
      intro k hk
      dsimp only [encTrCl]
      repeat first
        | rw [at?_append_other_eq rfl]
        | rw [at?_append_same_eq (fun _ => rfl)]
      simp only [length_append_eq, Nat.add_assoc]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp
        · have hne1 : tr.length + k ≠ tr.length + 1 := by omega
          have hne0 : tr.length + k ≠ tr.length := by omega
          rw [if_neg' hk0, if_neg' hk1, if_neg' hne1, if_neg' hne0]
          exact at?_ge_length_eq tr (by omega)
    have hrange : List.range' tr.length 7 =
        [tr.length + 0, tr.length + 1, tr.length + 2, tr.length + 3,
         tr.length + 4, tr.length + 5, tr.length + 6] := by
      simp [List.range', Nat.add_assoc]
    rw [hrange]
    dsimp only [List.filterMap]
    rw [hat_r 0 (by decide), hat_r 1 (by decide), hat_r 2 (by decide),
        hat_r 3 (by decide), hat_r 4 (by decide), hat_r 5 (by decide), hat_r 6 (by decide)]
    simp [Option.map, RndE, Nat.add_zero]
  refine ⟨st, hat_st, rfl, hnext, ?_, ?_, ?_⟩
  · rw [hnext]; exact hls
  · rw [hnext]; exact hexp
  · rw [hnext, hnr]
    dsimp only [encDraws, List.filter]
    rcases cl with _ | cl'
    · rfl
    · rw [if_neg' (Nat.succ_ne_zero cl')]; rfl

theorem drs_outs_of_stepView_send
    {inp : VisEntry} {drs₀ drs outs : List VisEntry} {vo : VisEntry}
    (houts : ∃ v, outs = [v] ∧ v.kind = .send)
    (heq : inp :: (drs ++ outs) = inp :: (drs₀ ++ [vo])) :
    drs = drs₀ ∧ outs = [vo] := by
  have h1 := (List.cons.inj heq).2
  obtain ⟨v, rfl, _⟩ := houts
  have hl := congrArg List.length h1
  simp only [List.length_append, List.length_singleton] at hl
  have hdrs : drs = drs₀ := (List.append_inj h1 (by omega)).1
  subst hdrs
  exact ⟨rfl, List.append_cancel_left h1⟩

