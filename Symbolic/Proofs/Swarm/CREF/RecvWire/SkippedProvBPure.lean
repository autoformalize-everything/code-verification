/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Skipped-Key `ProvB` Provenance Lemmas for `RecvWire`

Proves `rIdx_eq_two_of_provB`, `honestSkelUniq_skipped`, `spineRkK_of_skippedKeyStored`, and
`skippedFreshAliasExclB_of_reach` on reachable composed traces.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPureRcv

open DY.Libsignal.TripleRatchet (traceLength)
open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (storeLocalState_eq_1)
open DY.ProtocolEvent (logEvent_eq_1)

cref_open
cref_open_tr
open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain findRecvChain setRecvChain
  recvChainFor consumeMessageKey chainKeyAt kdfCk createChain TRState TREvent TRSignalMsg
  spqrB2A logSkippedKeys logMessageKeyAndStore verifyMacAndDecrypt)
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry)
open Symbolic.Swarm.CREF.TR.RecvDecStep (provEvTR_reachable)
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.COMPOSED.CompTrace hiding run_bind_fst run_bind_snd NetE
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.Swarm.Compress.CompPres (QuietAppendPres)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.PQXDH (serializedIk)

section ProvRIdx2Proof

private abbrev RecvKeysUnique (l : List RecvChain) : Prop :=
  ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.ratchetKey = c₂.ratchetKey → c₁ = c₂

private theorem recvKeysUnique_setRecvChain {l : List RecvChain} (c' : RecvChain)
    (h : RecvKeysUnique l) : RecvKeysUnique (setRecvChain l c') := by
  intro c₁ h₁ c₂ h₂ hrk
  obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨d₂, hd₂, rfl⟩ := List.mem_map.mp h₂
  have hrk_pres : ∀ d : RecvChain,
      (if d.ratchetKey == c'.ratchetKey then c' else d).ratchetKey = d.ratchetKey := fun d => by
    split
    · next hEq => exact (beq_iff_eq.mp hEq).symm
    · rfl
  rw [h d₁ hd₁ d₂ hd₂ (by rw [← hrk_pres d₁, ← hrk_pres d₂, hrk])]

private theorem recvKeysUnique_append_singleton {l : List RecvChain} {c1 : RecvChain}
    (h : RecvKeysUnique l) (hfind : findRecvChain l c1.ratchetKey = none) :
    RecvKeysUnique (l ++ [c1]) := by
  have hnot : ∀ d ∈ l, d.ratchetKey ≠ c1.ratchetKey := fun d hd heq =>
    absurd (beq_iff_eq.mpr heq) (List.find?_eq_none.mp hfind d hd)
  intro d₁ h₁ d₂ h₂ hrk
  rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
  · exact h d₁ h₁ d₂ h₂ hrk
  · rw [List.mem_singleton.mp h₂] at hrk; exact absurd hrk (hnot d₁ h₁)
  · rw [List.mem_singleton.mp h₁] at hrk; exact absurd hrk.symm (hnot d₂ h₂)
  · rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂]

private def SkippedEventRIdx2At (tr : ExecTrace) (pk : DY.Bytes) (n : UInt32) (rIdx src : Nat) : Prop :=
  (∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain) (fresh : Bool) (seed' : DY.Bytes) (c₀' : RecvChain),
    TR.G1.TRStateStoredAt p₀ st₀ src tr ∧
    recvChainFor st₀.toDRState pk = some (c₀, fresh) ∧
    consumeMessageKey c₀ n = some (seed', c₀')) ∨ rIdx = 2

private theorem skippedEventRIdx2At_mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {pk : DY.Bytes} {n : UInt32} {rIdx src : Nat} (h : SkippedEventRIdx2At tr pk n rIdx src) :
    SkippedEventRIdx2At tr' pk n rIdx src :=
  h.elim (fun ⟨p₀, st₀, c₀, fresh, seed', c₀', hst₀, hrc, hcons⟩ =>
    .inl ⟨p₀, st₀, c₀, fresh, seed', c₀', trStateStoredAt_mono hle hst₀, hrc, hcons⟩) Or.inr

private def ProvRIdx2Inv (tr : ExecTrace) : Prop :=
  (∀ p st i, TR.G1.TRStateStoredAt p st i tr → RecvKeysUnique st.recv) ∧
  (∀ s pk n seed rIdx src skIdx, tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) skIdx →
    SkippedEventRIdx2At tr pk n rIdx src)

private theorem ProvRIdx2Inv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    {x : E} (h : ProvRIdx2Inv tr)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option StEntry) =
      none := by rfl)
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option TREntry) =
      none := by rfl) : ProvRIdx2Inv (tr.append x) :=
  ⟨fun p st i hst => h.1 p st i (trStateStoredAt_append_other hnone_st hst),
   fun s pk n seed rIdx src skIdx hl =>
    skippedEventRIdx2At_mono (Trace.append_le tr x)
      (h.2 s pk n seed rIdx src skIdx (eventLoggedAt_append_other hnone_tr hl))⟩

private theorem ProvRIdx2Inv.append_tr {tr : ExecTrace} {ev : TREvent} (h : ProvRIdx2Inv tr)
    (hev : ∀ s pk n seed rIdx src, ev ≠ TREvent.SkippedKeyStored s pk n seed rIdx src :=
      by intros; rintro ⟨⟩) : ProvRIdx2Inv (tr.append (TREvE ev)) :=
  ⟨fun p st i hst => h.1 p st i (trStateStoredAt_append_other rfl hst),
   fun s pk n seed rIdx src skIdx hl =>
    skippedEventRIdx2At_mono (Trace.append_le tr _) ((eventLoggedAt_append_same hl).elim
      (fun ⟨_, hl0⟩ => h.2 s pk n seed rIdx src skIdx hl0)
      (fun ⟨_, heq⟩ => absurd heq (hev s pk n seed rIdx src)))⟩

private theorem ProvRIdx2Inv.append_st {tr : ExecTrace} {me : Participant} {st₀ : TRState}
    (h : ProvRIdx2Inv tr) (huniq : RecvKeysUnique st₀.recv) :
    ProvRIdx2Inv (tr.append (TRStE me st₀)) :=
  ⟨fun p st i hst => (trStateStoredAt_append_same hst).elim
      (fun ⟨_, hst0⟩ => h.1 p st i hst0) (fun ⟨_, _, heq⟩ => heq ▸ huniq),
   fun s pk n seed rIdx src skIdx hl =>
    skippedEventRIdx2At_mono (Trace.append_le tr _)
      (h.2 s pk n seed rIdx src skIdx (eventLoggedAt_append_other rfl hl))⟩

private theorem consumeMessageKey_skipped_rIdx2 {c c' : RecvChain} {counter n : UInt32}
    {seed : DY.Bytes} {j : Nat} (h : consumeMessageKey c counter = some (seed, c'))
    (hj : j < counter.toNat - c.index.toNat) (hn : n.toNat = c.index.toNat + j) :
    ∃ seed' c₀', consumeMessageKey c n = some (seed', c₀') := by
  unfold consumeMessageKey at h ⊢
  split at h; · cases h
  rename_i hlt; split at h; · cases h
  rename_i hjump; split at h; · cases h
  rename_i hne
  have hlt' : c.index.toNat ≤ counter.toNat := by rw [UInt32.lt_iff_toNat_lt] at hlt; omega
  have hcn : counter.toNat < 4294967296 := counter.toNat_lt
  have h1 : ¬ (n < c.index) := by rw [UInt32.lt_iff_toNat_lt]; omega
  have h2 : ¬ (n.toNat - c.index.toNat > DY.Libsignal.TripleRatchet.maxForwardJumps) := by
    have := Nat.le_of_not_gt hjump; omega
  have h3 : ¬ (n = DY.Libsignal.TripleRatchet.u32Max) := fun heq => by
    have := congrArg UInt32.toNat heq; change n.toNat = 4294967295 at this; omega
  simp only [h1, h2, h3, ↓reduceIte]
  exact ⟨_, _, rfl⟩

private theorem ProvRIdx2Inv.decryptTail {tr : ExecTrace} (h : ProvRIdx2Inv tr)
    (me : Participant) (srcIdx : Nat) (st : TRState) (msg : TRSignalMsg) (c c' : RecvChain)
    (seed pqSalt m spqr' : DY.Bytes) (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (huniq : RecvKeysUnique st.recv)
    (hsk : ∀ (t' : ExecTrace) (k : Nat) (n : UInt32),
      k < msg.counter.toNat - c.index.toNat → n.toNat = c.index.toNat + k → tr ≤ t' →
      SkippedEventRIdx2At t' msg.ratchetKey n c.rIdx srcIdx) :
    ProvRIdx2Inv ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val :=
  step_decryptTail me srcIdx st msg c c' seed pqSalt m spqr' hcons h
    (fun t' k n hk hn hle hPt =>
      ⟨fun p s i hst => hPt.1 p s i (trStateStoredAt_append_other rfl hst),
       fun s pk n' sd r' sc sk hl =>
        skippedEventRIdx2At_mono (Trace.append_le _ _) ((eventLoggedAt_append_same hl).elim
          (fun ⟨_, hl0⟩ => hPt.2 s pk n' sd r' sc sk hl0)
          (fun ⟨_, heq⟩ => by
            injection heq with _ hpk hn' _ hr' hsc
            subst hpk hn' hr' hsc
            exact hsk t' k n hk hn hle))⟩)
    (fun _ _ _ hSkip => hSkip.append_tr.append_tr.append_st (recvKeysUnique_setRecvChain c' huniq))

private theorem provRIdx2Inv_reachable {tr : ExecTrace} (hreach : tr.Reachable reachability) :
    ProvRIdx2Inv tr :=
  QuietAppendPres.reachable_induction
    ⟨fun _ _ _ h => by simp [TR.G1.TRStateStoredAt, DY.Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ _ h => by
       simp [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.length_eq_1] at h⟩
    { net := fun _ h => h.append_other, rnd := fun _ h => h.append_other
      pqEv := fun _ _ h => h.append_other, pqSpk := fun _ _ h => h.append_other
      pqSt := fun _ _ h => h.append_other
      trExpose := fun ev htr h => h.append_tr (by rintro _ _ _ _ _ _ rfl; cases htr) }
    (fun a b idH regB bh _ ih => step_aliceStart a b idH regB bh ih ih.append_other
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ih.append_other.append_other.append_other.append_other.append_other.append_other.append_tr.append_other.append_st
          fun _ h₁ _ h₂ _ => by
            dsimp only [aliceInitSt] at h₁ h₂
            rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂])
    (fun b a kh regA mh pq sp _ ih => step_bobStart b a kh regA mh pq sp ih ih.append_other
      (fun _ _ _ _ _ => ih.append_other.append_other)
      (fun _ _ _ _ _ _ _ => ih.append_other.append_other.append_other)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ _ h4 _ =>
        h4.append_other.append_tr.append_tr.append_other.decryptTail _ _ _ _ _ _ _ _ _ _ hcons
          (fun _ h₁ _ h₂ _ => by
            dsimp only [bobRatchetSt] at h₁ h₂
            rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂])
          (fun _ _ _ _ _ _ => .inr rfl))
    (fun me stH cLen pq _ ih => step_messageEncrypt me stH cLen pq ih
      (fun _ _ _ => ih.append_other.append_other.append_other)
      fun st _ hst _ _ _ =>
        ProvRIdx2Inv.append_other (ProvRIdx2Inv.append_st
          (ProvRIdx2Inv.append_tr (ProvRIdx2Inv.append_tr
            ih.append_other.append_other.append_other)) (ih.1 _ st _ hst)))
    (fun me stH msgH pq sp _ ih => step_messageDecrypt me stH msgH pq sp ih ih.append_other
      (fun _ _ _ _ _ ht _ =>
        ht.elim (fun h => h ▸ ih.append_other) (fun h => h ▸ ih.append_other.append_other))
      (fun st msg _ c c' _ _ _ _ _ hst _ _ _ hfind hcons _ _ _ _ =>
        ih.append_other.decryptTail _ _ _ _ _ _ _ _ _ _ hcons (ih.1 _ st _ hst)
          fun _ k n hk hn hle =>
            let ⟨_, _, hc0⟩ := consumeMessageKey_skipped_rIdx2 hcons hk hn
            .inl ⟨_, st, c, false, _, _,
              trStateStoredAt_mono (Trace.le_trans _ _ _ (Trace.append_le _ _) hle) hst,
              by unfold recvChainFor; rw [hfind], hc0⟩)
      (fun st0 msg _ c' _ _ _ _ _ hst0 _ _ _ hfind hlo hcons _ _ _ _ =>
        ih.append_other.append_other.append_tr.append_tr.decryptTail _ _ _ _ _ _ _ _ _ _ hcons
          (fun a ha b hb => recvKeysUnique_append_singleton (ih.1 _ st0 _ hst0) hfind
            a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb))
          fun _ k n hk hn hle =>
            let ⟨_, _, hc0⟩ := consumeMessageKey_skipped_rIdx2 hcons hk hn
            .inl ⟨_, st0, nextRecvChain st0 msg.ratchetKey, true, _, _,
              trStateStoredAt_mono (Trace.le_trans _ _ _
                (Trace.le_trans _ _ _ (Trace.append_le _ _)
                  (Trace.le_trans _ _ _ (Trace.append_le _ _)
                    (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)))) hle)
                hst0,
              by unfold recvChainFor; rw [hfind]; simp [hlo, nextRecvChain], hc0⟩))
    (fun me stH msgH evH pq sp _ ih => step_messageDecryptSkipped me stH msgH evH pq sp ih
      (fun _ _ _ _ _ => ih.append_other)
      fun st _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ _ _ _ _ _ _ =>
        ih.append_other.append_tr.append_tr.append_tr.append_st (ih.1 _ st _ hst))
    hreach

end ProvRIdx2Proof

theorem rIdx_eq_two_of_provB
    {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {s : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    {p_src : Participant} {st_src : TRState} {c₀ : RecvChain}
    (hlog : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx srcIdx) skIdx)
    (hst_src : TR.G1.TRStateStoredAt p_src st_src srcIdx tr) (hc₀_mem : c₀ ∈ st_src.recv)
    (hrk₀ : c₀.ratchetKey = pk) (hlt : n < c₀.index) :
    rIdx = 2 := by
  have hInv := provRIdx2Inv_reachable hreach
  rcases hInv.2 s pk n seed rIdx srcIdx skIdx hlog with
    ⟨_, st₀, c, _, _, _, hst₀, hrc, hcons⟩ | hrIdx2
  · have hst_eq : st₀ = st_src := by
      unfold TR.G1.TRStateStoredAt at hst₀ hst_src; rw [hst_src] at hst₀
      injection hst₀ with hst₀; cases hst₀; rfl
    subst hst_eq
    unfold recvChainFor at hrc
    cases hfind : findRecvChain st₀.recv pk with
    | none =>
      exact absurd (beq_iff_eq.mpr hrk₀) (List.find?_eq_none.mp hfind c₀ hc₀_mem)
    | some c_found =>
      simp only [hfind, Option.some.injEq, Prod.mk.injEq] at hrc; obtain ⟨rfl, _⟩ := hrc
      obtain ⟨hc_mem, hc_rk⟩ := TR.G1.mem_recv_of_findRecvChain_eq_some hfind
      rw [hInv.1 p_src st₀ srcIdx hst_src c_found hc_mem c₀ hc₀_mem (hc_rk.trans hrk₀.symm)] at hcons
      unfold consumeMessageKey at hcons
      split at hcons
      · cases hcons
      · exact absurd hlt ‹_›
  · exact hrIdx2

theorem honestSkelUniq_skipped
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (p₀ : Participant) (st_s st₀ : TRState) (msg₀ : TRSignalMsg)
    (mkSeed : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (hst_s : st_s ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p₀) msg₀.ratchetKey msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hsh : (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
      (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed := by
  obtain ⟨p_s, i_s, hst_s_at⟩ := TR.G1.trStateStoredAt_of_mem_availableStates hst_s
  obtain ⟨rk1, k, j, hcks, hrk⟩ := TR.G1.stCksIsCreateChain_of_stored hreach hst_s_at
  have hckOut : TR.G1.Spine.ckOut true (chainKeyAt (createChain rk1 k st_s.dhs).2 j) =
      (kdfCk st_s.cks).2 := by rw [← hcks]; rfl
  have hRkTwin : TR.G1.Spine.RkTwinStmt interpretation S g (runTraceMoves r₀ ms) :=
    TR.G1.Spine.rkTwin interpretation S g hreach
      (TR.G1.Spine.aliceBobTwin_of_reachable interpretation S g hreach hKem32)
  have heq := TR.G1.Spine.twin_root interpretation S g hreach
    (TR.G1.Spine.rootTwin interpretation S g hreach hKem32 hRkTwin)
    (.inl ⟨p_s, st_s, i_s, j, hst_s_at, hcks, rk1, k, rfl, hrk⟩) j true
    (good_of_skippedKeyStored hreach hlog) (fun _ => id) (fun _ => id) (hckOut.symm ▸ hsh)
  exact hckOut ▸ heq

/-- Every `SkippedKeyStored` seed `mkSeed` on a reachable trace is a role-`false` `SpineRkK` term. -/
theorem spineRkK_of_skippedKeyStored (r₀ : ProtocolSetup) (ms : List Move) {s : SessionInfo}
    {pk mkSeed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored s pk n mkSeed rIdx srcIdx) skIdx) :
    TR.G1.Spine.SpineRkK (·.AttackerKnows (runTraceMoves r₀ ms))
      (TR.G1.Spine.LoggedIkmRk (runTraceMoves r₀ ms)) false mkSeed := by
  have hprov := provEvTR_reachable hreach s pk n mkSeed rIdx srcIdx skIdx hlog
  rcases hprov.2.2 with ⟨_, st_src, c₀, _, _, hst_src, _, hrc, hcmk⟩ |
      ⟨p_src, st_src, c₀, hst_src, hsinf, hinit, hc₀_mem, hrk₀, hrIdx₀, hlt⟩
  · have hc₀_sp := TR.G1.Spine.spineRkK_recvChainFor
      (TR.G1.Spine.spStateRkK_runTrace (TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms hst_src))
      (TR.G1.Spine.attackerKnows_x25519Key hprov.1) hrc
    rw [(TR.G1.consumeMessageKey_eq_spine hcmk).1]; exact .ckStep2 (spineRkK_chainKeyAt _ hc₀_sp)
  · have hrIdx2 := rIdx_eq_two_of_provB hreach hlog hst_src hc₀_mem hrk₀ hlt
    have hInv := Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach
    obtain ⟨_, _, _, ⟨_, _, _, hses₁, _, _, hrecv₁⟩, _⟩ := hInv.stateOK p_src st_src srcIdx hst_src
    obtain ⟨_, _, _, ck₀₁, hroot₁, hck₁⟩ := hrecv₁ c₀ hc₀_mem
    obtain ⟨_, _, _, _, _, ck₀₂, hses₂, hroot₂, hmk⟩ :=
      hInv.eventOK (TREvent.SkippedKeyStored s pk n mkSeed rIdx srcIdx) ⟨skIdx, hlog⟩
    obtain ⟨hikm_eq, hdh_eq⟩ := spb_compSessionAt_resp_ikm_dh_eq (hsinf ▸ hses₁) hses₂ (hsinf ▸ hinit)
    have hck₀_eq : ck₀₂ = ck₀₁ := by
      rw [hrIdx₀, hrIdx2] at hroot₁; rw [hrIdx2] at hroot₂
      dsimp only [Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1] at hroot₁ hroot₂
      rw [hroot₁, hroot₂, hikm_eq, hdh_eq]
    have hc₀_sp := TR.G1.Spine.spineRkK_recvChain_runTrace
      (TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms hst_src) hc₀_mem
    rw [hck₁] at hc₀_sp; rw [hmk, hck₀_eq]
    exact .ckStep2 (spineRkK_chainKeyAt _ (spineRkK_of_chainKeyAt c₀.index.toNat hc₀_sp))

open Symbolic.Swarm.COMPOSED.CompRatchet in
theorem skippedFreshAliasExclB_of_reach (interpretation : ExternInterpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms₁ : List Move}
    {τ₁ : List MachineEvent} (hreach : (runTraceMoves r₀ ms₁).Reachable reachability) :
    SkippedFreshAliasExclB interpretation r₀ S g ms₁ τ₁ := by
  intro p _ _ m st₀ st_prov _ pk seed _ msg₀ rIdx srcIdx skIdx c₀ _
    _ _ _ hver₀ hctr₀ _ _ hst_prov _ hseed_pk _ hlog _ _ hrcf _ _ _ _ _ _
    ⟨_, _, c_src, hst₀_src_at, _, _, hc_src, hc_src_rk, _, hlt⟩
  have hrIdx2 := rIdx_eq_two_of_provB hreach hlog hst₀_src_at hc_src hc_src_rk hlt
  have hrs := hseed_pk { msg₀ with ratchetKey := pk } hver₀ rfl rfl
  unfold recvSeed at hrs; simp only [hver₀, ↓reduceIte, hrcf, hctr₀] at hrs
  obtain ⟨⟨seed', _⟩, hcons, hseed_eq⟩ := Option.map_eq_some_iff.mp hrs
  dsimp only at hseed_eq; subst hseed_eq
  have hc₀_ck_idx : c₀.chainKey = (createChain st_prov.rk pk st_prov.dhs).2 ∧ c₀.index = 0 := by
    unfold recvChainFor at hrcf
    cases hfc : findRecvChain st_prov.recv pk with
    | none =>
      simp only [hfc] at hrcf; split at hrcf; · cases hrcf
      · injection hrcf with hp; injection hp with hc _; subst hc; exact ⟨rfl, rfl⟩
    | some _ => simp only [hfc] at hrcf; injection hrcf with hp; injection hp with _ hb; cases hb
  have hseed_prov : seed' = (kdfCk (chainKeyAt (createChain st_prov.rk pk st_prov.dhs).2
      (UInt32.ofBitVec m.counter).toNat)).2 := by
    have hsp := (TR.G1.consumeMessageKey_eq_spine hcons).1; rwa [hc₀_ck_idx.1, hc₀_ck_idx.2] at hsp
  have hInv := compScheduleInv_reachable hreach
  obtain ⟨p_prov, j_prov, hst_prov_at⟩ := TR.G1.trStateStoredAt_of_mem_availableStates hst_prov
  obtain ⟨hrIdx_pos, _, _, ⟨_, _, _, _, hrk_p, _, _⟩, _⟩ := hInv.stateOK p_prov st_prov j_prov hst_prov_at
  obtain ⟨_, _, _, _, _, _, _, hroot_e, hseed_e⟩ :=
    hInv.eventOK (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed' rIdx srcIdx)
      ⟨skIdx, hlog⟩
  have hsd_prov : saltDepth seed' = 5 + 2 * st_prov.rIdx + (UInt32.ofBitVec m.counter).toNat := by
    have hrk_sd := hrk_p.saltDepth_eq; simp only [saltDepth_pqxdhKdf_rk] at hrk_sd
    rw [hseed_prov, saltDepth_kdfCk_snd, saltDepth_chainKeyAt, saltDepth_createChain_snd, hrk_sd]; omega
  have hsd_ev : saltDepth seed' = 5 + (UInt32.ofBitVec m.counter).toNat := by
    have hck_sd := hroot_e.saltDepth_eq; rw [hrIdx2] at hck_sd
    rw [hseed_e, saltDepth_kdfCk_snd, saltDepth_chainKeyAt, hck_sd]; omega
  omega

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
