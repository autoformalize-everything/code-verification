/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.ModelBridge
public import Symbolic.Proofs.Swarm.CREF.ModelMono -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead

/-!
# Stamp Premises from `MatchedPrefix`

Establishes `CBadStamps` on every prefix run `ms.take i` (and on `ms` itself) of a
`MatchedPrefix` at any bound `n ≥ (runTraceMoves r ms).length`, along with stamp bounds on
visible entries and setup terms.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg trMsgKeys
  computeMac consumeMessageKey recvChainFor skippedSeeds RecvChain)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt StateStampsLt VisStampsLt TraceEntriesLt
  TREntry TRSignalMsgStampsLt ChainStampsLt stampsLt_rand_of_lt stampsLt_parseTrSignalMsg
  stampsLt_trMsgKeys stampsLt_computeMac stampsLt_symDec stampsLt_kdfCk stampsLt_chainKeyAt
  stampsLt_recvChainFor stampsLt_consumeMessageKey traceEntriesLt_knows traceEntriesLt_at?_tr
  traceEntriesLt_of_reachable)

/-! ## Visible-trace and setup stamp bounds -/

private theorem cbadG2_runMoves_visStampsLt {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} :
    ∀ (L : List Move) (tr : ExecTrace), OpkNetOK tr → (runMoves L tr).1.length ≤ ts →
      TraceEntriesLt i S g ts (runMoves L tr).1 →
      ∀ v ∈ (runMoves L tr).2, VisStampsLt i S g ts v
  | [], _, _, _, _, _, hv => by cases hv
  | m :: ms, tr, hs, hlen, htr, v, hv => by
    simp only [runMoves] at hv hlen htr
    rcases List.mem_append.mp hv with hm | hms
    · exact TR.FreshSigma.visOf_visStampsLt m tr hs (runMoves_le ms (m.next tr)) hlen htr hm
    · exact cbadG2_runMoves_visStampsLt ms (m.next tr) (hs.next m) hlen htr v hms

theorem cbadG2_runVis_visStampsLt {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {r₀ : ProtocolSetup} {ms : List Move}
    (hrun : ModelRun r₀ ms) (hts : (runTraceMoves r₀ ms).length ≤ ts)
    {v : VisEntry} (hv : v ∈ runVis r₀ ms) :
    VisStampsLt i S g ts v :=
  cbadG2_runMoves_visStampsLt (r₀.setupMove :: ms) DY.Trace.nil opkNetOK_nil hts
    (traceEntriesLt_of_reachable i S g ts hrun.2.2.1.1 hts) v hv

theorem cbadG2_fst_lt_of_mem_setupRandomsAt {r : ProtocolSetup} (hNe : r.alice ≠ r.bob)
    {p : Nat × Nat} (hp : p ∈ setupRandomsAt r) : p.1 < (setupTrace r).length := by
  have hlen : (setupTrace r).length = if r.withOpk then 26 else 22 := by
    rw [TR.setupTrace_eq r hNe]
    cases r.withOpk <;>
      simp only [↓reduceIte, Bool.false_eq_true, TR.setupTr5, TR.setupTr4, TR.setupTr3,
        TR.setupTr2, TR.setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]
  rw [TR.setupRandomsAt_eq r hNe] at hp; rw [hlen]
  rcases p with ⟨p1, p2⟩; cases hOpk : r.withOpk <;> simp_all <;> omega

theorem cbadG2_stampsLt_setupPublic {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {r₀ : ProtocolSetup} {ms : List Move} {ts : Nat}
    (hts : (runTraceMoves r₀ ms).length ≤ ts)
    (htr : TraceEntriesLt i S g ts (runTraceMoves r₀ ms)) (k : Nat) :
    StampsLt i S g ts (setupPublic r₀ k) := by
  have hsetup_le : (setupTrace r₀).length ≤ ts :=
    Nat.le_trans (DY.Trace.length_le _ _ (Refinement.setupTrace_le_runTrace r₀ ms)) hts
  have hpos := TR.FreshSigma.setupTrace_length_pos r₀
  unfold setupPublic
  rcases hget : (setupSent r₀)[k]? with _ | t
  · exact stampsLt_rand_of_lt i S g 0 (by omega)
  · exact traceEntriesLt_knows htr (setupSent_known (List.mem_of_getElem? hget))

/-! ## Trial and salt stamp closure -/

section Closure

variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {g : Ghost} {ms : List Move} {n : Nat}

theorem cbadG2_stampsLt_skippedSeeds {c : RecvChain} {ctr : UInt32}
    (hc : ChainStampsLt interpretation S g n c) :
    ∀ u ∈ skippedSeeds c ctr, StampsLt interpretation S g n u := fun u hu => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
  exact (stampsLt_kdfCk (stampsLt_chainKeyAt j hc.2)).2

theorem cbadG2_stampsLt_saltTerms {peerIk myIk : DY.Bytes} {msg : TRSignalMsg}
    {seed salt : DY.Bytes} (hpeer : StampsLt interpretation S g n peerIk)
    (hmy : StampsLt interpretation S g n myIk)
    (hmsg : TRSignalMsgStampsLt interpretation S g n msg)
    (hseed : StampsLt interpretation S g n seed) (hsalt : StampsLt interpretation S g n salt) :
    ∀ u ∈ [(trMsgKeys salt seed).cipherKey, (trMsgKeys salt seed).macKey, (trMsgKeys salt seed).iv,
        computeMac (trMsgKeys salt seed).macKey peerIk myIk msg.wire] ++
        (DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext).toList,
      StampsLt interpretation S g n u := by
  obtain ⟨hck, hmk, hiv⟩ := stampsLt_trMsgKeys hsalt hseed
  intro u hu
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with ((rfl | rfl | rfl | rfl) | hu)
  · exact hck
  · exact hmk
  · exact hiv
  · exact stampsLt_computeMac hmk hpeer hmy hmsg.1
  · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext with
    | none => rw [hdec] at hu; cases hu
    | some m =>
      rw [hdec] at hu; obtain rfl := Option.some.inj (Option.mem_toList.mp hu)
      exact stampsLt_symDec hdec hmsg.2.2.2.1

theorem cbadG2_stampsLt_getMessageSentAt_of_entries {tr : ExecTrace}
    (htr : TraceEntriesLt interpretation S g n tr) {k : Nat} {u : DY.Bytes}
    (hu : tr.getMessageSentAt k = some u) : StampsLt interpretation S g n u := by
  simp only [DY.Trace.getMessageSentAt_eq_1] at hu
  rcases h' : (tr.at? k : Option Network.ExecEntryT) with _ | ⟨e⟩ <;> simp [h'] at hu
  subst hu; exact TR.FreshSigma.traceEntriesLt_at?_net htr h'

theorem cbadG2_stampsLt_skippedLogged_of_entries {tr : ExecTrace}
    (htr : TraceEntriesLt interpretation S g n tr) :
    ∀ i s pk ctr seed rIdx src, i < tr.length →
      tr.getEventAt TREvent i = some (.SkippedKeyStored s pk ctr seed rIdx src) →
      StampsLt interpretation S g n seed ∧ StampsLt interpretation S g n pk := by
  intro i s pk ctr seed rIdx src _ hget
  simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases he : (tr.at? i : Option TREntry) with _ | ⟨⟨ev⟩⟩ <;> rw [he] at hget
  · cases hget
  · injection hget with hEq; subst hEq; exact traceEntriesLt_at?_tr htr he

theorem cbadG2_getMessageSentAt_le {tr tr' : ExecTrace} (hle : tr ≤ tr') {k : Nat} {u : DY.Bytes}
    (hu : tr.getMessageSentAt k = some u) : tr'.getMessageSentAt k = some u := by
  simp only [DY.Trace.getMessageSentAt_eq_1] at hu ⊢
  rcases h' : (tr.at? k : Option Network.ExecEntryT) with _ | e
  · simp [h'] at hu
  · rw [h'] at hu
    have h1 := DY.Trace.at?_le (EntryT := Network.ExecEntryT) tr tr' k hle
    rw [h'] at h1; rw [h1]; exact hu

theorem cbadG2_honestKeysFrom_sent : ∀ (ms : List Move) (tr : ExecTrace) (u : DY.Bytes),
    u ∈ honestKeysFrom tr ms → ∃ k, (runMoves ms tr).1.getMessageSentAt k = some u
  | [], _, _, hu => by simp [honestKeysFrom] at hu
  | m :: ms, tr, u, hu => by
    unfold honestKeysFrom at hu
    rcases List.mem_append.mp hu with hu | hu
    · refine ⟨tr.length + 2, cbadG2_getMessageSentAt_le (runMoves_le ms (m.next tr)) ?_⟩
      cases m <;> simp at hu; all_goals exact hu
    · exact cbadG2_honestKeysFrom_sent ms (m.next tr) u hu

theorem cbadG2_stampsLt_honestSalts_of_entries
    (htr : TraceEntriesLt interpretation S g n (runTraceMoves r ms)) :
    ∀ s ∈ honestSalts r ms, StampsLt interpretation S g n s := fun s hs => by
  rcases List.mem_cons.mp hs with rfl | hs
  · exact TR.FreshSigma.stampsLt_zeroKey interpretation S g n
  · obtain ⟨k, hk⟩ := cbadG2_honestKeysFrom_sent ms (setupTrace r) s hs
    exact cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

theorem cbadG2_stateStampsLt_availableStates {tr : ExecTrace}
    (htr : TraceEntriesLt interpretation S g n tr) {st : TRState}
    (hst : st ∈ availableStates r tr) : StateStampsLt interpretation S g n st := by
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  obtain ⟨e, hat, rfl⟩ := Option.map_eq_some_iff.mp he
  exact TR.FreshSigma.traceEntriesLt_at?_st htr hat

theorem cbadG2_stampsLt_ownKeys {tr : ExecTrace}
    (hstates : ∀ st ∈ availableStates r tr, StateStampsLt interpretation S g n st) (st : TRState)
    {msg : TRSignalMsg} (hmsg : TRSignalMsgStampsLt interpretation S g n msg) :
    ∀ k ∈ ownKeys r tr st msg, StampsLt interpretation S g n k := fun k hk => by
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hk
  exact (TR.FreshSigma.stampsLt_spqrRecvKey_pack interpretation S g n _).mpr
    ⟨(hstates st' (List.mem_filter.mp hst').1).2.2.2.2.2.1, hmsg.2.2.2.2⟩

theorem cbadG2_stampsLt_whisperTrials {tr : ExecTrace}
    (htr : TraceEntriesLt interpretation S g n tr)
    (hstates : ∀ st ∈ availableStates r tr, StateStampsLt interpretation S g n st)
    {msg : TRSignalMsg} (hmsg : TRSignalMsgStampsLt interpretation S g n msg) :
    ∀ ctx ∈ whisperTrials interpretation r S g tr msg, StampsLt interpretation S g n ctx.peerIk ∧
      StampsLt interpretation S g n ctx.myIk ∧
      (∀ u ∈ ctx.extra, StampsLt interpretation S g n u) ∧
      (∀ k ∈ ctx.ownSalts, StampsLt interpretation S g n k) ∧
      (∀ seed, ctx.seed? = some seed → StampsLt interpretation S g n seed) := by
  have hsk := cbadG2_stampsLt_skippedLogged_of_entries htr
  intro ctx hctx; unfold whisperTrials at hctx; split at hctx; swap; · cases hctx
  obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
  have hst := hstates st hst_mem
  have hown := cbadG2_stampsLt_ownKeys hstates st hmsg
  rcases List.mem_append.mp hctx_st with hchain | hskip
  · obtain ⟨c, hc_mem, hctx_c⟩ := List.mem_map.mp hchain
    have hc : ChainStampsLt interpretation S g n c := by
      rcases List.mem_append.mp hc_mem with hc_filt | hc_fresh
      · exact hst.2.2.2.2.2.2 c (List.mem_filter.mp hc_filt).1
      · refine stampsLt_recvChainFor (b := true) hst hmsg.2.2.1 ?_
        unfold recvChainFor; unfold DY.Libsignal.TripleRatchet.recvHalfStep at hc_fresh
        cases hfind : DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey with
        | some _ => simp [hfind] at hc_fresh
        | none =>
          cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey with
          | true => simp [hfind, hlo] at hc_fresh
          | false =>
            simp only [hfind, hlo, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc_fresh ⊢
            subst hc_fresh; rfl
    revert hctx_c; cases hcm : consumeMessageKey c msg.counter with
    | none =>
      dsimp only; rintro rfl
      exact ⟨hst.2.1, hst.1, fun _ hu => List.mem_singleton.mp hu ▸ hc.2,
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some sc =>
      rcases sc with ⟨seed, c'⟩; dsimp only; rintro rfl
      obtain ⟨hseed, hc'⟩ := stampsLt_consumeMessageKey hc hcm
      refine ⟨hst.2.1, hst.1, fun u hu => ?_, hown, fun _ hs => Option.some.inj hs ▸ hseed⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with (rfl | rfl) | hu
      · exact hc.2
      · exact hc'.2
      · exact cbadG2_stampsLt_skippedSeeds hc u hu
  · obtain ⟨idx, hidx_mem, hctx_idx⟩ := List.mem_filterMap.mp hskip
    have hlt := List.mem_range.mp hidx_mem
    revert hctx_idx; rcases hget : tr.getEventAt TREvent idx with _ | ev
    · intro h; cases h
    · cases ev with
      | SkippedKeyStored s pk ctr seed rIdx src =>
        dsimp only; split_ifs with hhit
        · intro hEq; injection hEq with hEq'; subst hEq'
          exact ⟨hst.2.1, hst.1, (fun _ h => nomatch h), hown,
            fun _ hs => Option.some.inj hs ▸ (hsk idx s pk ctr seed rIdx src hlt hget).1⟩
        · intro hEq; injection hEq with hEq'; subst hEq'
          exact ⟨hst.2.1, hst.1, (fun _ h => nomatch h), (fun _ h => nomatch h),
            fun _ hs => Option.some.inj hs ▸ (hsk idx s pk ctr seed rIdx src hlt hget).1⟩
        · intro h; cases h
      | _ => intro h; cases h

/-! ## Assembly on matched prefixes -/

theorem cbadG2_stamps_of_base (htr : TraceEntriesLt interpretation S g n (runTraceMoves r ms))
    (hvis : ∀ v ∈ runVis r ms, VisStampsLt interpretation S g n v)
    (hpre : ∀ t ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms), StampsLt interpretation S g n t)
    (hbob : ∀ ek ∈ bobDoneBaseKeys (runTraceMoves r ms), StampsLt interpretation S g n ek) :
    CBadStamps interpretation r S g ms n := by
  have hstates := fun st (hst : st ∈ availableStates r (runTraceMoves r ms)) =>
    cbadG2_stateStampsLt_availableStates (S := S) (g := g) (n := n) htr hst
  have hsalts := cbadG2_stampsLt_honestSalts_of_entries htr
  have htrials := fun (msg : TRSignalMsg) (hmsg : TRSignalMsgStampsLt interpretation S g n msg) =>
    cbadG2_stampsLt_whisperTrials (r := r) htr hstates hmsg
  refine ⟨htr, hvis, hpre, hbob, hstates, hsalts, cbadG2_stampsLt_skippedLogged_of_entries htr,
    fun st _ hmsg => cbadG2_stampsLt_ownKeys hstates st hmsg, htrials, fun t msg ht hp u hu => ?_⟩
  have hmsg := stampsLt_parseTrSignalMsg ht hp
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ht
  · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu
    have htr_ctx := htrials msg hmsg ctx hctx
    rcases List.mem_append.mp hu_ctx with hu_ex | hu_rest
    · exact htr_ctx.2.2.1 u hu_ex
    · revert hu_rest; cases hseed_eq : ctx.seed? with
      | none => intro h; cases h
      | some seed =>
        dsimp only; intro hu_flat
        obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hu_flat
        exact cbadG2_stampsLt_saltTerms htr_ctx.1 htr_ctx.2.1 hmsg
          (htr_ctx.2.2.2.2 seed hseed_eq) (hsalts salt hsalt) u hu_salt

/-- Every prefix `ms.take i` of a `MatchedPrefix` satisfies `CBadStamps` at
`n ≥ (runTraceMoves r ms).length`. -/
theorem cbadG2_stamps_of_matched_take {who : List Participant} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hn : (runTraceMoves r ms).length ≤ n) (i : Nat) :
    CBadStamps interpretation r S g (ms.take i) n := by
  have hrun := hmp.2.1
  have hreach := hrun.2.2.1.2.2 i
  have hle : (runTraceMoves r (ms.take i)).length ≤ n := by
    have h := DY.Trace.length_le _ _ (runTrace_le_append r (ms.take i) (ms.drop i))
    rw [List.take_append_drop] at h; omega
  have hvis : ∀ v ∈ runVis r (ms.take i), VisStampsLt interpretation S g n v := fun v hv => by
    refine cbadG2_runVis_visStampsLt hrun hn ?_
    have h := runVis_append r (ms.take i) (ms.drop i)
    rw [List.take_append_drop] at h; rw [h]; exact List.mem_append_left _ hv
  exact cbadG2_stamps_of_base (traceEntriesLt_of_reachable interpretation S g n hreach hle) hvis
    (cbadG2_stampsLt_prefixTerms interpretation S g r hreach hle hvis)
    (cbadG2_stampsLt_bobDoneBaseKeys_of_reachable interpretation S g hreach hle)

theorem cbadG2_stamps_of_matched {who : List Participant} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g ms τ) (hn : (runTraceMoves r ms).length ≤ n) :
    CBadStamps interpretation r S g ms n := by
  have h := cbadG2_stamps_of_matched_take hmp hn ms.length
  rwa [List.take_of_length_le (Nat.le_refl _)] at h

theorem cbadG2_stampsLt_getMessageSentAt (h : CBadStamps interpretation r S g ms n)
    {k : Nat} {u : DY.Bytes} (hu : (runTraceMoves r ms).getMessageSentAt k = some u) :
    StampsLt interpretation S g n u :=
  cbadG2_stampsLt_getMessageSentAt_of_entries h.entries hu

theorem cbadG2_stampsLt_bobDoneBaseKeys_take {who : List Participant} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g ms τ) (hn : (runTraceMoves r ms).length ≤ n)
    (i : Nat) {ek : DY.Bytes} (hek : ek ∈ bobDoneBaseKeys (runTraceMoves r (ms.take i))) :
    StampsLt interpretation S g n ek :=
  (cbadG2_stamps_of_matched_take hmp hn i).bobBaseKeys ek hek

end Closure

end Symbolic.Swarm.CREF
