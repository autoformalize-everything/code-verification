/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.CREF.Cli.World.HeldRecPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.XlateSteps
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import

/-!
# Prefix Explanation Translation and Pre-Key Excuse Transfer

Proves `xlate_inv_m {m : UAMode} : (m = .full → BrkMovesExist) → XlateInvSpecM m` and its
classical instantiation `xlate_inv : XlateInvSpec`: every clean prefix explanation of `evs`
translates to a clean `ExplainsCli` explanation of `flatEvents evs` with identical `Ghost`,
`runTrace`, `honestSalts`, `prefixTerms`, and `plaintextTerms`. Also proves `xlate_exc_p_m` and
`xlate_exc_p`, transferring `¬ CollisionAfterExplainedPrefixM` to refute
`PreKeyStartCollidesOrRejectsMoves`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.XlateInv

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Swarm.CREF.CliPure (coinSplit_append)
open _root_.DY.Libsignal.TripleRatchet (parseTrSignalMsg)
open Symbolic.Proofs.Swarm.UA.Base (flatEvents_append flatEvents_run_failedSend callsOf_append
  callStarts_flatEvents_length stepBundleIds_run_of_runMatches stepBundleIds_run_of_runRejected)
open Symbolic.Proofs.Swarm.UA.Defs (XlateInvSpec XlateExcPSpec runOk flatEntry flatExit
  failedSend flatEvent flatEvents callsOf SchedFits UAMode EnvMatchesM MatchesEventsAtM
  MatchesEventsM ReadCollisionCliM XlateInvSpecM XlateExcPSpecM)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (BrkMovesExist matchesEventsAtM_nil
  matchesEventsAtM_run1 matchesEventsAtM_run0 matchesEventsAtM_env matchesEventsAtM_rec
  matchesEventsM_snoc_rejected matchesEventsM_snoc_env envMatchesM_leak_iff explainsM_iff
  readCollisionCliM_iff collisionAfterM_iff nextEventCollidesM_iff preKeyExcM_iff)
open Symbolic.Proofs.Swarm.UA.XlateSteps (
  VisSendPtEq visSendPtEq_refl visSendPtEq_append visSendPtEq_reject_nil
  ptAtoms_eq_of_visSendPtEq prefixTerms_eq_of_visSendPtEq
  preKeyRepresentations_eq recvBody_iff recvCollision_iff bobStartCollision_iff
  stepIn_next stepIn_ok step_reachable
  eventMatchesEntry_of_bytesMatchEntry pendingPreKey_handles_of_reachable
  encSend_some_eq_encSendEntry gamma_randTerm_eq exposures_kind encDraws_kind encSend_kind
  run_bind_pure_isSome run_bind_pure_snd messageEncrypt_fail_not_ok aliceStart_ok_trOfOut
  bobStart_newRandoms_32 messageDecrypt_newRandoms_32 messageDecryptSkipped_newRandoms_32
  snoc_getElem?_cases NoReadColAt not_readCollision_of_noReadColAt noReadColAt_snoc
  callStarts_eq_of_coinSplit honestKeysFrom_append honestKeysOf_append
  prekeyCallsPos_snoc pathFaithful_append_of_prekeyCallsPos
  outcomeFaithfulCli2_snoc rngLengthsFaithfulCli_snoc
  stateLoadSub_append_steps stateLoadSub_snoc_none stateLoadSub_snoc_step
  AccInvM accInvM_nil accInvM_step_invisible_list accInvM_step_brk accInvM_step_invert)

private theorem accInvM_step_run0 {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc evs_rem : List CliEvent} {ev : RunEvent}
    {ss_acc : List Step} {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hsched : SchedFits (callsOf (evs_acc ++ .run ev :: evs_rem)) who ok)
    (hrej : RunRejected ev)
    (h : AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ τ' ms', AccInvM m interp r S who ok g (evs_acc ++ [.run ev]) ss_acc vis_acc τ' ms' := by
  have hrok : runOk ev = false := by
    unfold runOk; split
    · next out heq => exact False.elim (hrej out heq)
    · rfl
  by_cases hfs : failedSend ev = true
  · refine ⟨τ, ms, { h with
      cs := by rw [flatEvents_append, flatEvents_run_failedSend hfs, List.append_nil]; exact h.cs
      mev := matchesEventsM_snoc_rejected hrej h.mev }⟩
  · have hfs_f : failedSend ev = false := Bool.eq_false_iff.mpr hfs
    have hfe : flatEvents [.run ev] = [.recv ev.input, .rng ev.coins] := by
      simp only [flatEvents, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        flatEvent, hfs_f, flatEntry, flatExit]
      cases hc : ev.cmd with
      | send _ => simp [failedSend, hc, hrok] at hfs_f
      | init _ _ | recv _ | keygen _ _ =>
        cases hex : ev.exit with
        | none => rfl
        | some pr =>
          rcases pr with ⟨code, out⟩
          by_cases h0 : code = 0
          · subst h0; exact False.elim (hrej out hex)
          · simp [h0]
    have hcs_blk : CoinSplit [.recv ev.input, .rng ev.coins] [.recv ev.input] :=
      .keep (fun _ => nofun) (.split (pieces := []) (by simp) List.nil_prefix .nil)
    have hcalls_at : (callsOf (evs_acc ++ .run ev :: evs_rem))[(callsOf evs_acc).length]? =
        some (ev.party, false) := by rw [callsOf_append]; simp [callsOf, hfs_f, hrok]
    have hok_len : ok (callStarts τ).length = false := by
      rw [callStarts_eq_of_coinSplit h.cs, callStarts_flatEvents_length]
      exact hsched.2 _ _ _ hcalls_at
    have hpath' := pathFaithful_append_of_prekeyCallsPos h.clean.1.1 h.ppos [.recv ev.input]
    have hcl' : Clean interp r S who ok g (ms ++ [.reject []]) (τ ++ [.recv ev.input]) := by
      simpa using clean_snoc_reject ev.input [] h.clean hpath' hok_len
    have hvis_rej : (Move.reject []).vis (runTraceMoves r ms) =
        [⟨.recv, [], .unconstrained, none⟩] := by simp [Move.vis, exposures, newIndices]
    refine ⟨τ ++ [.recv ev.input], ms ++ [.reject []], {
      cs := by rw [flatEvents_append, hfe]; exact coinSplit_append h.cs hcs_blk
      clean := hcl'
      nr := noReadColAt_snoc (m := .reject []) h.clean.1.1 h.nr (fun _ _ _ hc => hc)
      ppos := prekeyCallsPos_snoc (m := .reject []) h.ppos (fun hp => nomatch hp)
      out2 := outcomeFaithfulCli2_snoc h.out2 (fun _ hok_true => by
        rw [matchedPrefix_callCount_eq h.clean.1.1, hok_len] at hok_true; cases hok_true)
      rng32 := rngLengthsFaithfulCli_snoc h.rng32 (fun _ v _ hv hk => by
        rw [hvis_rej] at hv; rcases List.mem_singleton.mp hv with rfl; cases hk)
      tr_eq := by rw [runTrace_snoc, reject_next, h.tr_eq]
      keys_eq := by rw [honestKeysFrom_append]; simp [honestKeysFrom, h.keys_eq]
      vpt := by
        rw [runVis_snoc, hvis_rej, ← List.append_nil vis_acc]
        exact visSendPtEq_append h.vpt visSendPtEq_reject_nil
      mev := matchesEventsM_snoc_rejected hrej h.mev
      sload := stateLoadSub_snoc_none h.sload rfl
    }⟩

theorem matchesEventsM_snoc_run1 {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {s : Step} {ev : RunEvent} {v : List VisEntry}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsM m interp r S g tr ss evs vis)
    (hrm : RunMatches interp r S g (runSteps ss tr) s ev v (activeBundleIds evs)) :
    MatchesEventsM m interp r S g tr (ss ++ [s]) (evs ++ [.run ev]) (vis ++ v) := by
  simpa using Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsM_snoc_run1 (pre := []) h
    (fun _ hx => nomatch hx) hrm

private def stepLeakMove : Step → Move
  | .compromiseIK q idx => .compromiseIK q idx
  | .compromiseSPK q idx => .compromiseSPK q idx
  | .compromisePQSPK q idx => .compromisePQSPK q idx
  | .compromiseOPK q idx => .compromiseOPK q idx
  | .exposeKey me idx kc => .exposeKey me idx kc
  | .exposeSpqr me idx => .exposeSpqr me idx
  | .exposeSkipped skIdx => .exposeSkipped skIdx
  | _ => .reject []

local macro "move_step_next" tr:ident : tactic =>
  `(tactic| (dsimp only [stepLeakMove, Move.next, Move.act, Step.next, Step.toInput]
             erw [stepIn_next]; exact run_bind_pure_snd _ $tr))

local macro "move_step_ok" tr:ident : tactic =>
  `(tactic| (dsimp only [Move.act, Step.ok, Step.toInput]
             erw [stepIn_ok]; exact run_bind_pure_isSome _ $tr))

private theorem stepLeakMove_props {r : ProtocolSetup} {s : Step} {tr : ExecTrace}
    (hlk : s.IsLeak) (hloc : s.LocalOk tr) :
    let m := stepLeakMove s
    Symbolic.Swarm.CREF.LeakKind m ∧
    m.next tr = s.next tr ∧ m.vis tr = stepView s tr false ∧ MoveOK r m tr ∧
    m.party? = none ∧ m.prekeyPath? = none ∧ m.stateLoad? = none ∧
    (∀ pre e interp S g, ¬ MoveReadsCollidingMsg interp r S g pre e m) := by
  cases s <;> try exact False.elim hlk
  all_goals
    refine ⟨trivial, by move_step_next tr, ?_, ⟨rfl, trivial, trivial, ?_, trivial⟩,
      rfl, rfl, rfl, fun _ _ _ _ _ hc => hc⟩
    · simp only [stepLeakMove, Move.vis, stepView, List.nil_append, List.filter_nil, ite_self]
      exact congrArg (exposures tr) (by move_step_next tr)
    · first | exact hloc | trivial

private theorem accInvM_step_leak {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {p : Participant} {k : HwBytes} {s : Step} {v : List VisEntry}
    {ss_acc : List Step} {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hs_pre : s.PreCond (runTrace r ss_acc)) (hs_loc : s.LocalOk (runTrace r ss_acc))
    (hem : EnvMatchesM m interp r S g (runTrace r ss_acc) s (.leak p k) v)
    (h : AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ τ' ms', AccInvM m interp r S who ok g (evs_acc ++ [.env (.leak p k)]) (ss_acc ++ [s])
      (vis_acc ++ v) τ' ms' := by
  have hem0 := hem
  obtain ⟨_, hlk, _, hv_eq, ve, rfl, hbme⟩ := (envMatchesM_leak_iff (m := m)).mp hem
  have htr_m := h.tr_eq
  obtain ⟨hlk_m, hnxt, hvis_eq, hm_ok, hm_party, hm_ppath, hm_sload, hm_nrc⟩ :=
    stepLeakMove_props (r := r) (tr := runTraceMoves r ms) hlk (by rwa [htr_m])
  let mv := stepLeakMove s
  have hreach' : (runTraceMoves r (ms ++ [mv])).Reachable reachability := by
    rw [runTrace_snoc, hnxt, htr_m]
    exact step_reachable (htr_m ▸ h.clean.1.1.2.1.2.2.1.1) hs_pre
  have hrun' := modelRun_snoc h.clean.1.1.2.1 hm_ok hreach' (fun _ _ _ _ _ _ _ _ hml => by
    rw [hm_sload] at hml; cases hml)
  have hve_k : ve.kind = .leak := hbme.1.symm
  have hm_vis : mv.vis (runTraceMoves r ms) = [ve] := by rw [hvis_eq, htr_m, ← hv_eq]
  have hF_blk : List.Forall₂ (EventMatchesEntry interp r S g) [.leak k]
      (runMoves [mv] (runTraceMoves r ms)).2 := by
    simp only [runMoves, List.append_nil, hm_vis]
    exact .cons (eventMatchesEntry_of_bytesMatchEntry (e := .leak k) hbme) .nil
  have hmp' : MatchedPrefix interp r S who g (ms ++ [mv]) (τ ++ [.leak k]) :=
    matchedPrefix_append h.clean.1.1 hrun' (roleFaithful_snoc_none h.clean.1.1.2.2.1 hm_party)
      (pathFaithful_snoc_none (pathFaithful_append_of_prekeyCallsPos h.clean.1.1 h.ppos _) hm_ppath)
      (fun evz hevz hk => by
        simp only [runMoves, List.append_nil, hm_vis, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hevz
        rw [hevz, hve_k] at hk; cases hk) hF_blk
  refine ⟨τ ++ [.leak k], ms ++ [mv], {
    cs := by rw [flatEvents_append]; exact coinSplit_append h.cs (.keep (fun _ => nofun) .nil)
    clean := Symbolic.Swarm.CREF.CliPure.clean_snoc_leakKind h.clean hlk_m hmp'
    nr := noReadColAt_snoc (m := mv) h.clean.1.1 h.nr (fun _ _ _ hc => hm_nrc _ _ _ _ _ hc)
    ppos := prekeyCallsPos_snoc (m := mv) h.ppos (fun hp => by rw [hm_ppath] at hp; cases hp)
    out2 := outcomeFaithfulCli2_snoc h.out2 (by simp [hm_vis, hve_k])
    rng32 := rngLengthsFaithfulCli_snoc h.rng32 (by simp [hm_vis, hve_k])
    tr_eq := by rw [runTrace_snoc, Base.runTrace_append, runSteps, runSteps, hnxt, htr_m]
    keys_eq := by
      rw [honestKeysFrom_append, honestKeysOf_append]
      cases s <;> try exact False.elim hlk
      all_goals simp [mv, stepLeakMove, honestKeysFrom, honestKeysOf, Step.publishedSpqrKey?,
        h.keys_eq]
    vpt := by rw [runVis_snoc, hm_vis]; exact visSendPtEq_append h.vpt (visSendPtEq_refl [ve])
    mev := by
      simpa only [List.append_nil] using matchesEventsM_snoc_env (pre := []) h.mev
        (fun _ hx => nomatch hx) (by simpa [runTrace, runSteps] using hem0)
    sload := stateLoadSub_append_steps (stateLoadSub_snoc_none h.sload hm_sload) [s]
  }⟩

private theorem accInvM_step_env {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    (hbrk : m = .full → BrkMovesExist)
    {evs_acc : List CliEvent} {ev : EnvEvent} {s : Step} {v : List VisEntry}
    {ss_acc : List Step} {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hs_pre : s.PreCond (runTrace r ss_acc)) (hs_loc : s.LocalOk (runTrace r ss_acc))
    (hem : EnvMatchesM m interp r S g (runTrace r ss_acc) s ev v)
    (h : AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ τ' ms', AccInvM m interp r S who ok g (evs_acc ++ [.env ev]) (ss_acc ++ [s]) (vis_acc ++ v)
      τ' ms' := by
  have hvpt_leak : ∀ ve : VisEntry, ve.kind = .leak → VisSendPtEq [] [ve] := fun ve hk =>
    ⟨by simp [hk], by simp [hk]⟩
  cases ev with
  | leak _ _ => exact accInvM_step_leak hs_pre hs_loc hem h
  | breakDH | breakKEM =>
    cases m with
    | classical => exact False.elim hem
    | full =>
      obtain ⟨rfl, rfl⟩ := hem
      first
      | (obtain ⟨mv, hm⟩ := (hbrk rfl).1
         have h1 := accInvM_step_brk (ev := .breakDH) hm (.inl rfl) hs_pre rfl ⟨rfl, rfl⟩ h
         exact ⟨τ, ms ++ [mv], by simpa only [List.append_nil] using h1⟩)
      | (obtain ⟨mv, hm⟩ := (hbrk rfl).2
         have h1 := accInvM_step_brk (ev := .breakKEM) hm (.inr rfl) hs_pre rfl ⟨rfl, rfl⟩ h
         exact ⟨τ, ms ++ [mv], by simpa only [List.append_nil] using h1⟩)
  | invertDH pk sk | invertKEM pk sk =>
    cases m with
    | classical => exact False.elim hem
    | full =>
      have hem0 : EnvMatches interp r S g (runTrace r ss_acc) s _ v :=
        Symbolic.Proofs.Swarm.UA.Core.VariantDefs.envMatchesM_to_full hem
      have ⟨hh, hs_eq, hok, _, _, ve, hv_eq, hbme⟩ := hem0
      subst hs_eq hv_eq
      first
      | (obtain ⟨mv, hm⟩ := accInvM_step_invert (ev := .invertDH pk sk) (.inl ⟨hh, rfl⟩)
          hok hs_pre rfl (hvpt_leak ve hbme.1.symm) hem0 h; exact ⟨τ, ms ++ [mv], hm⟩)
      | (obtain ⟨mv, hm⟩ := accInvM_step_invert (ev := .invertKEM pk sk) (.inr ⟨hh, rfl⟩)
          hok hs_pre rfl (hvpt_leak ve hbme.1.symm) hem0 h; exact ⟨τ, ms ++ [mv], hm⟩)
  | registerCorrupt _ _ => cases m <;> exact False.elim hem

private theorem readColMove_cases {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move} {e : MachineEvent} {m : Move}
    (h : MoveReadsCollidingMsg interp r S g pre e m) :
    (∃ msgIdx b t, m.decryptMsgIdx? = some msgIdx ∧ RecvMsgBody e b ∧
      (runTraceMoves r pre).getMessageSentAt msgIdx = some t ∧
      RecvCollision interp r S g pre t) ∨
    (∃ b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀ sh₀ b p ek ct msg,
      m = .bobStart b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀ sh₀ ∧ e = .recv b ∧ parsePreKeyWire b = some p ∧
      (runTraceMoves r pre).getMessageSentAt mh₀.ek = some ek ∧
      (runTraceMoves r pre).getMessageSentAt mh₀.ct = some ct ∧
      (runTraceMoves r pre).getMessageSentAt mh₀.msg = some msg ∧
      KyberMismatchOn interp r S g p ⟨ek, ct, msg⟩) := by
  cases m <;> simp only [MoveReadsCollidingMsg] at h
  case bobStart =>
    obtain ⟨_, b, p, ek, ct, msg, he, hp, hek, hct, hmsg, hkm⟩ := h
    exact Or.inr ⟨_, _, _, _, _, _, _, _, b, p, ek, ct, msg, rfl, he, hp, hek, hct, hmsg, hkm⟩
  case decrypt | decryptSkipped =>
    obtain ⟨b, t, hb, ht, hc⟩ := h; exact Or.inl ⟨_, b, t, rfl, hb, ht, hc⟩

theorem forall₂_rng_of_bytesMatchEntry {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} :
    ∀ {pieces : List HwBytes} {drs : List VisEntry},
      List.Forall₂ (fun p ve => BytesMatchEntry interp r S g .rng p ve initIds) pieces drs →
      List.Forall₂ (EventMatchesEntry interp r S g) (pieces.map .rng) drs ∧
        (∀ vd ∈ drs, vd.kind = .rng)
  | _, _, .nil => ⟨.nil, fun _ h => nomatch h⟩
  | _, _, .cons hb hrest => by
    obtain ⟨hf, hk⟩ := forall₂_rng_of_bytesMatchEntry hrest
    exact ⟨.cons (eventMatchesEntry_of_bytesMatchEntry (e := .rng _) hb) hf,
      fun vd hvd => (List.mem_cons.mp hvd).elim (fun h1 => h1 ▸ hb.1.symm) (hk vd)⟩

private structure PartyMoveBundle (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (s : Step) (ev : RunEvent)
    (v : List VisEntry) (m : Move) : Prop where
  vis_eq : m.vis tr = v
  next_eq : m.next tr = s.next tr
  mok : MoveOK r m tr
  party_eq : m.party? = some ev.party
  sload_eq : m.stateLoad? = s.stateLoad?
  act_ok : (m.act.run tr).1.isSome = s.ok tr
  hkeys_eq : honestKeysFrom tr [m] = honestKeysOf tr [s]
  out2_ok : (m.vis tr).any (fun ve => ve.kind == .send || ve.kind == .accept) ∨
    (eventIdx isAliceDone tr (m.next tr)).isSome
  rng32_ok : (m.vis tr).any (fun ve => ve.kind == .recv) →
    ∀ (ve : VisEntry) (t : Bytes),
      ve ∈ m.vis tr → ve.kind = .rng → ve.layout = .single → ve.terms = [t] →
      (gamma interp S g t).length = 32
  ppath_ok : ∀ (promote : Bool) (p : PreKeyFields),
    m.prekeyPath? = some promote → parsePreKeyWire ev.input = some p →
    (promote = true ↔ ∃ ek ∈ bobDoneBaseKeys tr,
      ecKey (gamma interp S g ek) = p.baseKey.take 33)
  dec_eq : m.decryptMsgIdx? = s.decryptMsgIdx?
  bobMh_eq : ∀ b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀ sh₀,
    m = .bobStart b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀ sh₀ →
    s = .bobStart b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀
  not_rej : ∀ ds, m ≠ .reject ds

theorem forall₂_append_join {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β},
      List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ → List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hab h₁, h₂ => .cons hab (forall₂_append_join h₁ h₂)

private theorem readOKWith_of_readsFaithfully {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace}
    (htr : runTraceMoves r ms = tr) {e : MachineEvent} {v : VisEntry} {b : HwBytes}
    (heb : eventBytes e = b) (h : ReadsFaithfully interp r S g tr v b) :
    ReadOKWith (recvRepresentations interp r S g ms) (preKeyRepresentations interp r S g ms) e v := by
  subst htr; subst heb; revert h; unfold ReadOKWith ReadsFaithfully
  cases v.layout <;> exact id

private theorem rng32_of_ghostWF_single {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {v : List VisEntry} (hgwf : GhostWF g v)
    (hall32 : ∀ (ve : VisEntry) (t : Bytes),
      ve ∈ v → ve.kind = .rng → ve.layout = .single → ve.terms = [t] → ∃ ts, t = randTerm ts 32) :
    ∀ (ve : VisEntry) (t : Bytes),
      ve ∈ v → ve.kind = .rng → ve.layout = .single → ve.terms = [t] →
      (gamma interp S g t).length = 32 := fun ve t hve hk hl ht => by
  obtain ⟨ts, rfl⟩ := hall32 ve t hve hk hl ht
  rw [gamma_randTerm_eq interp S g ts 32 (by decide)]
  exact hgwf.1 ve hve hk ts 32 (by decide) (by simp [ht])

private theorem encSend_none_eq_encSendEntry (tr tr' : ExecTrace) {stateIdx : Nat}
    (hppk : pendingPreKey tr stateIdx = none) :
    encSend tr tr' none = encSendEntry tr tr' stateIdx false := by
  unfold encSend encSendEntry; rw [hppk]; cases lastSent tr tr' <;> rfl

private theorem decVis_rng_32 {tr tr' : ExecTrace} {stateIdx msgIdx : Nat} {wrap : Bool}
    {ve : VisEntry} {t : Bytes}
    (hnew : ∀ rd ∈ newRandoms tr tr', ∃ ts, rd = (randTerm ts 32, 32))
    (hve : ve ∈ decVis tr tr' stateIdx msgIdx wrap ++ exposures tr tr')
    (hk : ve.kind = .rng) (ht : ve.terms = [t]) :
    ∃ ts, t = randTerm ts 32 := by
  rcases List.mem_append.mp hve with hdv | hexp
  · unfold decVis at hdv
    rcases List.mem_append.mp hdv with h1 | hacc
    · rcases List.mem_append.mp h1 with hrcv | hrng
      · obtain ⟨_, _, rfl⟩ : ∃ a, tr.getMessageSentAt msgIdx = some a ∧ _ = ve := by simpa using hrcv
        cases hk
      · obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hrng
        obtain ⟨ts, hrd_eq⟩ := hnew rd hrd
        rw [hrd_eq] at ht; simp [rngEntry] at ht; exact ⟨ts, ht.symm⟩
    · obtain ⟨_, _, rfl⟩ : ∃ a, receivedPlaintext tr tr' = some a ∧ _ = ve := by simpa using hacc
      cases hk
  · have hk' := exposures_kind hexp; rw [hk] at hk'; cases hk'

private theorem outputsMatch_recv_entry {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ev : RunEvent} {outs : List VisEntry}
    {initIds : Option BundlePreKeyIds} {out : HwBytes} {peer : _root_.CryptoVerification.SignalSession.Address}
    (hc : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (houts : OutputsMatch interp r S g ev outs initIds) :
    ∃ vo, outs = [vo] ∧ vo.kind = .accept := by
  unfold OutputsMatch at houts; simp only [hexit, hc] at houts
  obtain ⟨vo, rfl, hvo⟩ := houts; exact ⟨vo, rfl, hvo.1.symm⟩

private theorem mkDecryptBundle {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {s : Step} {ev : RunEvent} {v : List VisEntry} {m : Move} {stateIdx msgIdx : Nat}
    (hgwf_v : GhostWF g v)
    (hs_party : m.party? = some ev.party)
    (hs_fits : s.FitsCmd ev.cmd)
    (hcmd_recv : s.FitsCmd ev.cmd → ∃ peer, ev.cmd = .recv peer)
    (hrm : RunMatches interp r S g tr s ev v initIds)
    (hnxt : m.next tr = s.next tr) (hact_ok : (m.act.run tr).1.isSome = s.ok tr)
    (hm_vis : m.vis tr = decVis tr (m.next tr) stateIdx msgIdx (runWrapped ev) ++
      exposures tr (m.next tr))
    (hs_view : s.ok tr = true → stepView s tr (runWrapped ev) =
      decVis tr (s.next tr) stateIdx msgIdx (runWrapped ev) ++ exposures tr (s.next tr))
    (hpath_dec : ∀ p, parsePreKeyWire ev.input = some p →
      ∃ ek ∈ bobDoneBaseKeys tr, ecKey (gamma interp S g ek) = p.baseKey.take 33)
    (hmok : MoveOK r m tr) (hsload : m.stateLoad? = s.stateLoad?)
    (hkeys : honestKeysFrom tr [m] = honestKeysOf tr [s])
    (hnew32 : ∀ rd ∈ newRandoms tr (s.next tr), ∃ ts, rd = (randTerm ts 32, 32))
    (hppath : m.prekeyPath? = if runWrapped ev then some true else none)
    (hdec : m.decryptMsgIdx? = s.decryptMsgIdx?)
    (hnbob : ∀ b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀ sh₀, m ≠ .bobStart b₀ a₀ kh₀ reg₀ mh₀ pq₀ sp₀ sh₀)
    (hnrej : ∀ ds, m ≠ .reject ds) :
    PartyMoveBundle interp r S g tr s ev v m := by
  obtain ⟨_, _, _, _, hs_ok, ⟨out, hexit⟩, hv_eq, inp, drs, outs, hv_split,
    _, _, houts_om, _, _⟩ := hrm
  have hvis_eq : m.vis tr = v := by
    rw [hv_eq, hs_view hs_ok, hm_vis, hnxt]
  obtain ⟨_, hc⟩ := hcmd_recv hs_fits
  obtain ⟨vo, rfl, hvo_k⟩ := outputsMatch_recv_entry hc hexit houts_om
  have hvo_mem : vo ∈ m.vis tr := by rw [hvis_eq, hv_split]; simp
  refine {
    vis_eq := hvis_eq, next_eq := hnxt, mok := hmok, party_eq := hs_party, sload_eq := hsload
    act_ok := hact_ok, hkeys_eq := hkeys
    out2_ok := Or.inl (List.any_eq_true.mpr ⟨vo, hvo_mem, by simp [hvo_k]⟩)
    rng32_ok := fun _ => by
      rw [hvis_eq]
      refine rng32_of_ghostWF_single hgwf_v fun ve t hve hk _ ht => ?_
      rw [hv_eq, hs_view hs_ok] at hve
      exact decVis_rng_32 hnew32 hve hk ht
    ppath_ok := fun promote p hp hpw => by
      rw [hppath] at hp
      cases hw : runWrapped ev <;> simp [hw] at hp
      subst hp; exact ⟨fun _ => hpath_dec p hpw, fun _ => rfl⟩
    dec_eq := hdec
    bobMh_eq := fun _ _ _ _ _ _ _ _ h => (hnbob _ _ _ _ _ _ _ _ h).elim
    not_rej := hnrej
  }

private theorem exists_partyMoveBundle {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {s : Step} {ev : RunEvent} {v : List VisEntry}
    (hreach : tr.Reachable reachability) (hgwf_v : GhostWF g v)
    (hs_loc : s.LocalOk tr) (hrm : RunMatches interp r S g tr s ev v initIds) :
    ∃ m, PartyMoveBundle interp r S g tr s ev v m := by
  have hrm0 := hrm
  obtain ⟨hs_cls, hs_party, hs_fits, hs_peer, hs_ok, ⟨out, hexit⟩, hv_eq,
    inp, drs, outs, hv_split, _, _, houts_om, _, hpath_at⟩ := hrm
  cases s <;> try cases hs_cls
  case messageEncryptAbort me stateIdx =>
    have ⟨_, hc⟩ : ∃ peer, ev.cmd = .send peer := by
      cases hc : ev.cmd <;> simp [Step.FitsCmd, hc] at hs_fits; exact ⟨_, rfl⟩
    unfold OutputsMatch at houts_om; simp only [hexit, hc] at houts_om
    obtain ⟨vo, rfl, hvo_bme⟩ := houts_om
    have hvo_mem : vo ∈ stepView (.messageEncryptAbort me stateIdx) tr (runWrapped ev) := by
      rw [← hv_eq, hv_split]; simp
    simp only [stepView, hs_ok, ↓reduceIte, List.mem_append] at hvo_mem
    rcases hvo_mem with hd | he
    · rcases encDraws_kind hd with hk | hk <;> (rw [← hvo_bme.1] at hk; cases hk)
    · have hk := exposures_kind he; rw [← hvo_bme.1] at hk; cases hk
  case aliceStart a b idStateIdx regIdxB bh =>
    let m : Move := .aliceStart a b idStateIdx regIdxB bh 35
    obtain ⟨o, hnext_o⟩ := aliceStart_ok_trOfOut hs_ok
    have hnxt : m.next tr = (Step.aliceStart a b idStateIdx regIdxB bh).next tr := by
      dsimp only [m]; move_step_next tr
    have hact_ok : (m.act.run tr).1.isSome =
        (Step.aliceStart a b idStateIdx regIdxB bh).ok tr := by
      dsimp only [m]; move_step_ok tr
    have hvis_o := Symbolic.Swarm.CREF.vis_aliceStart_35 hnext_o
    have hvis_eq : m.vis tr = v := by
      rw [hv_eq]; dsimp only [m, Move.vis, stepView]; simp only [hs_ok, ↓reduceIte]
      rw [← hnxt, hnext_o, Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut,
        List.append_nil, List.append_nil]
      unfold aliceVis
      rw [Symbolic.Swarm.CREF.newRandoms_aliceStartTrOfOut,
        Symbolic.Swarm.CREF.eventIdx_isAliceDone_aliceStartTrOfOut]
      dsimp only [List.map, aliceDraws]
      exact List.take_of_length_le (by simp [kyberCoinEntries])
    have hdone : eventIdx isAliceDone tr (m.next tr) = some (tr.length + 5) := by
      rw [hnext_o]; exact Symbolic.Swarm.CREF.eventIdx_isAliceDone_aliceStartTrOfOut tr a b o
    have hanc : m.LogsSessionCompletion tr := ⟨by decide, fun idx hidx => by
      rw [hdone, Option.some.injEq] at hidx; subst hidx
      exact ⟨{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) },
        by rw [hvis_o]; simp, rfl⟩⟩
    exact ⟨m, {
      vis_eq := hvis_eq, next_eq := hnxt, mok := ⟨rfl, hanc, hs_peer, trivial, trivial⟩
      party_eq := hs_party, sload_eq := rfl, act_ok := hact_ok, hkeys_eq := rfl
      out2_ok := Or.inr (by rw [hdone]; rfl)
      rng32_ok := fun _ => by
        rw [hvis_eq]
        refine rng32_of_ghostWF_single hgwf_v fun ve t hve hk hl ht => ?_
        rw [← hvis_eq, hvis_o] at hve
        rcases List.mem_cons.mp hve with rfl | hve; · cases hk
        rcases List.mem_cons.mp hve with rfl | hve
        · simp [rngEntry] at ht; exact ⟨tr.length, ht.symm⟩
        · rcases List.mem_append.mp hve with hkyb | hdhs
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkyb; cases hl
          · rcases List.mem_singleton.mp hdhs with rfl; simp [rngEntry] at ht; exact ⟨tr.length + 2, ht.symm⟩
      ppath_ok := fun _ _ hp => nomatch hp
      dec_eq := rfl, bobMh_eq := fun _ _ _ _ _ _ _ _ => nofun, not_rej := fun _ => nofun
    }⟩
  case bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
    let s0 := Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx
    let bv := bobVis tr (s0.next tr) mh (bobOpkPk b kh tr)
    let m : Move := .bobStart b a kh regIdxA mh pqIdx spqrMsgIdx bv.length
    have hnxt : m.next tr = s0.next tr := by dsimp only [m, s0]; move_step_next tr
    have hact_ok : (m.act.run tr).1.isSome = s0.ok tr := by dsimp only [m, s0]; move_step_ok tr
    have hvis_eq : m.vis tr = v := by
      rw [hv_eq]
      change (bobVis tr (m.next tr) mh (bobOpkPk b kh tr)).take bv.length ++
          exposures tr (m.next tr) = stepView s0 tr (runWrapped ev)
      rw [hnxt]; dsimp only [s0, stepView]; simp only [hs_ok, ↓reduceIte]
      exact congrArg (· ++ exposures tr (s0.next tr)) (List.take_length (l := bv))
    have hbv_cases : ∀ ve ∈ v, ve.kind = .recv ∨
        (∃ rd ∈ newRandoms tr (s0.next tr), ve = rngEntry rd.1) ∨
        (∃ pt, receivedPlaintext tr (s0.next tr) = some pt ∧
          ve = ⟨.accept, [pt], .single, eventIdx isBobDone tr (s0.next tr)⟩) ∨
        ve.kind = .leak := fun ve hve => by
      dsimp only [s0, stepView] at hv_eq; simp only [hs_ok, ↓reduceIte] at hv_eq
      rw [hv_eq] at hve
      rcases List.mem_append.mp hve with hbv | hexp
      · rcases List.mem_cons.mp hbv with rfl | hbv; · exact Or.inl rfl
        rcases List.mem_append.mp hbv with hrng | hacc
        · obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hrng; exact Or.inr (Or.inl ⟨rd, hrd, rfl⟩)
        · obtain ⟨pt, hpt, rfl⟩ : ∃ pt, receivedPlaintext tr (s0.next tr) = some pt ∧ _ = ve := by
            simpa using hacc
          exact Or.inr (Or.inr (Or.inl ⟨pt, hpt, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (exposures_kind hexp)))
    have ⟨_, hc⟩ : ∃ peer, ev.cmd = .recv peer := by
      cases hc : ev.cmd <;> simp [Step.FitsCmd, hc] at hs_fits; exact ⟨_, rfl⟩
    obtain ⟨vo, rfl, hvo_kind⟩ := outputsMatch_recv_entry hc hexit houts_om
    have hvo_v : vo ∈ v := by rw [hv_split]; simp
    have hvo_mem : vo ∈ m.vis tr := by rwa [hvis_eq]
    have hanc : m.LogsSessionCompletion tr :=
      ⟨by simp [bv, bobVis], fun idx hidx => ⟨vo, hvo_mem, by
        rcases hbv_cases vo hvo_v with hk | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | hk
        · rw [hvo_kind] at hk; cases hk
        · cases hvo_kind
        · rw [hnxt] at hidx; exact hidx
        · rw [hvo_kind] at hk; cases hk⟩⟩
    exact ⟨m, {
      vis_eq := hvis_eq, next_eq := hnxt, mok := ⟨rfl, hanc, hs_peer, trivial, trivial⟩
      party_eq := hs_party, sload_eq := rfl, act_ok := hact_ok, hkeys_eq := rfl
      out2_ok := Or.inl (List.any_eq_true.mpr ⟨vo, hvo_mem, by simp [hvo_kind]⟩)
      rng32_ok := fun _ => by
        rw [hvis_eq]
        refine rng32_of_ghostWF_single hgwf_v fun ve t hve hk _ ht => ?_
        rcases hbv_cases ve hve with hk' | ⟨rd, hrd, rfl⟩ | ⟨_, _, rfl⟩ | hk'
        · rw [hk] at hk'; cases hk'
        · obtain ⟨ts, hrd_eq⟩ := bobStart_newRandoms_32 b a kh regIdxA mh pqIdx spqrMsgIdx tr rd hrd
          rw [hrd_eq] at ht; simp [rngEntry] at ht; exact ⟨ts, ht.symm⟩
        · cases hk
        · rw [hk] at hk'; cases hk'
      ppath_ok := fun promote p hp hpw => by
        simp only [m, Move.prekeyPath?, Option.some.injEq] at hp; subst hp
        exact ⟨fun h => Bool.noConfusion h, fun hk => False.elim (hpath_at p hpw hk)⟩
      dec_eq := rfl
      bobMh_eq := fun _ _ _ _ _ _ _ _ h => by injection h; subst_vars; rfl
      not_rej := fun _ => nofun
    }⟩
  case messageEncrypt me stateIdx coinsLen pqIdx =>
    let s0 := Step.messageEncrypt me stateIdx coinsLen pqIdx
    have hpq : pqIdx = tr.length + 2 := hs_loc.2.resolve_right fun h3 => by
      rw [show encryptAbortAfterSpqrIdx tr = tr.length + 3 from rfl] at h3; subst h3
      have hf := messageEncrypt_fail_not_ok me stateIdx coinsLen tr; rw [hs_ok] at hf; cases hf
    have ⟨_, hc⟩ : ∃ peer, ev.cmd = .send peer := by
      cases hc : ev.cmd <;> simp [Step.FitsCmd, hc] at hs_fits; exact ⟨_, rfl⟩
    unfold OutputsMatch at houts_om; simp only [hexit, hc] at houts_om
    obtain ⟨vo, rfl, hvo_bme⟩ := houts_om
    have hvo_kind : vo.kind = .send := hvo_bme.1.symm
    have hwrap_ex : ∃ wrap : Option (Nat × Nat),
        encSend tr (s0.next tr) wrap = encSendEntry tr (s0.next tr) stateIdx (runWrapped ev) := by
      have hvo_sv : vo ∈ stepView s0 tr (runWrapped ev) := by rw [← hv_eq, hv_split]; simp
      dsimp only [s0, stepView] at hvo_sv; simp only [hs_ok, ↓reduceIte] at hvo_sv
      have hvo_ese : vo ∈ encSendEntry tr (s0.next tr) stateIdx (runWrapped ev) := by
        rcases List.mem_append.mp hvo_sv with h1 | hexp
        · rcases List.mem_append.mp h1 with hdr | hese
          · rcases encDraws_kind hdr with hk | hk <;> (rw [hvo_kind] at hk; cases hk)
          · exact hese
        · have hk := exposures_kind hexp; rw [hvo_kind] at hk; cases hk
      cases hw : runWrapped ev with
      | false =>
        rw [hw] at hvo_ese
        rcases hppk : pendingPreKey tr stateIdx with _ | _
        · exact ⟨none, encSend_none_eq_encSendEntry tr (s0.next tr) hppk⟩
        · unfold encSendEntry at hvo_ese; rw [hppk] at hvo_ese; split at hvo_ese <;> cases hvo_ese
      | true =>
        rw [hw] at hvo_ese
        rcases hppk : pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩
        · unfold encSendEntry at hvo_ese; rw [hppk] at hvo_ese; split at hvo_ese <;> cases hvo_ese
        · obtain ⟨ekIdx, ctIdx, hek, hct⟩ := pendingPreKey_handles_of_reachable hreach hppk
          exact ⟨some (ekIdx, ctIdx), encSend_some_eq_encSendEntry tr (s0.next tr) hppk hek hct⟩
    obtain ⟨wrap, hwrap⟩ := hwrap_ex
    let m : Move := .encrypt me stateIdx coinsLen pqIdx wrap
    have hnxt : m.next tr = s0.next tr := by dsimp only [m, s0]; move_step_next tr
    have hact_ok : (m.act.run tr).1.isSome = s0.ok tr := by dsimp only [m, s0]; move_step_ok tr
    have hvis_eq : m.vis tr = v := by
      rw [hv_eq]
      change encDraws (newRandoms tr (m.next tr)) ++ encSend tr (m.next tr) wrap ++
          exposures tr (m.next tr) = stepView s0 tr (runWrapped ev)
      rw [hnxt, hwrap]; dsimp only [s0, stepView]; simp only [hs_ok, ↓reduceIte]
    have hvo_mem : vo ∈ m.vis tr := by rw [hvis_eq, hv_split]; simp
    exact ⟨m, {
      vis_eq := hvis_eq, next_eq := hnxt, mok := ⟨rfl, trivial, trivial, trivial, hpq⟩
      party_eq := hs_party, sload_eq := rfl, act_ok := hact_ok
      hkeys_eq := by
        have hne3 : pqIdx ≠ tr.length + 3 := by omega
        simp [m, s0, honestKeysFrom, honestKeysOf, Step.publishedSpqrKey?,
          DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx,
          DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx, hne3, hnxt]
      out2_ok := Or.inl (List.any_eq_true.mpr ⟨vo, hvo_mem, by simp [hvo_kind]⟩)
      rng32_ok := fun hany => by
        obtain ⟨vr, hvr, hvr_k⟩ := List.any_eq_true.mp hany
        simp only [beq_iff_eq] at hvr_k; dsimp only [m, Move.vis, encVis] at hvr
        rcases List.mem_append.mp hvr with h1 | hexp
        · rcases List.mem_append.mp h1 with hdr | hes
          · rcases encDraws_kind hdr with hk | hk <;> (rw [hvr_k] at hk; cases hk)
          · have hk := encSend_kind hes; rw [hvr_k] at hk; cases hk
        · have hk := exposures_kind hexp; rw [hvr_k] at hk; cases hk
      ppath_ok := fun _ _ hp => nomatch hp
      dec_eq := rfl, bobMh_eq := fun _ _ _ _ _ _ _ _ => nofun, not_rej := fun _ => nofun
    }⟩
  case messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx |
       messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    first
    | refine ⟨.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx (runWrapped ev), ?_⟩
    | refine ⟨.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx (runWrapped ev), ?_⟩
    all_goals
      exact mkDecryptBundle hgwf_v hs_party hs_fits
        (fun hf => by cases hc : ev.cmd <;> simp [Step.FitsCmd, hc] at hf; exact ⟨_, rfl⟩)
        hrm0 (by move_step_next tr) (by move_step_ok tr) rfl
        (fun h => by dsimp only [stepView]; simp [h]) hpath_at
        ⟨rfl, trivial, trivial, trivial, trivial⟩ rfl rfl
        (by first | exact messageDecryptSkipped_newRandoms_32 me stateIdx msgIdx skIdx pqIdx spqrMsgIdx tr
                  | exact messageDecrypt_newRandoms_32 me stateIdx msgIdx pqIdx spqrMsgIdx tr)
        rfl rfl (fun _ _ _ _ _ _ _ _ => nofun) (fun _ => nofun)

private theorem accInvM_step_run1 {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc evs_rem : List CliEvent} {ev : RunEvent} {s : Step} {v : List VisEntry}
    {ss_acc : List Step} {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hsched : SchedFits (callsOf (evs_acc ++ .run ev :: evs_rem)) who ok)
    (hgwf_v : GhostWF g v)
    (hs_pre : s.PreCond (runTrace r ss_acc)) (hs_loc : s.LocalOk (runTrace r ss_acc))
    (hrm : RunMatches interp r S g (runTrace r ss_acc) s ev v (activeBundleIds evs_acc))
    (hsf_step : ∀ (i : Nat) (si : Step) (p : Participant) (k : Nat) (b : Bool),
      ss_acc[i]? = some si → si.stateLoad? = some (p, k, true) →
      si.ok (runTrace r (ss_acc.take i)) = true → s.stateLoad? = some (p, k, b) → False)
    (hnrc_step : (∃ peer, ev.cmd = .recv peer) →
      ¬ StepReadsCollisionOn interp r S g (runTrace r ss_acc) vis_acc (honestSaltsOf r ss_acc)
        ev.input s)
    (h : AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ τ' ms', AccInvM m interp r S who ok g (evs_acc ++ [.run ev]) (ss_acc ++ [s]) (vis_acc ++ v)
      τ' ms' := by
  have htr_m := h.tr_eq
  have hreach_tr : (runTrace r ss_acc).Reachable reachability := htr_m ▸ h.clean.1.1.2.1.2.2.1.1
  obtain ⟨mv, hb⟩ := exists_partyMoveBundle hreach_tr hgwf_v hs_loc hrm
  have hrm0 := hrm
  obtain ⟨_, _, hs_fits, _, _, ⟨out, hexit⟩, _, inp, drs, outs, hv_split,
    hinp_bme, ⟨pieces, hpieces_ne, hpieces_pref, hdrs_f2⟩, houts_om, hread_inp, _⟩ := hrm
  have hrok : runOk ev = true := by simp [runOk, hexit]
  have hfs : failedSend ev = false := by unfold failedSend; cases ev.cmd <;> simp [hrok]
  let e_in : MachineEvent := match ev.cmd with | .send _ => .pt ev.input | _ => .recv ev.input
  let blk : List MachineEvent := e_in :: (pieces.map .rng ++ flatExit ev)
  have he_in_nrng : ∀ c, e_in ≠ .rng c := by dsimp only [e_in]; cases ev.cmd <;> intro _ hc <;> cases hc
  have he_in_bytes : eventBytes e_in = ev.input := by dsimp only [e_in]; cases ev.cmd <;> rfl
  have he_in_kind : eventKind e_in = inputKind ev := by dsimp only [e_in, inputKind]; cases ev.cmd <;> rfl
  have he_in_eme := eventMatchesEntry_of_bytesMatchEntry (e := e_in) (by rwa [he_in_kind, he_in_bytes])
  have hinp_kind : inp.kind = inputKind ev := hinp_bme.1.symm
  obtain ⟨hdrs_eme, hdrs_kind⟩ := forall₂_rng_of_bytesMatchEntry hdrs_f2
  have ⟨hcs_exit, houts_eme, hcs_exit_nil, houts_nrecv⟩ :
      CoinSplit (flatExit ev) (flatExit ev) ∧
      List.Forall₂ (EventMatchesEntry interp r S g) (flatExit ev) outs ∧
      callStarts (flatExit ev) = [] ∧ (∀ vo ∈ outs, vo.kind ≠ .recv) := by
    unfold OutputsMatch at houts_om; unfold flatExit
    cases hc : ev.cmd with
    | init _ _ | keygen _ _ =>
      simp only [hexit, hc] at houts_om ⊢; subst houts_om
      exact ⟨.nil, .nil, rfl, fun _ hvo => nomatch hvo⟩
    | send _ | recv _ =>
      simp only [hexit, hc] at houts_om ⊢; obtain ⟨vo, rfl, hvo_bme⟩ := houts_om
      exact ⟨.keep (fun _ h => by cases h) .nil,
        .cons (by first | exact eventMatchesEntry_of_bytesMatchEntry (e := .send out) hvo_bme
                        | exact eventMatchesEntry_of_bytesMatchEntry (e := .accept out) hvo_bme) .nil,
        rfl, fun vo' hvo' => by rcases List.mem_singleton.mp hvo' with rfl; rw [← hvo_bme.1]; decide⟩
  have hfe : flatEvents [.run ev] = e_in :: .rng ev.coins :: flatExit ev := by
    simp only [flatEvents, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      flatEvent, hfs, Bool.false_eq_true, ↓reduceIte, flatEntry, e_in]
    cases ev.cmd <;> rfl
  have hcs_blk : CoinSplit (flatEvents [.run ev]) blk := by
    rw [hfe]; exact .keep he_in_nrng (.split hpieces_ne hpieces_pref hcs_exit)
  have hm_vis_m : mv.vis (runTraceMoves r ms) = v := by rw [htr_m, hb.vis_eq]
  have hF_blk : List.Forall₂ (EventMatchesEntry interp r S g) blk
      (runMoves [mv] (runTraceMoves r ms)).2 := by
    simp only [runMoves, List.append_nil, hm_vis_m, hv_split, blk]
    exact .cons he_in_eme (forall₂_append_join hdrs_eme houts_eme)
  have hcalls_at : (callsOf (evs_acc ++ .run ev :: evs_rem))[(callsOf evs_acc).length]? =
      some (ev.party, true) := by rw [callsOf_append]; simp [callsOf, hfs, hrok]
  have hcc_eq : callCount (runVis r ms) = (callsOf evs_acc).length := by
    rw [matchedPrefix_callCount_eq h.clean.1.1, callStarts_eq_of_coinSplit h.cs,
      callStarts_flatEvents_length]
  have hwho_k : who[callCount (runVis r ms)]? = some ev.party := by
    rw [hcc_eq]; obtain ⟨w_rest, hw_eq⟩ := hsched.1
    have hmap_at : ((callsOf (evs_acc ++ .run ev :: evs_rem)).map Prod.fst)[(callsOf evs_acc).length]? =
        some ev.party := by simp [hcalls_at]
    rw [← hw_eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hmap_at).1]
    exact hmap_at
  have hok_k : ok (callCount (runVis r ms)) = true := by rw [hcc_eq]; exact hsched.2 _ _ _ hcalls_at
  have hreach' : (runTraceMoves r (ms ++ [mv])).Reachable reachability := by
    rw [runTrace_snoc, htr_m, hb.next_eq]; exact step_reachable hreach_tr hs_pre
  have hrun' : ModelRun r (ms ++ [mv]) :=
    modelRun_snoc h.clean.1.1.2.1 (by rw [htr_m]; exact hb.mok) hreach'
      (fun j mj p k b hmj hld hact hml => by
        obtain ⟨i, si, hsi, hsil, hok_eq⟩ := h.sload j mj p k true hmj hld
        exact hsf_step i si p k b hsi hsil (hok_eq ▸ hact) (hb.sload_eq ▸ hml))
  have hcs_blk_starts : callStarts blk = [e_in] := by
    change callStarts ([e_in] ++ (pieces.map .rng ++ flatExit ev)) = [e_in]
    rw [callStarts_append]
    have h2 : callStarts [e_in] = [e_in] := by dsimp only [e_in]; cases ev.cmd <;> rfl
    have h3 : callStarts (pieces.map .rng ++ flatExit ev) = callStarts (flatExit ev) := by
      rw [callStarts_eq_of_coinSplit (.split hpieces_ne hpieces_pref hcs_exit)]; rfl
    rw [h2, h3, hcs_exit_nil, List.append_nil]
  have hpath_old := pathFaithful_append_of_prekeyCallsPos h.clean.1.1 h.ppos blk
  have hpath' : PathFaithful interp r S g (ms ++ [mv]) (τ ++ blk) := by
    intro i mi promote b p hmi hp hcs_i hpw
    rcases snoc_getElem?_cases hmi with ⟨_, hmi', htk⟩ | ⟨rfl, rfl, htk⟩
    · rw [htk] at hcs_i ⊢; exact hpath_old i mi promote b p hmi' hp hcs_i hpw
    · rw [htk] at hcs_i ⊢
      rw [matchedPrefix_callCount_eq h.clean.1.1, callStarts_append, hcs_blk_starts,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hcs_i
      have hb_eq : b = ev.input := (he_in_bytes ▸ congrArg eventBytes hcs_i).symm
      subst hb_eq; rw [htr_m]; exact hb.ppath_ok promote p hp hpw
  have hread_blk : ∀ evz ∈ blk.zip (runMoves [mv] (runTraceMoves r ms)).2, evz.2.kind = .recv →
      ReadOKWith (recvRepresentations interp r S g (ms ++ [mv]))
        (preKeyRepresentations interp r S g (ms ++ [mv])) evz.1 evz.2 := by
    simp only [runMoves, List.append_nil, hm_vis_m, hv_split, blk, List.zip_cons_cons]
    intro evz hevz hk
    rcases List.mem_cons.mp hevz with rfl | htail
    · exact ReadOKWith.mono (recvRepresentations_append_subset interp r S g ms [mv])
        (preKeyRepresentations_append_subset interp r S g ms [mv])
        (readOKWith_of_readsFaithfully htr_m he_in_bytes hread_inp)
    · rcases List.mem_append.mp (List.of_mem_zip htail).2 with hd | ho
      · rw [hdrs_kind _ hd] at hk; cases hk
      · exact False.elim (houts_nrecv _ ho hk)
  have hmp' := matchedPrefix_append h.clean.1.1 hrun'
    (roleFaithful_snoc_party h.clean.1.1.2.2.1 hb.party_eq hwho_k) hpath' hread_blk hF_blk
  have hout' : OutcomeFaithful r ok (ms ++ [mv]) :=
    outcomeFaithful_append h.clean.1.2 fun j mj hj => by
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.take_zero, List.append_nil]
        exact ⟨fun ds hr => absurd hr (hb.not_rej ds), fun _ => hok_k⟩
      · simp at hj
  have hnr' : NoReadColAt interp r S g (ms ++ [mv]) (τ ++ blk) := by
    refine noReadColAt_snoc (m := mv) h.clean.1.1 h.nr fun e τ₂ hblk_eq hcol => ?_
    have he_eq : e = e_in := (List.cons.inj hblk_eq).1.symm; subst he_eq
    rcases readColMove_cases hcol with
        ⟨msgIdx, b_col, t_col, hm_dec, hrmb, hmsg, hrcol⟩ |
        ⟨_, _, _, _, _, _, _, _, b_col, p, ek, ct, msg, hm_eq, he_in_eq, hp, hek, hct, hmsg, hkm⟩
    · have hs_dec : s.decryptMsgIdx? = some msgIdx := hb.dec_eq ▸ hm_dec
      have ⟨peer, hc_recv⟩ : ∃ peer, ev.cmd = .recv peer := by
        cases s <;> simp [Step.decryptMsgIdx?] at hs_dec <;>
          (cases hc : ev.cmd <;> simp [Step.FitsCmd, hc] at hs_fits; exact ⟨_, rfl⟩)
      have he_in_r : e_in = .recv ev.input := by dsimp only [e_in]; rw [hc_recv]
      rw [he_in_r] at hrmb; rw [htr_m] at hmsg
      have hrcol_on := (recvCollision_iff htr_m (congrArg (_root_.DY.Spqr.zeroKey :: ·) h.keys_eq)
        (prefixTerms_eq_of_visSendPtEq r _ h.vpt) (ptAtoms_eq_of_visSendPtEq h.vpt)).mp hrcol
      refine hnrc_step ⟨peer, hc_recv⟩ ?_
      cases s <;> simp [Step.decryptMsgIdx?] at hs_dec
      all_goals subst hs_dec; exact ⟨b_col, t_col, (recvBody_iff _ _).mpr hrmb, hmsg, hrcol_on⟩
    · have hs_eq := hb.bobMh_eq _ _ _ _ _ _ _ _ hm_eq; subst hs_eq
      have ⟨peer, hc_recv⟩ : ∃ peer, ev.cmd = .recv peer := by
        cases hc : ev.cmd <;> simp [Step.FitsCmd, hc] at hs_fits; exact ⟨_, rfl⟩
      have he_in_r : e_in = .recv ev.input := by dsimp only [e_in]; rw [hc_recv]
      rw [he_in_r] at he_in_eq; injection he_in_eq with hinput_eq; subst hinput_eq
      rw [htr_m] at hek hct hmsg
      exact hnrc_step ⟨peer, hc_recv⟩ ⟨p, ek, ct, msg, hp, hek, hct, hmsg, hkm⟩
  refine ⟨τ ++ blk, ms ++ [mv], {
    cs := by rw [flatEvents_append]; exact coinSplit_append h.cs hcs_blk
    clean := ⟨⟨hmp', hout'⟩, not_readCollision_of_noReadColAt hnr'⟩
    nr := hnr'
    ppos := prekeyCallsPos_snoc h.ppos fun _ => by
      rw [hm_vis_m, hv_split]; unfold callCount; cases hc : ev.cmd <;> simp [hinp_kind, inputKind, hc]
    out2 := outcomeFaithfulCli2_snoc h.out2 fun _ _ => by simpa [htr_m] using hb.out2_ok
    rng32 := rngLengthsFaithfulCli_snoc h.rng32 (by simpa [htr_m] using hb.rng32_ok)
    tr_eq := by rw [runTrace_snoc, Base.runTrace_append r ss_acc [s], htr_m, hb.next_eq]; rfl
    keys_eq := by
      rw [honestKeysFrom_append, honestKeysOf_append]
      change honestKeysFrom (setupTrace r) ms ++ honestKeysFrom (runTraceMoves r ms) [mv] =
        honestKeysOf (setupTrace r) ss_acc ++ honestKeysOf (runTrace r ss_acc) [s]
      rw [h.keys_eq, htr_m, hb.hkeys_eq]
    vpt := by rw [runVis_snoc, hm_vis_m]; exact visSendPtEq_append h.vpt (visSendPtEq_refl v)
    mev := matchesEventsM_snoc_run1 h.mev (by simpa [runTrace] using hrm0)
    sload := stateLoadSub_snoc_step h.sload hb.sload_eq (by rw [htr_m, hb.act_ok])
  }⟩

theorem schedFits_prefix {c₁ c₂ : List (Participant × Bool)}
    {who : List Participant} {ok : Nat → Bool}
    (h : SchedFits (c₁ ++ c₂) who ok) : SchedFits c₁ who ok :=
  Symbolic.Proofs.Swarm.UA.Base.schedFits_of_append h

private theorem accInvM_walk {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    (hbrk : m = .full → BrkMovesExist)
    {initIds₀ : Option BundlePreKeyIds}
    {tr₀ : ExecTrace} {ss_rem : List Step} {evs_rem : List CliEvent} {vs_rem : List VisEntry}
    (hmev : MatchesEventsAtM m interp r S g initIds₀ tr₀ ss_rem evs_rem vs_rem) :
    ∀ {evs_acc : List CliEvent} {ss_acc : List Step} {vis_acc : List VisEntry}
      {τ : List MachineEvent} {ms : List Move},
      initIds₀ = activeBundleIds evs_acc → tr₀ = runTrace r ss_acc →
      SchedFits (callsOf (evs_acc ++ evs_rem)) who ok → GhostWF g (vis_acc ++ vs_rem) →
      StepsWF ss_rem (runTrace r ss_acc) → StepsStateFaithful r (ss_acc ++ ss_rem) →
      ¬ ReadCollisionCliM m interp r S g (ss_acc ++ ss_rem) (evs_acc ++ evs_rem) →
      AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms →
      ∃ τ' ms', AccInvM m interp r S who ok g (evs_acc ++ evs_rem) (ss_acc ++ ss_rem)
        (vis_acc ++ vs_rem) τ' ms' := by
  refine matchesEventsAtM_rec
    (P := fun initIds₀ tr₀ ss_rem evs_rem vs_rem =>
      ∀ {evs_acc : List CliEvent} {ss_acc : List Step} {vis_acc : List VisEntry}
        {τ : List MachineEvent} {ms : List Move},
        initIds₀ = activeBundleIds evs_acc → tr₀ = runTrace r ss_acc →
        SchedFits (callsOf (evs_acc ++ evs_rem)) who ok → GhostWF g (vis_acc ++ vs_rem) →
        StepsWF ss_rem (runTrace r ss_acc) → StepsStateFaithful r (ss_acc ++ ss_rem) →
        ¬ ReadCollisionCliM m interp r S g (ss_acc ++ ss_rem) (evs_acc ++ evs_rem) →
        AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms →
        ∃ τ' ms', AccInvM m interp r S who ok g (evs_acc ++ evs_rem) (ss_acc ++ ss_rem)
          (vis_acc ++ vs_rem) τ' ms')
    ?_ ?_ ?_ ?_ hmev
  · intro _ _ _ hinv _ _ _ τ _ _ _ _ _ hwf_rem _ _ hacc
    obtain ⟨ms', h1⟩ := accInvM_step_invisible_list (rest := []) hinv (by simpa using hwf_rem) hacc
    exact ⟨τ, ms', by simpa using h1⟩
  · intro initIds tr_cur pre s ss ev evs v vs hinv hrm _ ih
      evs_acc ss_acc vis_acc τ ms hids₀ htr₀ hsched hgwf hwf_rem hsf_all hnrc_all hacc
    obtain ⟨ms₁, h1⟩ := accInvM_step_invisible_list (rest := s :: ss) hinv hwf_rem hacc
    have hwf_s : StepsWF (s :: ss) (runTrace r (ss_acc ++ pre)) := by
      rw [Base.runTrace_append]
      exact ((SlotInitTransfer.stepsWF_append_iff pre (s :: ss) (runTrace r ss_acc)).mp hwf_rem).2
    have hrm' : RunMatches interp r S g (runTrace r (ss_acc ++ pre)) s ev v (activeBundleIds evs_acc) := by
      rwa [Base.runTrace_append, ← htr₀, ← hids₀]
    have hgwf_v : GhostWF g v :=
      ⟨fun ve hve => hgwf.1 ve (List.mem_append_right _ (List.mem_append_left _ hve)),
       hgwf.2.1, fun ve hve => hgwf.2.2 ve (List.mem_append_right _ (List.mem_append_left _ hve))⟩
    have hsf_step : ∀ (i : Nat) (si : Step) (p : Participant) (k : Nat) (b : Bool),
        (ss_acc ++ pre)[i]? = some si → si.stateLoad? = some (p, k, true) →
        si.ok (runTrace r ((ss_acc ++ pre).take i)) = true → s.stateLoad? = some (p, k, b) → False := by
      intro i si p k b hsi hsil hok hsl
      have hlt : i < (ss_acc ++ pre).length := (List.getElem?_eq_some_iff.mp hsi).1
      have htot : ss_acc ++ (pre ++ s :: ss) = (ss_acc ++ pre) ++ s :: ss := by simp [List.append_assoc]
      exact hsf_all i (ss_acc ++ pre).length si s p k b hlt
        (by rw [htot, List.getElem?_append_left hlt]; exact hsi) (by rw [htot]; simp) hsil
        (by rw [htot, List.take_append_of_le_length hlt.le]; exact hok) hsl
    have hnrc_step : (∃ peer, ev.cmd = .recv peer) →
        ¬ StepReadsCollisionOn interp r S g (runTrace r (ss_acc ++ pre)) vis_acc
          (honestSaltsOf r (ss_acc ++ pre)) ev.input s := fun hcmd hrcol =>
      let ⟨out, hexit⟩ := hrm.2.2.2.2.2.1
      hnrc_all ((readCollisionCliM_iff (m := m)).mpr ⟨evs_acc, ev, evs, ss_acc ++ pre, ss, s,
        vis_acc, out, rfl, by simp [List.append_assoc], hcmd, hexit, h1.mev, hrcol⟩)
    obtain ⟨τ₂, ms₂, h2⟩ := accInvM_step_run1 hsched hgwf_v hwf_s.1 hwf_s.2.1 hrm' hsf_step hnrc_step h1
    obtain ⟨τ', ms', h3⟩ := ih
      (by dsimp only [activeBundleIds] at hids₀ ⊢
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hids₀,
            stepBundleIds_run_of_runMatches hrm])
      (by rw [htr₀, ← Base.runTrace_append, Base.runTrace_append r (ss_acc ++ pre) [s]]; rfl)
      (by simpa [List.append_assoc] using hsched) (by simpa [List.append_assoc] using hgwf)
      (by rw [Base.runTrace_append r (ss_acc ++ pre) [s]]; exact hwf_s.2.2)
      (by simpa [List.append_assoc] using hsf_all) (by simpa [List.append_assoc] using hnrc_all) h2
    exact ⟨τ', ms', by simpa [List.append_assoc] using h3⟩
  · intro initIds tr_cur pre ss ev evs vs hinv hrej _ ih
      evs_acc ss_acc vis_acc τ ms hids₀ htr₀ hsched hgwf hwf_rem hsf_all hnrc_all hacc
    obtain ⟨ms₁, h1⟩ := accInvM_step_invisible_list (rest := ss) hinv hwf_rem hacc
    obtain ⟨τ₂, ms₂, h2⟩ := accInvM_step_run0 (evs_rem := evs) hsched hrej h1
    obtain ⟨τ', ms', h3⟩ := ih
      (by simp only [activeBundleIds, List.foldl_append, List.foldl_cons, List.foldl_nil,
            stepBundleIds_run_of_runRejected hrej]; exact hids₀)
      (by rw [htr₀, Base.runTrace_append])
      (by simpa [List.append_assoc] using hsched) hgwf
      (by rw [Base.runTrace_append]
          exact ((SlotInitTransfer.stepsWF_append_iff pre ss (runTrace r ss_acc)).mp hwf_rem).2)
      (by simpa [List.append_assoc] using hsf_all) (by simpa [List.append_assoc] using hnrc_all) h2
    exact ⟨τ', ms', by simpa [List.append_assoc] using h3⟩
  · intro initIds tr_cur pre s ss ev evs v vs hinv hem _ ih
      evs_acc ss_acc vis_acc τ ms hids₀ htr₀ hsched hgwf hwf_rem hsf_all hnrc_all hacc
    obtain ⟨ms₁, h1⟩ := accInvM_step_invisible_list (rest := s :: ss) hinv hwf_rem hacc
    have hwf_s : StepsWF (s :: ss) (runTrace r (ss_acc ++ pre)) := by
      rw [Base.runTrace_append]
      exact ((SlotInitTransfer.stepsWF_append_iff pre (s :: ss) (runTrace r ss_acc)).mp hwf_rem).2
    have hem' : EnvMatchesM m interp r S g (runTrace r (ss_acc ++ pre)) s ev v := by
      rwa [Base.runTrace_append, ← htr₀]
    obtain ⟨τ₂, ms₂, h2⟩ := accInvM_step_env hbrk hwf_s.1 hwf_s.2.1 hem' h1
    obtain ⟨τ', ms', h3⟩ := ih
      (by dsimp only [activeBundleIds] at hids₀ ⊢
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact hids₀)
      (by rw [htr₀, ← Base.runTrace_append, Base.runTrace_append r (ss_acc ++ pre) [s]]; rfl)
      (by simpa [List.append_assoc] using hsched) (by simpa [List.append_assoc] using hgwf)
      (by rw [Base.runTrace_append r (ss_acc ++ pre) [s]]; exact hwf_s.2.2)
      (by simpa [List.append_assoc] using hsf_all) (by simpa [List.append_assoc] using hnrc_all) h2
    exact ⟨τ', ms', by simpa [List.append_assoc] using h3⟩

/-- Parametric prefix-explanation translation for both classical and full break/invert modes. -/
theorem xlate_inv_m {m : UAMode} (hbrk : m = .full → BrkMovesExist) : XlateInvSpecM m := by
  intro interp' r S who ok evs g ss vis hwf hS hsched hexp hnrc
  obtain ⟨hcompat, hgwf, ⟨_, _, hswf, hssf⟩, hmev⟩ := (explainsM_iff (m := m)).mp hexp
  obtain ⟨τ, ms, hf⟩ := accInvM_walk hbrk hmev (evs_acc := []) (ss_acc := []) (vis_acc := [])
    rfl rfl (by simpa using hsched) (by simpa using hgwf) (by simpa [runTrace, runSteps] using hswf)
    (by simpa using hssf) (by simpa using hnrc) (accInvM_nil hwf hS who ok hcompat)
  exact ⟨τ, ms, ⟨hf.cs, hf.clean.1.1, ⟨hf.clean.1.2, hf.out2⟩, hf.rng32⟩, hf.clean.2, hf.tr_eq,
    congrArg (_root_.DY.Spqr.zeroKey :: ·) hf.keys_eq,
    prefixTerms_eq_of_visSendPtEq r (runTrace r ss) hf.vpt, ptAtoms_eq_of_visSendPtEq hf.vpt⟩

/-- Every clean `ExplainsClassical` prefix explanation translates to a clean `ExplainsCli`
explanation with identical `runTrace`, `honestSalts`, `prefixTerms`, and `plaintextTerms`. -/
theorem xlate_inv : XlateInvSpec :=
  xlate_inv_m (m := .classical) (fun h => nomatch h)

/-- Parametric pre-key start excuse transfer for mode `m`. -/
theorem xlate_exc_p_m {m : UAMode} (hXI : XlateInvSpecM m) : XlateExcPSpecM m := by
  intro interp' r S who ok evs ev g₀ ss₀ vis₀ peer out p t_clean accepted
    hwf hS hsched _ hexp₀ _ hcmd hexit hpw hnk hrep₀ hncol τ₁ g ms _ _ hexc_m
  have hsched₀ : SchedFits (callsOf evs) who ok := by
    rw [callsOf_append] at hsched; exact schedFits_prefix hsched
  rcases hinp : ev.input with _ | ⟨tag, body⟩
  · rw [hinp] at hpw; cases hpw
  · apply hncol; rw [collisionAfterM_iff]
    refine ⟨evs, ev, [], g₀, ss₀, vis₀, rfl, hexp₀, ?_⟩
    rw [nextEventCollidesM_iff]; simp only [hcmd]; refine ⟨⟨out, hexit⟩, ?_⟩
    rw [hinp] at hpw hrep₀ ⊢
    refine Or.inr ⟨p, hpw, Or.inr ⟨hnk, (preKeyExcM_iff (m := m)).mpr ⟨hrep₀, fun g' ss' vis' hexp' hnrc' x hx => ?_⟩⟩⟩
    obtain ⟨τ₁', ms', hexp_c', hnrc_c', htr', hsalts', hpre', hpt'⟩ :=
      hXI hwf hS hsched₀ hexp' hnrc'
    have hx_m : x ∈ preKeyRepresentations interp' r S g' ms' ev.input := by
      rw [hinp]; rwa [preKeyRepresentations_eq htr']
    exact (bobStartCollision_iff htr' hsalts' hpre' hpt').mp
      (hexc_m.2 τ₁' g' ms' hexp_c' hnrc_c' x hx_m)

/-- `¬ CollisionAfterExplainedPrefixClassical` refutes `PreKeyStartCollidesOrRejectsMoves` at an
accepted pre-key `recv` run with unknown base key. -/
theorem xlate_exc_p : XlateExcPSpec :=
  xlate_exc_p_m (m := .classical) xlate_inv

end Symbolic.Proofs.Swarm.UA.XlateInv
