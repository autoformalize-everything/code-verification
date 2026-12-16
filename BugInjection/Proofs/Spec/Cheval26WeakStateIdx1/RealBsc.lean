/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridge
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBridgeCuts
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc40
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc81
public import BugInjection.Proofs.Spec.Common.CoinsFresh
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Swarm.CREF.ModelBridge

/-!
# Real-Primitive & Real-SPQR CLI Bridge and `SpecHalf` for `Cheval26WeakStateIdx1`

Combines `RealPtDead`, `RealBridgeCuts`, `RealDecomp40`, `RealDecomp81`, `RealBsc40`, and
`RealBsc81` to prove `spec_half_real_spqr` (`cliCompShapeRealSpec.SpecHalf` at
`CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup`), along with setup
satisfiability and `CoinsFresh`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Swarm.UA.Defs
open Symbolic.Proofs.Swarm.UA.ClassicalBridge
open Symbolic.Swarm.CREF
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned cliSetupMatchesRealPinned_satisfiable)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (StepReadsBobStartMismatch)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtDead
  (not_pt_cli_2_self_real not_pt_cli_5_self_real not_pt_cli_13_self_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBridgeCuts
  (explainsCli_take8_cut_real explainsCli_take16_cut_real no_coinSplit_matchedPrefix_real
   not_knownBaseKey_cli_8_real not_knownBaseKey_cli_16_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40 (split40_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp81
  (decomp81_full_real split81_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
  (not_stepReadsBobStartMismatch_of_pin not_stepReadsBobStartMismatch_of_pin_row2)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc40 (noBsc_x40_real)
export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81 (noBsc_x81_real)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. `{interp}`-Polymorphic `Step`/`Move` Helpers -/

theorem not_nextEventCollidesClassical_recv_preKey_sub_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {tag : BitVec 8} {body : HwBytes}
    {p : PreKeyFields}
    (hwf : ProtocolSetupWF r) (hsched : SchedFits (callsOf evs₁) who ok)
    (hex : ExplainsClassical interp r S g ss vis evs₁)
    (hnrc : ¬ ReadCollisionCliClassical interp r S g ss evs₁)
    (hcmd : ev.cmd = .recv peer) (hinp : ev.input = tag :: body)
    (htag : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag)
    (hp : parsePreKeyWire (tag :: body) = some p)
    (hnkb : ¬ KnownBaseKeyOn interp S g (runTrace r ss) p)
    (hno_bsc : ∀ (τ : List MachineEvent) (ms : List Move),
      ExplainsCli interp r S who ok (flatEvents evs₁) τ g ms →
      ¬ ReadCollision interp r S g ms τ → CompSetupSecrecy.NoBrk r ms →
      runTraceMoves r ms = runTrace r ss → honestSalts r ms = honestSaltsOf r ss →
      prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis →
      plaintextTerms (runVis r ms) = plaintextTerms vis →
      ∃ (ms' : List Move) (x : PreKeyRep),
        runTraceMoves r ms' = runTrace r ss ∧ honestSalts r ms' = honestSaltsOf r ss ∧
        (∀ u ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
          u ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms')) ∧
        plaintextTerms (runVis r ms') = plaintextTerms vis ∧
        x ∈ preKeyRepresentations interp r S g ms' (tag :: body) ∧
        ¬ BobStartCollision interp r S g ms' p x) :
    ¬ NextEventCollidesClassical interp r S g ss vis evs₁ ev := by
  intro hcol; simp only [NextEventCollidesClassical, hcmd, hinp] at hcol
  rcases hcol.2 with ⟨htag_eq, _⟩ | ⟨p', hp', ⟨hkb, _⟩ | ⟨_, hpk⟩⟩
  · exact htag htag_eq
  · rw [hp] at hp'; cases Option.some.inj hp'; exact hnkb hkb
  · rw [hp] at hp'; cases Option.some.inj hp'
    obtain ⟨τ, ms, hex_cli, hnrc_cli, hnb, htr, hsalts, hpre, hpt⟩ :=
      xlate_inv_with_noBrk hwf hsched hex hnrc
    obtain ⟨ms', x, htr', hsalts', hsend', hpt', hx, hnbsc⟩ :=
      hno_bsc τ ms hex_cli hnrc_cli hnb htr hsalts hpre hpt
    have hx_on : x ∈ preKeyRepresentationsOn interp r S g (runTrace r ss) (tag :: body) := by
      rwa [← Symbolic.Proofs.Swarm.UA.XlateSteps.preKeyRepresentations_eq htr']
    exact hnbsc (bobStartCollision_of_bobStartCollisionOn_sub htr' hsalts' hsend' hpt'
      (hpk.2 g ss vis hex hnrc x hx_on))

theorem bobStartOk_of_runMatches_recv {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ev : RunEvent} {v : List VisEntry} {peer : CryptoVerification.SignalSession.Address}
    (hcmd : ev.cmd = .recv peer)
    (hrm : RunMatches interp r S g tr (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev v initIds) :
    Nonempty (CompSetupSecrecy.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) := by
  obtain ⟨_, _, _, _, hok, ⟨out, hexit⟩, hv_eq, inp, drs, outs, hv_split, _, _, houts, _, _⟩ := hrm
  unfold OutputsMatch at houts; rw [hexit, hcmd] at houts
  obtain ⟨vo, rfl, hvo⟩ := houts
  have hvo_k : vo.kind = .accept := hvo.1.symm
  let s := Step.bobStart b a kh regA mh pqIdx spqrMsgIdx
  have hvo_mem : vo ∈ stepView s tr (runWrapped ev) := by rw [← hv_eq, hv_split]; simp
  dsimp only [s, stepView] at hvo_mem
  rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hvo_mem
  have hvo_bob : vo ∈ bobVis tr (s.next tr) mh (bobOpkPk b kh tr) := by
    rcases List.mem_append.mp hvo_mem with hb | hexp
    · exact hb
    · have hk := Symbolic.Proofs.Swarm.UA.XlateSteps.exposures_kind hexp
      rw [hvo_k] at hk; cases hk
  let sh := (bobVis tr (s.next tr) mh (bobOpkPk b kh tr)).length
  let m_mv := Move.bobStart b a kh regA mh pqIdx spqrMsgIdx sh
  have hnext_eq : s.next tr = m_mv.next tr := by
    dsimp only [s, m_mv, Step.next, Step.toInput]
    erw [Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next]
    exact (Symbolic.Swarm.CREF.b5_bobStart_next b a kh regA mh pqIdx spqrMsgIdx sh tr).symm
  have hvo_mv : vo ∈ m_mv.vis tr := by
    rw [Symbolic.Swarm.CREF.xpl_vis_eq]
    refine List.mem_append_left _ ?_
    dsimp only [m_mv, Symbolic.Swarm.CREF.xpl_ownVis]
    rw [← hnext_eq, List.take_length]
    exact hvo_bob
  exact CompSetupSecrecy.bobStart_accept_ok hvo_mv hvo_k

theorem not_readCollisionCliClassical_of_real_recv
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hex : ExplainsClassical interp r S g ss vis evs)
    (hrecv : ∀ evs₁ ev evs₂ out peer,
      evs = evs₁ ++ .run ev :: evs₂ → ev.cmd = .recv peer → ev.exit = some (0, out) →
      (∃ p, parsePreKeyWire ev.input = some p ∧
        ∀ ss₁ vis₁, ExplainsClassical interp r S g ss₁ vis₁ evs₁ →
          ¬ KnownBaseKeyOn interp S g (runTrace r ss₁) p) ∧
      (∀ ss₁ vis₁ tr_ss b a kh regA mh pq spqr,
        ExplainsClassical interp r S g ss₁ vis₁ evs₁ →
        runTrace r ss₁ = tr_ss →
        CompSetupSecrecy.BobStartOk tr_ss b a kh regA mh pq spqr →
        ¬ StepReadsBobStartMismatch interp r S g tr_ss ev.input mh)) :
    ¬ ReadCollisionCliClassical interp r S g ss evs := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, ⟨peer, hcmd⟩, hexit, hme₁, hscol⟩
  have splitParty : m.cls = StepClass.party →
      ∃ v initIds, ExplainsClassical interp r S g ss₁ vis₁ evs₁ ∧
        RunMatches interp r S g (runTrace r ss₁) m ev v initIds := fun hm_cls => by
    obtain ⟨hsub, v, initIds, hrm⟩ := matchesEventsClassical_split_party_sub evs₁ hme₁ hm_cls hexit
      (by rw [← hss, ← hevs]; exact hex.2.2.2)
    exact ⟨v, initIds, ⟨hex.1, ⟨fun ve hve => hex.2.1.1 ve (hsub ve hve), hex.2.1.2.1,
      fun ve hve => hex.2.1.2.2 ve (hsub ve hve)⟩,
      modelRunWF_of_append_local (hss ▸ hex.2.2.1), hme₁⟩, hrm⟩
  cases hm_eq : m with
  | bobStart b a kh regA mh pq spqr =>
    obtain ⟨_, _, hex₁, hrm⟩ := splitParty (by rw [hm_eq]; rfl)
    rw [hm_eq] at hrm hscol
    obtain ⟨w_bob⟩ := bobStartOk_of_runMatches_recv hcmd hrm
    exact (hrecv evs₁ ev evs₂ out peer hevs hcmd hexit).2
      ss₁ vis₁ (runTrace r ss₁) b a kh regA mh pq spqr hex₁ rfl w_bob hscol
  | messageDecrypt _ _ msgIdx _ _ | messageDecryptSkipped _ _ msgIdx _ _ _ =>
    obtain ⟨_, _, hex₁, hrm⟩ := splitParty (by rw [hm_eq]; rfl)
    rw [hm_eq] at hrm
    obtain ⟨p, hp, hnkb⟩ := (hrecv evs₁ ev evs₂ out peer hevs hcmd hexit).1
    obtain ⟨_, _, _, _, _, _, _, _, hpf_all⟩ := hrm.2.2.2.2.2.2.2
    obtain ⟨ek, hek, heq⟩ := hpf_all p hp
    exact hnkb ss₁ vis₁ hex₁ ⟨ek, hek, heq.symm⟩
  | _ => rw [hm_eq] at hscol; exact hscol

private theorem step_runSteps_le (s : Step) (pre : List Step) (tr : ExecTrace) :
    tr ≤ runSteps pre (s.next tr) :=
  DY.Trace.le_trans _ _ _ (step_le_next_local s tr) (runSteps_le_local pre _)

theorem matchesEventsClassical_take8_sendTerms_gen {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry}
    (hmev : MatchesEventsClassical interp r S g (setupTrace r) ss [.run ev0, .run ev1, .run ev2] vis) :
    ∃ tr₁ idx₁ ek₁ ct₁ m₁ tr₂ idx₂ ek₂ ct₂ m₂,
      tr₁ ≤ runTrace r ss ∧ pendingPreKey tr₁ idx₁ = some (ek₁, ct₁) ∧
      tr₂ ≤ runTrace r ss ∧ pendingPreKey tr₂ idx₂ = some (ek₂, ct₂) ∧
      (vis.filter (·.kind == .send)).flatMap (·.terms) = [ek₁, ct₁, m₁, ek₂, ct₂, m₂] := by
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hrm₀, hmev₁⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := []) rfl hmev
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hrm₁, hmev₂⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := sendAt 37) rfl hmev₁
  obtain ⟨pre₂, s₂, ss₃, v₂, vs₃, rfl, rfl, hrm₂, hmev₃⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := wireAt 40) rfl hmev₂
  cases matchesEventsClassical_nil_vis_local hmev₃
  have hv₀ := runMatches_filter_send_init rfl hrm₀
  obtain ⟨idx₁, _, _, m₁, _, _, hwrap₁, _⟩ := runMatches_filter_send_send rfl hrm₁
  obtain ⟨ek₁, ct₁, hppk₁, hv₁⟩ := hwrap₁ runWrapped_ev1
  obtain ⟨idx₂, _, _, m₂, _, _, hwrap₂, _⟩ := runMatches_filter_send_send rfl hrm₂
  obtain ⟨ek₂, ct₂, hppk₂, hv₂⟩ := hwrap₂ runWrapped_ev2
  have htr_eq : runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: ss₃))) =
      runSteps ss₃ (s₂.next (runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))))) := by
    change runSteps (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: ss₃))) (setupTrace r) = _
    simp only [runSteps_append_local, runSteps]
  have hle₂ : runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) ≤
      runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: ss₃))) := by
    rw [htr_eq]; exact DY.Trace.le_trans _ _ _ (step_le_next_local s₂ _) (runSteps_le_local ss₃ _)
  have hle₁ : runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))) ≤
      runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: ss₃))) :=
    DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (step_le_next_local s₁ _) (runSteps_le_local pre₂ _)) hle₂
  refine ⟨_, idx₁, ek₁, ct₁, m₁, _, idx₂, ek₂, ct₂, m₂, hle₁, hppk₁, hle₂, hppk₂, ?_⟩
  simp only [List.append_nil, List.filter_append, hv₀, hv₁, hv₂]; rfl

theorem matchesEventsClassical_take16_sendTerms_gen {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry}
    (hmev : MatchesEventsClassical interp r S g (setupTrace r) ss
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5] vis) :
    ∃ tr₁ idx₁ ek₁ ct₁ m₁ tr₂ idx₂ ek₂ ct₂ m₂ tr₅ idx₅ ek₅ ct₅ m₅,
      tr₁ ≤ runTrace r ss ∧ pendingPreKey tr₁ idx₁ = some (ek₁, ct₁) ∧
      tr₂ ≤ runTrace r ss ∧ pendingPreKey tr₂ idx₂ = some (ek₂, ct₂) ∧
      tr₅ ≤ runTrace r ss ∧ pendingPreKey tr₅ idx₅ = some (ek₅, ct₅) ∧
      (vis.filter (·.kind == .send)).flatMap (·.terms) =
        [ek₁, ct₁, m₁, ek₂, ct₂, m₂, ek₅, ct₅, m₅] := by
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hrm₀, hmev₁⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := []) rfl hmev
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hrm₁, hmev₂⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := sendAt 37) rfl hmev₁
  obtain ⟨pre₂, s₂, ss₃, v₂, vs₃, rfl, rfl, hrm₂, hmev₃⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := wireAt 40) rfl hmev₂
  obtain ⟨pre₃, s₃, ss₄, v₃, vs₄, rfl, rfl, hrm₃, hmev₄⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := acceptAt 42) rfl hmev₃
  obtain ⟨pre₄, s₄, ss₅, v₄, vs₅, rfl, rfl, hrm₄, hmev₅⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := []) rfl hmev₄
  obtain ⟨pre₅, s₅, ss₆, v₅, vs₆, rfl, rfl, hrm₅, hmev₆⟩ :=
    matchesEventsClassical_run_exit0_inv_local (out := sendAt 80) rfl hmev₅
  cases matchesEventsClassical_nil_vis_local hmev₆
  have hv₀ := runMatches_filter_send_init rfl hrm₀
  obtain ⟨idx₁, _, _, m₁, _, _, hwrap₁, _⟩ := runMatches_filter_send_send rfl hrm₁
  obtain ⟨ek₁, ct₁, hppk₁, hv₁⟩ := hwrap₁ runWrapped_ev1
  obtain ⟨idx₂, _, _, m₂, _, _, hwrap₂, _⟩ := runMatches_filter_send_send rfl hrm₂
  obtain ⟨ek₂, ct₂, hppk₂, hv₂⟩ := hwrap₂ runWrapped_ev2
  have hv₃ := runMatches_filter_send_recv rfl hrm₃
  have hv₄ := runMatches_filter_send_init rfl hrm₄
  obtain ⟨idx₅, _, _, m₅, _, _, hwrap₅, _⟩ := runMatches_filter_send_send rfl hrm₅
  obtain ⟨ek₅, ct₅, hppk₅, hv₅⟩ := hwrap₅ runWrapped_ev5
  let tr_s₁ := runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r)))
  let tr_s₂ := runSteps pre₂ (s₁.next tr_s₁)
  let tr_s₃ := runSteps pre₃ (s₂.next tr_s₂)
  let tr_s₄ := runSteps pre₄ (s₃.next tr_s₃)
  let tr_s₅ := runSteps pre₅ (s₄.next tr_s₄)
  have htr_eq : runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ ::
        (pre₃ ++ s₃ :: (pre₄ ++ s₄ :: (pre₅ ++ s₅ :: ss₆)))))) =
      runSteps ss₆ (s₅.next tr_s₅) := by
    change runSteps (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ ::
      (pre₃ ++ s₃ :: (pre₄ ++ s₄ :: (pre₅ ++ s₅ :: ss₆)))))) (setupTrace r) = _
    simp only [tr_s₅, tr_s₄, tr_s₃, tr_s₂, tr_s₁, runSteps_append_local, runSteps]
  have hle₅ : tr_s₅ ≤ runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ ::
      (pre₃ ++ s₃ :: (pre₄ ++ s₄ :: (pre₅ ++ s₅ :: ss₆)))))) := by
    rw [htr_eq]; exact step_runSteps_le s₅ ss₆ tr_s₅
  have hle₂_tot : tr_s₂ ≤ runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ ::
      (pre₃ ++ s₃ :: (pre₄ ++ s₄ :: (pre₅ ++ s₅ :: ss₆)))))) :=
    DY.Trace.le_trans _ _ _ (step_runSteps_le s₂ pre₃ tr_s₂)
      (DY.Trace.le_trans _ _ _ (step_runSteps_le s₃ pre₄ tr_s₃)
        (DY.Trace.le_trans _ _ _ (step_runSteps_le s₄ pre₅ tr_s₄) hle₅))
  refine ⟨tr_s₁, idx₁, ek₁, ct₁, m₁, tr_s₂, idx₂, ek₂, ct₂, m₂, tr_s₅, idx₅, ek₅, ct₅, m₅,
    DY.Trace.le_trans _ _ _ (step_runSteps_le s₁ pre₂ tr_s₁) hle₂_tot, hppk₁, hle₂_tot, hppk₂, hle₅, hppk₅, ?_⟩
  simp only [List.append_nil, List.filter_append, hv₀, hv₁, hv₂, hv₃, hv₄, hv₅]; rfl

open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix40Enum
  (coinSplit_kinds effect_index_split40 getElem?_middle matchedPrefix_split_seg
   not_noSessionEffect_of_next_eq_encNextTr not_noSessionEffect_of_next_eq_iniAliceStartTr
   take_middle) in
theorem decomp40_of_mp_links_gen {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms' : List Move} {tr₁ tr₂ tr₃ : ExecTrace} {cl₁ cl₂ : Nat} {b1 b2 : List MachineEvent}
    (hc1 : CoinSplit (seg 35 3) b1) (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms' ((seg 0 35 ++ b1) ++ b2))
    (hlinks : WsIdx1PrefDefs.Links40Own r ms' tr₁ tr₂ tr₃ cl₁ cl₂) :
    ∃ (pre mid₁ mid₂ post : List Move) (hb₁ : DY.Libsignal.PQXDH.BundleHandles) (sh₁ s₁ s₂ : Nat),
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁
      let w := some (tr₁.length + 3, tr₁.length + 4)
      let m₁ := Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w
      let m₂ := Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w
      let o₁ := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none
      let stA₁ := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o₁
      let stA₁' := CompPrefixInvEnc.encSt tr₂ stA₁ cl₁
      ms' = pre ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: post ∧
      tr₁ = (runMoves pre (setupTrace r)).1 ∧
      tr₂ = (runMoves mid₁ (m₀.next tr₁)).1 ∧
      tr₃ = (runMoves mid₂ (m₁.next tr₂)).1 ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre ∧
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid₁ ∧
      MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂ ∧
      MovesFrom InvisibleNoEffect (m₂.next tr₃) post ∧
      m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o₁ ∧
      m₁.next tr₂ = CompPrefixInvEnc.encNextTr tr₂ r.alice s₁ stA₁ cl₁ (tr₂.length + 2) ∧
      m₂.next tr₃ = CompPrefixInvEnc.encNextTr tr₃ r.alice s₂ stA₁' cl₂ (tr₃.length + 2) := by
  obtain ⟨ks1, hks1_eq, hks1⟩ :=
    coinSplit_kinds (show CoinSplit [.pt _, .rng _, .send _] b1 from hc1)
  obtain ⟨ks2, hks2_eq, hks2⟩ := coinSplit_kinds hc2
  obtain ⟨ms₂, pre₃, post, m₂, hms', hmp38, hpre₃, _, hpost⟩ :=
    matchedPrefix_split_seg hmp hks2_eq (.inr rfl) hks2
  obtain ⟨ms₁, pre₂, post₂, m₁, hms₂, hmp35, hpre₂, _, hpost₂⟩ :=
    matchedPrefix_split_seg hmp38 hks1_eq (.inr rfl) hks1
  have hmp35' : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₁ ([] ++ seg 0 35) := hmp35
  obtain ⟨ms₀, pre₁, post₁, m₀, hms₁, hmp0, hpre₁, _, hpost₁⟩ :=
    matchedPrefix_split_seg hmp35' seg0_kinds (.inl rfl) (fun k hk => .inl (replicate_rng 34 k hk))
  let pre := ms₀ ++ pre₁; let mid₁ := post₁ ++ pre₂; let mid₂ := post₂ ++ pre₃
  let tr₁_m := (runMoves pre (setupTrace r)).1
  have htr₁_m : runTraceMoves r (ms₀ ++ pre₁) = tr₁_m := by rw [xpl_runTrace_eq]
  rw [htr₁_m] at hpost₁
  have hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre := by
    rw [movesFrom_append, ← xpl_runTrace_eq]
    exact ⟨BobDone.movesFrom_invisibleNoEffect_of_matchedPrefix_nil hmp0, hpre₁⟩
  let tr₂_m := (runMoves mid₁ (m₀.next tr₁_m)).1
  have htr_ms₁ : runTraceMoves r ms₁ = (runMoves post₁ (m₀.next tr₁_m)).1 := by
    rw [hms₁, xpl_runTrace_eq, CompPrefixInvStruct.runMoves_append_fst]; rfl
  have htr₂_m : runTraceMoves r (ms₁ ++ pre₂) = tr₂_m := by
    rw [CompPrefixInvStruct.runTrace_append, htr_ms₁]
    dsimp [tr₂_m, mid₁]; rw [CompPrefixInvStruct.runMoves_append_fst]
  rw [htr₂_m] at hpost₂
  have hmid₁ : MovesFrom InvisibleNoEffect (m₀.next tr₁_m) mid₁ := by
    dsimp [mid₁]; rw [movesFrom_append, ← htr_ms₁]; exact ⟨hpost₁, hpre₂⟩
  let tr₃_m := (runMoves mid₂ (m₁.next tr₂_m)).1
  have hms₂_eq : ms₂ = pre ++ m₀ :: mid₁ ++ m₁ :: post₂ := by
    dsimp [pre, mid₁]; rw [hms₂, hms₁]; simp only [List.append_assoc, List.cons_append]
  have htr_ms₂ : runTraceMoves r ms₂ = (runMoves post₂ (m₁.next tr₂_m)).1 := by
    rw [hms₂_eq, xpl_runTrace_eq, CompPrefixInvStruct.runMoves_append_fst,
      CompPrefixInvStruct.runMoves_append_fst]; rfl
  have htr₃_m : runTraceMoves r (ms₂ ++ pre₃) = tr₃_m := by
    rw [CompPrefixInvStruct.runTrace_append, htr_ms₂]
    dsimp [tr₃_m, mid₂]; rw [CompPrefixInvStruct.runMoves_append_fst]
  rw [htr₃_m] at hpost
  have hmid₂ : MovesFrom InvisibleNoEffect (m₁.next tr₂_m) mid₂ := by
    dsimp [mid₂]; rw [movesFrom_append, ← htr_ms₂]; exact ⟨hpost₂, hpre₃⟩
  have hms'_eq : ms' = pre ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: post := by
    dsimp [mid₂]; rw [hms', hms₂_eq]; simp only [List.append_assoc, List.cons_append]
  obtain ⟨k₁, k₂, k₃, hb₁, sh₁, s₁, s₂, _, _, htr₁_k, hget₁, htr₂_k, hget₂, htr₃_k, hget₃,
    hnext₀, hnext₁, hnext₂⟩ := hlinks
  rw [WsIdx1Prefix40Enum.census_iniAliceStartTr_eq, WsIdx1Prefix40Enum.census_iniAliceOut_eq] at hnext₀
  rw [WsIdx1Prefix40Enum.census_encNextTr_eq, WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
      WsIdx1Prefix40Enum.census_iniAliceOut_eq] at hnext₁
  rw [WsIdx1Prefix40Enum.census_encNextTr_eq, WsIdx1Prefix40Enum.census_encSt_eq,
      WsIdx1Prefix40Enum.census_iniAliceStartState_eq, WsIdx1Prefix40Enum.census_iniAliceOut_eq] at hnext₂
  let m₀' := Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁
  let w := some (tr₁.length + 3, tr₁.length + 4)
  let m₁' := Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w
  let m₂' := Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w
  have hneff₁ : ¬ NoSessionEffect (runTraceMoves r (ms'.take k₁)) m₀' :=
    htr₁_k ▸ not_noSessionEffect_of_next_eq_iniAliceStartTr hnext₀
  have hneff₂ : ¬ NoSessionEffect (runTraceMoves r (ms'.take k₂)) m₁' :=
    htr₂_k ▸ not_noSessionEffect_of_next_eq_encNextTr hnext₁
  have hneff₃ : ¬ NoSessionEffect (runTraceMoves r (ms'.take k₃)) m₂' :=
    htr₃_k ▸ not_noSessionEffect_of_next_eq_encNextTr hnext₂
  rw [hms'_eq] at hget₁ hget₂ hget₃ hneff₁ hneff₂ hneff₃
  have hor₁ := effect_index_split40 hpre hmid₁ hmid₂ hpost hget₁ hneff₁
  have hor₂ := effect_index_split40 hpre hmid₁ hmid₂ hpost hget₂ hneff₂
  have hor₃ := effect_index_split40 hpre hmid₁ hmid₂ hpost hget₃ hneff₃
  have hk₁_eq : k₁ = pre.length := by omega
  have hk₂_eq : k₂ = (pre ++ m₀ :: mid₁).length := by simp only [List.length_append, List.length_cons]; omega
  have hk₃_eq : k₃ = (pre ++ m₀ :: mid₁ ++ m₁ :: mid₂).length := by
    simp only [List.length_append, List.length_cons]; omega
  subst hk₁_eq hk₂_eq hk₃_eq
  have hm₀_eq : m₀ = m₀' := by
    have h := getElem?_middle pre (mid₁ ++ m₁ :: mid₂ ++ m₂ :: post) m₀
    simp only [List.append_assoc, List.cons_append] at h hget₁
    exact Option.some.inj (h.symm.trans hget₁)
  have hm₁_eq : m₁ = m₁' := by
    have h := getElem?_middle (pre ++ m₀ :: mid₁) (mid₂ ++ m₂ :: post) m₁
    simp only [List.append_assoc, List.cons_append] at h hget₂
    exact Option.some.inj (h.symm.trans hget₂)
  have hm₂_eq : m₂ = m₂' := by
    have h := getElem?_middle (pre ++ m₀ :: mid₁ ++ m₁ :: mid₂) post m₂
    simp only [List.append_assoc, List.cons_append] at h hget₃
    exact Option.some.inj (h.symm.trans hget₃)
  subst hm₀_eq hm₁_eq hm₂_eq
  have htr₁_eq : tr₁ = (runMoves pre (setupTrace r)).1 := by
    rw [← htr₁_k, hms'_eq]
    have h := take_middle pre (mid₁ ++ m₁' :: mid₂ ++ m₂' :: post) m₀'
    simp only [List.append_assoc, List.cons_append] at h ⊢
    rw [h, xpl_runTrace_eq]
  have htr₂_eq : tr₂ = (runMoves mid₁ (m₀'.next tr₁)).1 := by
    rw [← htr₂_k, hms'_eq]
    have h := take_middle (pre ++ m₀' :: mid₁) (mid₂ ++ m₂' :: post) m₁'
    have hassoc : pre ++ m₀' :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: post =
        (pre ++ m₀' :: mid₁) ++ m₁' :: (mid₂ ++ m₂' :: post) := by
      simp only [List.append_assoc, List.cons_append]
    rw [hassoc, h, xpl_runTrace_eq, CompPrefixInvStruct.runMoves_append_fst, ← htr₁_eq]; rfl
  have htr₃_eq : tr₃ = (runMoves mid₂ (m₁'.next tr₂)).1 := by
    rw [← htr₃_k, hms'_eq, take_middle (pre ++ m₀' :: mid₁ ++ m₁' :: mid₂) post m₂',
      xpl_runTrace_eq, CompPrefixInvStruct.runMoves_append_fst,
      CompPrefixInvStruct.runMoves_append_fst, ← htr₁_eq]
    change (runMoves mid₂ (m₁'.next (runMoves mid₁ (m₀'.next tr₁)).1)).1 = _
    rw [← htr₂_eq]
  dsimp only [tr₁_m, tr₂_m, tr₃_m] at hmid₁ hmid₂ hpost
  rw [← htr₁_eq] at hmid₁ hmid₂ hpost
  rw [← htr₂_eq] at hmid₂ hpost
  rw [← htr₃_eq] at hpost
  exact ⟨pre, mid₁, mid₂, post, hb₁, sh₁, s₁, s₂, hms'_eq, htr₁_eq, htr₂_eq, htr₃_eq,
    hpre, hmid₁, hmid₂, hpost, hnext₀, hnext₁, hnext₂⟩

private theorem no_leak_of_forall2 {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {τ : List MachineEvent} {vs : List VisEntry}
    (hf : List.Forall₂ (EventMatchesEntry i r S g) τ vs)
    (hτ : ∀ e ∈ τ, eventKind e ≠ .leak) :
    ∀ ve ∈ vs, ve.kind ≠ .leak := by
  induction hf with
  | nil => intro _ h; nomatch h
  | @cons e ve _ _ hm _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [← hm.1]; exact hτ e List.mem_cons_self
    · exact ih (fun y hy => hτ y (List.mem_cons_of_mem _ hy)) x hx'

private theorem coinSplit_send_no_leak {pt c w : HwBytes} {b : List MachineEvent}
    (hc : CoinSplit [.pt pt, .rng c, .send w] b) :
    ∀ e ∈ b, eventKind e ≠ .leak := by
  obtain ⟨pieces, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc
  intro e he
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨_, _, rfl⟩ | rfl <;> nofun

private theorem split40_no_leak_local {b1 b2 : List MachineEvent}
    (hc1 : CoinSplit (seg 35 3) b1) (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2) :
    ∀ e ∈ ((seg 0 35 ++ b1) ++ b2), eventKind e ≠ .leak := by
  intro e he
  rcases List.mem_append.mp he with he01 | he2
  · rcases List.mem_append.mp he01 with he0 | he1
    · exact (by decide : ∀ x ∈ seg 0 35, eventKind x ≠ .leak) e he0
    · exact coinSplit_send_no_leak hc1 e he1
  · exact coinSplit_send_no_leak hc2 e he2

private theorem encrypt2_swap_props {r : Records} {ms ms' : List Move}
    (hsw : ∃ P₁ mid₂ post me s₁ cl₁ pq₁ s₂ cl₂ pq₂ w₁ w₂ w₁' w₂',
      ms = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: post ∧
      ms' = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂' :: post) :
    runTraceMoves r ms' = runTraceMoves r ms ∧
    honestSalts r ms' = honestSalts r ms ∧
    plaintextTerms (runVis r ms') = plaintextTerms (runVis r ms) ∧
    List.Forall₂ SendSwapRel
      ((runVis r ms).filter (·.kind == .send)) ((runVis r ms').filter (·.kind == .send)) := by
  obtain ⟨P₁, mid₂, post, me, s₁, cl₁, pq₁, s₂, cl₂, pq₂, w₁, w₂, w₁', w₂', rfl, rfl⟩ := hsw
  have hA : ∀ u₁ u₂, P₁ ++ .encrypt me s₁ cl₁ pq₁ u₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ u₂ :: post =
      P₁ ++ .encrypt me s₁ cl₁ pq₁ u₁ :: (mid₂ ++ .encrypt me s₂ cl₂ pq₂ u₂ :: post) := by
    intros; simp only [List.append_assoc, List.cons_append]
  refine ⟨by rw [runTraceMoves_encrypt_swap (w₁ := w₂), hA, runTraceMoves_encrypt_swap (w₁ := w₁), ← hA],
    by rw [honestSalts_encrypt_swap (w₁ := w₂), hA, honestSalts_encrypt_swap (w₁ := w₁), ← hA],
    by rw [plaintextTerms_runVis_encrypt_swap (w₁ := w₂), hA, plaintextTerms_runVis_encrypt_swap (w₁ := w₁), ← hA],
    forall₂_sendSwapRel_trans ?_ (runVis_filter_send_encrypt_swap (w₁ := w₂) (w₂ := w₂'))⟩
  rw [hA w₁ w₂, hA w₁' w₂]; exact runVis_filter_send_encrypt_swap (w₁ := w₁) (w₂ := w₁')

private theorem encrypt3_swap_props {r : Records} {ms ms' : List Move}
    (hsw : ∃ P₁ mid₂ P₂ post₅ me s₁ cl₁ pq₁ s₂ cl₂ pq₂ s₅ cl₅ pq₅ w₁ w₂ w₅ w₁' w₂' w₅',
      ms = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅ :: post₅ ∧
      ms' = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂' :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅' :: post₅) :
    runTraceMoves r ms' = runTraceMoves r ms ∧
    honestSalts r ms' = honestSalts r ms ∧
    plaintextTerms (runVis r ms') = plaintextTerms (runVis r ms) ∧
    List.Forall₂ SendSwapRel
      ((runVis r ms).filter (·.kind == .send)) ((runVis r ms').filter (·.kind == .send)) := by
  obtain ⟨P₁, mid₂, P₂, post₅, me, s₁, cl₁, pq₁, s₂, cl₂, pq₂, s₅, cl₅, pq₅,
    w₁, w₂, w₅, w₁', w₂', w₅', rfl, rfl⟩ := hsw
  have hA₁ : ∀ u₁ u₂ u₅, P₁ ++ .encrypt me s₁ cl₁ pq₁ u₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ u₂ :: P₂ ++
      .encrypt me s₅ cl₅ pq₅ u₅ :: post₅ =
      P₁ ++ .encrypt me s₁ cl₁ pq₁ u₁ :: (mid₂ ++ .encrypt me s₂ cl₂ pq₂ u₂ :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ u₅ :: post₅) := by intros; simp only [List.append_assoc, List.cons_append]
  have hA₂ : ∀ u₁ u₂ u₅, P₁ ++ .encrypt me s₁ cl₁ pq₁ u₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ u₂ :: P₂ ++
      .encrypt me s₅ cl₅ pq₅ u₅ :: post₅ =
      (P₁ ++ .encrypt me s₁ cl₁ pq₁ u₁ :: mid₂) ++ .encrypt me s₂ cl₂ pq₂ u₂ ::
        (P₂ ++ .encrypt me s₅ cl₅ pq₅ u₅ :: post₅) := by intros; simp only [List.append_assoc, List.cons_append]
  have h12 : List.Forall₂ SendSwapRel
      ((runVis r (P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅ :: post₅)).filter (·.kind == .send))
      ((runVis r (P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅ :: post₅)).filter (·.kind == .send)) := by
    rw [hA₁ w₁ w₂ w₅, hA₁ w₁' w₂ w₅]; exact runVis_filter_send_encrypt_swap (w₁ := w₁) (w₂ := w₁')
  have h23 : List.Forall₂ SendSwapRel
      ((runVis r (P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅ :: post₅)).filter (·.kind == .send))
      ((runVis r (P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂' :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅ :: post₅)).filter (·.kind == .send)) := by
    rw [hA₂ w₁' w₂ w₅, hA₂ w₁' w₂' w₅]; exact runVis_filter_send_encrypt_swap (w₁ := w₂) (w₂ := w₂')
  exact ⟨by rw [runTraceMoves_encrypt_swap (w₁ := w₅), hA₂, runTraceMoves_encrypt_swap (w₁ := w₂),
              ← hA₂, hA₁, runTraceMoves_encrypt_swap (w₁ := w₁), ← hA₁],
    by rw [honestSalts_encrypt_swap (w₁ := w₅), hA₂, honestSalts_encrypt_swap (w₁ := w₂),
        ← hA₂, hA₁, honestSalts_encrypt_swap (w₁ := w₁), ← hA₁],
    by rw [plaintextTerms_runVis_encrypt_swap (w₁ := w₅), hA₂, plaintextTerms_runVis_encrypt_swap (w₁ := w₂),
        ← hA₂, hA₁, plaintextTerms_runVis_encrypt_swap (w₁ := w₁), ← hA₁],
    forall₂_sendSwapRel_trans (forall₂_sendSwapRel_trans h12 h23)
      (runVis_filter_send_encrypt_swap (w₁ := w₅) (w₂ := w₅'))⟩

private theorem decomp81_pin_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ms' : List Move}
    {tr₁ tr₂ tr₃ tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    {b1 b2 b5 : List MachineEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hnb' : CompSetupSecrecy.NoBrk r ms')
    (hrf : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who ms')
    (hc1 : CoinSplit (seg 35 3) b1) (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hc5 : CoinSplit (seg 78 3) b5)
    (hmp' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms'
      (((((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35) ++ b5))
    (hlinks : WsIdx1PrefDefs.Links81Own r ms' tr₁ tr₂ tr₃ tr₄ tr₅ cl₁ cl₂ cl₅) :
    ∃ (pre₀ mid₁' mid₂' mid₃' mid₄' mid₅' post₅' : List Move)
      (hb₁ hb₂ : DY.Libsignal.PQXDH.BundleHandles) (sh₁ sh₂ s₁' s₂' s₅' : Nat)
      (m₃ : Move) (tr_bob : ExecTrace)
      (b_bob a_bob : Participant) (kh_s : DY.Libsignal.PQXDH.BobKeyHandles)
      (regIdxA : Nat) (mh_s : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx_s : Nat)
      (spqrMsgIdx_s : UInt32) (sh_bob : Nat)
      (w_bob_s : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh_s regIdxA mh_s pqIdx_s spqrMsgIdx_s),
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁
      let m₁ := Move.encrypt r.alice s₁' cl₁ (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
      let m₂ := Move.encrypt r.alice s₂' cl₂ (tr₃.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
      let m₄ := Move.aliceStart r.alice r.bob 4 6 hb₂ sh₂
      let m₅ := Move.encrypt r.alice s₅' cl₅ (tr₅.length + 2) (some (tr₄.length + 3, tr₄.length + 4))
      let o₁ := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none
      let stA₁ := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o₁
      let o₂ := CompPrefixInvAlice.iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none
      m₃ = Move.bobStart b_bob a_bob kh_s regIdxA mh_s pqIdx_s spqrMsgIdx_s sh_bob ∧
      ms' = pre₀ ++ m₀ :: mid₁' ++ m₁ :: mid₂' ++ m₂ :: mid₃' ++ m₃ :: mid₄' ++
        m₄ :: mid₅' ++ m₅ :: post₅' ∧
      tr₁ = (runMoves pre₀ (setupTrace r)).1 ∧
      tr₂ = (runMoves mid₁' (m₀.next tr₁)).1 ∧
      tr₃ = (runMoves mid₂' (m₁.next tr₂)).1 ∧
      tr_bob = (runMoves mid₃' (m₂.next tr₃)).1 ∧
      tr₄ = (runMoves mid₄' (m₃.next tr_bob)).1 ∧
      tr₅ = (runMoves mid₅' (m₄.next tr₄)).1 ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre₀ ∧
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid₁' ∧
      MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂' ∧
      MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃' ∧
      MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄' ∧
      MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅' ∧
      MovesFrom InvisibleNoEffect (m₅.next tr₅) post₅' ∧
      m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o₁ ∧
      m₁.next tr₂ = CompPrefixInvEnc.encNextTr tr₂ r.alice s₁' stA₁ cl₁ (tr₂.length + 2) ∧
      m₂.next tr₃ = CompPrefixInvEnc.encNextTr tr₃ r.alice s₂'
        (CompPrefixInvEnc.encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2) ∧
      m₃.next tr_bob = PtPrefixInv78a.bobStartTr tr_bob b_bob a_bob w_bob_s ∧
      m₄.next tr₄ = CompPrefixInvAlice.iniAliceStartTr tr₄ r.alice r.bob o₂ ∧
      m₅.next tr₅ = CompPrefixInvEnc.encNextTr tr₅ r.alice s₅'
        (CompPrefixInvAlice.iniAliceStartState tr₄ r.bob o₂) cl₅ (tr₅.length + 2) := by
  obtain ⟨pre₀, mid₁', mid₂', mid₃', mid₄', mid₅', post₅',
    hb₀, hb₄, sh₀, sh₄, cl₁', e₁, c₁, cl₂', e₂, c₂, cl₅', e₅, c₅,
    b_bob, a_bob, kh_s, regIdxA, mh_s, pqIdx_s, spqrMsgIdx_s, sh_bob,
    tr₁', tr₂', tr₃', tr_bob, tr₄', tr₅', w_bob_s, _, _, _, _,
    htr₁', -, -, htr₂', htr₃', htr_bob, htr₄', -, -, htr₅',
    hms'_decomp, -, -, -, hm₃', -, -, hpre₀, hmid₁', hmid₂', hmid₃', hmid₄', hmid₅', hpost₅', -⟩ :=
    decomp81_full_real hfit hnb' hrf hc1 hc2 hc5 hmp'
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb₀ sh₀
  let m₁ := Move.encrypt r.alice (tr₁'.length + 8) cl₁' (tr₂'.length + 2) (some (e₁, c₁))
  let m₂ := Move.encrypt r.alice (tr₂'.length + 5) cl₂' (tr₃'.length + 2) (some (e₂, c₂))
  let m₃ := Move.bobStart b_bob a_bob kh_s regIdxA mh_s pqIdx_s spqrMsgIdx_s sh_bob
  let m₄ := Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄
  let m₅ := Move.encrypt r.alice (tr₄'.length + 8) cl₅' (tr₅'.length + 2) (some (e₅, c₅))
  have hmid₁_p : MovesFrom InvisibleNoEffect (m₀.next (runMoves pre₀ (setupTrace r)).1) mid₁' := by
    rw [← htr₁']; exact hmid₁'
  have hmid₂_p : MovesFrom InvisibleNoEffect
      (m₁.next (runMoves mid₁' (m₀.next (runMoves pre₀ (setupTrace r)).1)).1) mid₂' := by
    rw [← htr₁', ← htr₂']; exact hmid₂'
  have hmid₃_p : MovesFrom InvisibleNoEffect
      (m₂.next (runMoves mid₂' (m₁.next (runMoves mid₁' (m₀.next (runMoves pre₀ (setupTrace r)).1)).1)).1)
      mid₃' := by rw [← htr₁', ← htr₂', ← htr₃']; exact hmid₃'
  have hmid₄_p : MovesFrom InvisibleNoEffect
      (m₃.next (runMoves mid₃' (m₂.next (runMoves mid₂' (m₁.next (runMoves mid₁'
        (m₀.next (runMoves pre₀ (setupTrace r)).1)).1)).1)).1) mid₄' := by
    rw [← htr₁', ← htr₂', ← htr₃', ← htr_bob]; exact hmid₄'
  have hmid₅_p : MovesFrom InvisibleNoEffect
      (m₄.next (runMoves mid₄' (m₃.next (runMoves mid₃' (m₂.next (runMoves mid₂' (m₁.next
        (runMoves mid₁' (m₀.next (runMoves pre₀ (setupTrace r)).1)).1)).1)).1)).1) mid₅' := by
    rw [← htr₁', ← htr₂', ← htr₃', ← htr_bob, ← htr₄']; exact hmid₅'
  have hpost₅_p : MovesFrom InvisibleNoEffect
      (m₅.next (runMoves mid₅' (m₄.next (runMoves mid₄' (m₃.next (runMoves mid₃' (m₂.next
        (runMoves mid₂' (m₁.next (runMoves mid₁'
          (m₀.next (runMoves pre₀ (setupTrace r)).1)).1)).1)).1)).1)).1) post₅' := by
    rw [← htr₁', ← htr₂', ← htr₃', ← htr_bob, ← htr₄', ← htr₅']; exact hpost₅'
  obtain ⟨hb₁, hb₂, sh₁, sh₂, s₁', s₂', s₅', hm₀_eq, hm₁_eq, hm₂_eq, hm₄_eq, hm₅_eq,
    htr₁, htr₂, htr₃, htr₄, htr₅, hm₀, hm₁', hm₂', hm₄, hm₅'⟩ :=
    WsIdx1Prefix81Enum.decomp81_links_pin (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (m₄ := m₄)
      (m₅ := m₅) hms'_decomp hpre₀ hmid₁_p hmid₂_p hmid₃_p hmid₄_p hmid₅_p hpost₅_p
      (fun _ _ _ _ _ _ h => by dsimp only [m₃] at h; cases h)
      (fun _ _ _ _ _ h => by dsimp only [m₃] at h; cases h) hlinks
  dsimp only [m₀, m₁, m₂, m₃, m₄, m₅] at hm₀_eq hm₁_eq hm₂_eq hm₄_eq hm₅_eq
  dsimp only [m₀, m₁, m₂, m₃, m₄, m₅] at htr₂ htr₃ htr₄ htr₅ hm₀ hm₁' hm₂' hm₄ hm₅'
  have htr₁_eq : tr₁' = tr₁ := htr₁'.trans htr₁.symm
  rw [htr₁_eq] at htr₂' htr₃' htr₃ hmid₁' hmid₂' hm₁_eq hm₁' hms'_decomp
  have htr₂_eq : tr₂' = tr₂ := htr₂'.trans htr₂.symm
  rw [htr₂_eq] at htr₃' htr₃ htr_bob htr₄ hmid₂' hmid₃' hm₁_eq hm₁' hm₂_eq hm₂' hms'_decomp
  have htr₃_eq : tr₃' = tr₃ := htr₃'.trans htr₃.symm
  rw [htr₃_eq] at htr_bob htr₄ hmid₃' hm₂_eq hm₂' hms'_decomp; rw [← htr_bob] at htr₄
  have htr₄_eq : tr₄' = tr₄ := htr₄'.trans htr₄.symm
  rw [htr₄_eq] at htr₅' hmid₅' hpost₅' hm₅_eq hm₅' hms'_decomp
  have htr₅_eq : tr₅' = tr₅ := htr₅'.trans htr₅.symm
  rw [htr₅_eq] at hpost₅' hm₅_eq hm₅' hms'_decomp
  rw [hm₀_eq] at hmid₁' htr₂ hm₀; rw [hm₁_eq] at hmid₂' htr₃ hm₁'
  rw [hm₂_eq] at hmid₃' htr_bob hm₂'; rw [hm₄_eq] at hmid₅' htr₅ hm₄
  rw [hm₅_eq] at hpost₅' hm₅'
  exact ⟨pre₀, mid₁', mid₂', mid₃', mid₄', mid₅', post₅', hb₁, hb₂, sh₁, sh₂, s₁', s₂', s₅', m₃,
    tr_bob, b_bob, a_bob, kh_s, regIdxA, mh_s, pqIdx_s, spqrMsgIdx_s, sh_bob, w_bob_s, rfl,
    by dsimp only [m₃]; rw [← hm₀_eq, ← hm₁_eq, ← hm₂_eq, ← hm₄_eq, ← hm₅_eq]; exact hms'_decomp,
    htr₁, htr₂, htr₃, htr_bob, htr₄, htr₅, hpre₀, hmid₁', hmid₂', hmid₃', hmid₄', hmid₅', hpost₅',
    hm₀, hm₁', hm₂', hm₃', hm₄, hm₅'⟩

/-! ## 2. Prefix `KnownBaseKeyOn`, `StepReadsBobStartMismatch`, & `ReadCollisionCliClassical` -/

theorem not_readCollisionCliClassical_sub_take3_gen {interp : ExternInterpretation}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {evs : List CliEvent}
    (hsub : ∀ e ∈ evs, e ∈ ([.run ev0, .run ev1, .run ev2] : List CliEvent)) :
    ¬ ReadCollisionCliClassical interp r S g ss evs := by
  refine not_readCollisionCliClassical_of_no_recv fun ev' _ hev' ⟨_, hcmd'⟩ _ => ?_
  have hmem := hsub (.run ev') hev'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h <;> (injection h with h'; subst h'; cases hcmd')

theorem not_knownBaseKeyOn_take3_real {interp : ExternInterpretation}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {vis : List VisEntry} {p : PreKeyFields}
    (hwf : ProtocolSetupWF r)
    (hex : ExplainsClassical interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    ¬ KnownBaseKeyOn interp S g (runTrace r ss) p := by
  obtain ⟨τ, ms, hex_cli, _, _, htr, _⟩ :=
    xlate_inv_with_noBrk hwf
      (schedFits_prefix_cliEvents (evs₂ := [.run ev3, .run ev4, .run ev5, .run ev6]) rfl)
      hex (not_readCollisionCliClassical_sub_take3_gen fun _ h => h)
  have hnk := not_knownBaseKey_cli_8_real (p := p) hex_cli
  unfold KnownBaseKey at hnk; rwa [htr] at hnk

theorem not_bobStartMismatch_take3_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss₁ : List Step} {vis₁ : List VisEntry}
    {tr_ss : ExecTrace} {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pq : Nat} {spqr : UInt32}
    {input : HwBytes}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hex₁ : ExplainsClassical interp r S g ss₁ vis₁ [.run ev0, .run ev1, .run ev2])
    (htr_ss : runTrace r ss₁ = tr_ss)
    (w_bob : CompSetupSecrecy.BobStartOk tr_ss b a kh regA mh pq spqr) :
    ¬ StepReadsBobStartMismatch interp r S g tr_ss input mh := by
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  have hNe : r.alice ≠ r.bob := hwf.1
  obtain ⟨τ, ms, hex_cli, _, hnb, htr, _⟩ :=
    xlate_inv_with_noBrk hwf
      (schedFits_prefix_cliEvents (evs₂ := [.run ev3, .run ev4, .run ev5, .run ev6]) rfl)
      hex₁ (not_readCollisionCliClassical_sub_take3_gen fun _ h => h)
  obtain ⟨b1, b2, hc1, hc2, rfl⟩ := explainsCli_take8_cut_real hfit hex_cli
  obtain ⟨p40_c, hp40_c⟩ : ∃ p, parsePreKeyWire WsIdx1CensusDefs.wire3Idx1Bytes = some p := by
    rw [WsIdx1Decomp40.census_wire3_eq]; exact wireAt40_parses
  obtain ⟨ms', tr₁, tr₂, tr₃, cl₁, cl₂, hex', hsw, w40⟩ :=
    split40_real hfit hnb hc1 hc2 ⟨hex_cli.2.1, hex_cli.2.2.1.1⟩ hp40_c
  obtain ⟨htr_ms', _⟩ := encrypt2_swap_props (r := r)
    (by obtain ⟨P₁, mid₂, post, me, s₁, pq₁, s₂, pq₂, w₁, w₂, w₁', w₂', h1, h2⟩ := hsw
        exact ⟨P₁, mid₂, post, me, s₁, cl₁, pq₁, s₂, cl₂, pq₂, w₁, w₂, w₁', w₂', h1, h2⟩)
  have htr' : runTraceMoves r ms' = tr_ss := htr_ms'.trans (htr.trans htr_ss)
  have hnb' : CompSetupSecrecy.NoBrk r ms' := CompSetupSecrecy.noBrk_of_eq htr_ms' hnb
  have hmp' := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex'.1
  have hnoleak' : ∀ ve ∈ runVis r ms', ve.kind ≠ .leak :=
    no_leak_of_forall2 hmp'.2.2 (split40_no_leak_local hc1 hc2)
  subst htr'
  obtain ⟨_, _, _, _, _, _, _, _, _, hAlice, _⟩ :=
    w_bob.aliceMatch_and_ek_dhPk_of_no_leak hNe hmp'.2.1.2.1 hmp'.2.1.2.2.1.1 hnoleak' hnb'
  obtain ⟨pre₀, mid₁, mid₂', post', hb₁, sh₁, s₁', s₂', hms'_decomp,
    htr₁, htr₂, htr₃, hpre₀, hmid₁, hmid₂', hpost', hm₀, hm₁', hm₂'⟩ :=
    decomp40_of_mp_links_gen hc1 hc2 hmp' w40.links
  have htr_pin : runTraceMoves r ms' = (runMoves post' ((Move.encrypt r.alice s₂' cl₂
      (tr₃.length + 2) (some (tr₁.length + 3, tr₁.length + 4))).next tr₃)).1 := by
    rw [hms'_decomp, WsIdx1Prefix40Enum.runTrace_split40 htr₁ htr₂ htr₃]
  have hAlice' := (congrArg (DY.Trace.EventLoggedAt _ _) htr_pin).mp hAlice
  obtain ⟨_, _, _, _, _, _, _, _, _, hct_eq, _⟩ :=
    WsIdx1Prefix81Enum.aliceDone_tr_bob_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁)
      hm₁' htr₃ hmid₂' hm₂' rfl hpost' hAlice'
  have hget_ct : (runTraceMoves r ms').getMessageSentAt mh.ct =
      some (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none).ct := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?,
        w_bob.hct, hct_eq]
  exact not_stepReadsBobStartMismatch_of_pin hfit hmp'.1 w40.hent₁ hget_ct

theorem not_readCollisionCliClassical_take5_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hex : ExplainsClassical interp r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]) :
    ¬ ReadCollisionCliClassical interp r S g ss [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] := by
  refine not_readCollisionCliClassical_of_real_recv hex fun evs₁ ev evs₂ _ _ hevs hcmd _ => ?_
  rcases evs₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, evs₁⟩⟩⟩⟩⟩ <;> simp at hevs
  · obtain ⟨rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hevs; obtain ⟨p40, hp40⟩ := wireAt40_parses
    exact ⟨⟨p40, hp40, fun _ _ hex₁ => not_knownBaseKeyOn_take3_real hfit.1.1.1 hex₁⟩,
           fun _ _ _ _ _ _ _ _ _ _ hex₁ htr_ss w_bob =>
             not_bobStartMismatch_take3_real hfit hex₁ htr_ss w_bob⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hevs; cases hcmd

theorem not_readCollisionCliClassical_take6_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hex : ExplainsClassical interp r S g ss vis
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5]) :
    ¬ ReadCollisionCliClassical interp r S g ss
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5] := by
  refine not_readCollisionCliClassical_of_real_recv hex fun evs₁ ev evs₂ _ _ hevs hcmd _ => ?_
  rcases evs₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, evs₁⟩⟩⟩⟩⟩⟩ <;> simp at hevs
  · obtain ⟨rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hevs; obtain ⟨p40, hp40⟩ := wireAt40_parses
    exact ⟨⟨p40, hp40, fun _ _ hex₁ => not_knownBaseKeyOn_take3_real hfit.1.1.1 hex₁⟩,
           fun _ _ _ _ _ _ _ _ _ _ hex₁ htr_ss w_bob =>
             not_bobStartMismatch_take3_real hfit hex₁ htr_ss w_bob⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := hevs; cases hcmd
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := hevs; cases hcmd

theorem not_knownBaseKeyOn_take6_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {vis : List VisEntry} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hp : parsePreKeyWire (wireAt 81) = some p)
    (hex : ExplainsClassical interp r S g ss vis
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5]) :
    ¬ KnownBaseKeyOn interp S g (runTrace r ss) p := by
  obtain ⟨τ, ms, hex_cli, _, _, htr, _⟩ :=
    xlate_inv_with_noBrk hfit.1.1.1
      (schedFits_prefix_cliEvents (evs₂ := [.run ev6]) rfl)
      hex (not_readCollisionCliClassical_take6_real hfit hex)
  have hnk := not_knownBaseKey_cli_16_real hp hex_cli
  unfold KnownBaseKey at hnk; rwa [htr] at hnk

theorem not_bobStartMismatch_take6_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss₁ : List Step} {vis₁ : List VisEntry}
    {tr_ss : ExecTrace} {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pq : Nat} {spqr : UInt32}
    {input : HwBytes}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hex₁ : ExplainsClassical interp r S g ss₁ vis₁
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5])
    (htr_ss : runTrace r ss₁ = tr_ss)
    (w_bob : CompSetupSecrecy.BobStartOk tr_ss b a kh regA mh pq spqr) :
    ¬ StepReadsBobStartMismatch interp r S g tr_ss input mh := by
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  have hNe : r.alice ≠ r.bob := hwf.1
  obtain ⟨τ, ms, hex_cli, _, hnb, htr, _⟩ :=
    xlate_inv_with_noBrk hwf
      (schedFits_prefix_cliEvents (evs₂ := [.run ev6]) rfl)
      hex₁ (not_readCollisionCliClassical_take6_real hfit hex₁)
  obtain ⟨b1, b2, b5, hc1, hc2, hc5, rfl⟩ := explainsCli_take16_cut_real hfit hex_cli
  obtain ⟨p81_c, hp81_c⟩ : ∃ p, parsePreKeyWire WsIdx1CensusDefs.wire6Idx1Bytes = some p := by
    rw [WsIdx1Decomp81Aux.census_wire6_eq]; exact wireAt81_parses
  obtain ⟨ms', tr₁, tr₂, tr₃, tr_bob_s, tr₄, tr₅, cl₁, cl₂, cl₅, spqrMsgIdx₂, spqr₂',
    hex', hsw, w81⟩ :=
    split81_real hfit hnb hc1 hc2 hc5 ⟨hex_cli.2.1, hex_cli.2.2.1.1⟩ hp81_c
  obtain ⟨htr_ms', _⟩ := encrypt3_swap_props (r := r)
    (by obtain ⟨P₁, mid₂, P₂, post₅, me, s₁, pq₁, s₂, pq₂, s₅, pq₅, w₁, w₂, w₅, w₁', w₂', w₅', h1, h2⟩ := hsw
        exact ⟨P₁, mid₂, P₂, post₅, me, s₁, cl₁, pq₁, s₂, cl₂, pq₂, s₅, cl₅, pq₅, w₁, w₂, w₅, w₁', w₂', w₅', h1, h2⟩)
  have htr' : runTraceMoves r ms' = tr_ss := htr_ms'.trans (htr.trans htr_ss)
  have hnb' : CompSetupSecrecy.NoBrk r ms' := CompSetupSecrecy.noBrk_of_eq htr_ms' hnb
  have hmp' := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex'.1
  have hnoleak' : ∀ ve ∈ runVis r ms', ve.kind ≠ .leak :=
    no_leak_of_forall2 hmp'.2.2 (WsIdx1Decomp81Core.split81_no_leak hc1 hc2 hc5)
  subst htr'
  obtain ⟨_, _, _, _, _, _, _, _, _, hAlice, _⟩ :=
    w_bob.aliceMatch_and_ek_dhPk_of_no_leak hNe hmp'.2.1.2.1 hmp'.2.1.2.2.1.1 hnoleak' hnb'
  obtain ⟨pre₀, mid₁', mid₂', mid₃', mid₄', mid₅', post₅', hb₁, hb₂, sh₁, sh₂, s₁', s₂', s₅', m₃,
    tr_bob', _, _, _, _, _, _, _, _, _, hm₃_def, hms'_pin, htr₁, htr₂, htr₃, htr_bob', htr₄, htr₅,
    hpre₀, hmid₁', hmid₂', hmid₃', hmid₄', hmid₅', hpost₅', hm₀, hm₁', hm₂', hm₃', hm₄, hm₅'⟩ :=
    decomp81_pin_real hfit hnb' hex'.1.2.2.1 hc1 hc2 hc5 hmp' w81.links
  subst hm₃_def
  have htr_pin : runTraceMoves r ms' = (runMoves post₅' ((Move.encrypt r.alice s₅' cl₅
      (tr₅.length + 2) (some (tr₄.length + 3, tr₄.length + 4))).next tr₅)).1 := by
    rw [hms'_pin, WsIdx1Prefix81Enum.runTrace_split81 htr₁ htr₂ htr₃ htr_bob' htr₄ htr₅]
  have hAlice' := (congrArg (DY.Trace.EventLoggedAt _ _) htr_pin).mp hAlice
  have hpin := aliceDone_split81_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁') hm₁' htr₃ hmid₂'
    hm₂' htr_bob' hmid₃' hm₃' htr₄ hmid₄' hm₄ htr₅ hmid₅' hm₅' hpost₅' hAlice'
  rcases hpin with ⟨_, hct_eq⟩ | ⟨_, hct_eq⟩
  · have hget_ct : (runTraceMoves r ms').getMessageSentAt mh.ct =
        some (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none).ct := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?,
          w_bob.hct, hct_eq]
    exact not_stepReadsBobStartMismatch_of_pin hfit hmp'.1 w81.hent₁ hget_ct
  · have hget_ct : (runTraceMoves r ms').getMessageSentAt mh.ct =
        some (CompPrefixInvAlice.iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none).ct := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?,
          w_bob.hct, hct_eq]
    exact not_stepReadsBobStartMismatch_of_pin_row2 hfit hmp'.1 w81.hent₂ hget_ct

/-! ## 3. Real-SPQR `noBscCliAt_{8,16}_sub_real` & `spec_half_real_spqr` -/

private theorem mem_prefixTerms_of_mem_send_filter {r : Records} {tr : ExecTrace}
    {vis : List VisEntry} {u : DY.Bytes}
    (h : u ∈ (vis.filter (·.kind == .send)).flatMap (·.terms)) :
    u ∈ prefixTerms r tr vis :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem noBscCliAt_8_sub_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {p : PreKeyFields} {τ : List MachineEvent} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex : ExplainsClassical interp r S g ss vis [.run ev0, .run ev1, .run ev2])
    (hp : parsePreKeyWire (wireAt 40) = some p)
    (hex_cli : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 8) τ g ms)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (htr : runTraceMoves r ms = runTrace r ss)
    (hsalts : honestSalts r ms = honestSaltsOf r ss)
    (hpre : prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    ∃ (ms' : List Move) (x : PreKeyRep),
      runTraceMoves r ms' = runTrace r ss ∧ honestSalts r ms' = honestSaltsOf r ss ∧
      (∀ u ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
        u ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms')) ∧
      plaintextTerms (runVis r ms') = plaintextTerms vis ∧
      x ∈ preKeyRepresentations interp r S g ms' (wireAt 40) ∧
      ¬ BobStartCollision interp r S g ms' p x := by
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  obtain ⟨b1, b2, hc1, hc2, rfl⟩ := explainsCli_take8_cut_real hfit hex_cli
  have hp_c : parsePreKeyWire WsIdx1CensusDefs.wire3Idx1Bytes = some p := by
    rwa [WsIdx1Decomp40.census_wire3_eq]
  obtain ⟨ms', tr₁, tr₂, tr₃, cl₁, cl₂, hex', hsw, w40⟩ :=
    split40_real hfit hnb hc1 hc2 ⟨hex_cli.2.1, hex_cli.2.2.1.1⟩ hp_c
  obtain ⟨htr_ms', hsalts_ms', hpt_ms', hrel⟩ := encrypt2_swap_props (r := r)
    (by obtain ⟨P₁, mid₂, post, me, s₁, pq₁, s₂, pq₂, w₁, w₂, w₁', w₂', h1, h2⟩ := hsw
        exact ⟨P₁, mid₂, post, me, s₁, cl₁, pq₁, s₂, cl₂, pq₂, w₁, w₂, w₁', w₂', h1, h2⟩)
  have htr' : runTraceMoves r ms' = runTrace r ss := htr_ms'.trans htr
  have hx : WsIdx1CensusDefs.x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂ ∈
      preKeyRepresentations interp r S g ms' (wireAt 40) := by
    rw [← WsIdx1Decomp40.census_wire3_eq]; exact w40.rep
  have hmp' := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex'.1
  refine ⟨ms', _, htr', hsalts_ms'.trans hsalts, ?_, hpt_ms'.trans hpt, hx,
    noBsc_x40_real hfit hSpqr hmp'.1 hmp'.2.1.2.2.1.1 hmp'.2.1.2.1 hp w40⟩
  obtain ⟨pre₀, mid₁, mid₂', post', hb₁, sh₁, s₁', s₂', hms'_decomp,
    htr₁, htr₂, htr₃, hpre₀, hmid₁, hmid₂', hpost', hm₀, hm₁', hm₂'⟩ :=
    decomp40_of_mp_links_gen hc1 hc2 hmp' w40.links
  let o₁ := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁ := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o₁
  let stA₁' := CompPrefixInvEnc.encSt tr₂ stA₁ cl₁
  have hvis_ms' : (runVis r ms').filter (·.kind == .send) =
      [⟨.send, received tr₂ [tr₁.length + 3, tr₁.length + 4] ++
          [CompPrefixInvEnc.encOut tr₂ stA₁ cl₁ (tr₂.length + 2)], .preKeySend, none⟩,
       ⟨.send, received tr₃ [tr₁.length + 3, tr₁.length + 4] ++
          [CompPrefixInvEnc.encOut tr₃ stA₁' cl₂ (tr₃.length + 2)], .preKeySend, none⟩] := by
    rw [hms'_decomp, WsIdx1Prefix40Enum.runVis_split40 hNe htr₁ htr₂ htr₃ hpre₀ hmid₁ hmid₂' hpost',
        List.filter_append, List.filter_append, filter_send_aliceStart_nil,
        filter_send_encrypt_encNextTr hm₁', filter_send_encrypt_encNextTr hm₂']; rfl
  obtain ⟨tr_s₁, idx₁, ek₁, ct₁, m₁, tr_s₂, idx₂, ek₂, ct₂, m₂,
    hle₁, hppk₁, hle₂, hppk₂, hvis_send⟩ :=
    matchesEventsClassical_take8_sendTerms_gen hex.2.2.2
  obtain ⟨rfl, rfl⟩ := forall₂_sendSwapRel_two_eq (hvis_ms' ▸ hrel)
    ((sendTerms_eq_of_prefixTerms_eq hpre hpt).trans hvis_send)
  have htr_ms' : runTrace r ss = (runMoves post' ((Move.encrypt r.alice s₂' cl₂ (tr₃.length + 2)
      (some (tr₁.length + 3, tr₁.length + 4))).next tr₃)).1 := by
    rw [← htr', hms'_decomp, WsIdx1Prefix40Enum.runTrace_split40 htr₁ htr₂ htr₃]
  obtain ⟨_, _, _, _, _, _, _, _, _, hEv₁⟩ :=
    exists_aliceDone_of_pendingPreKey_local (htr_ms' ▸ hle₁) hppk₁
  obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩ :=
    WsIdx1Prefix81Enum.aliceDone_tr_bob_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁)
      hm₁' htr₃ hmid₂' hm₂' rfl hpost' hEv₁
  obtain ⟨_, _, _, _, _, _, _, _, _, hEv₂⟩ :=
    exists_aliceDone_of_pendingPreKey_local (htr_ms' ▸ hle₂) hppk₂
  obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩ :=
    WsIdx1Prefix81Enum.aliceDone_tr_bob_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁)
      hm₁' htr₃ hmid₂' hm₂' rfl hpost' hEv₂
  obtain ⟨hek_mem, hct_mem⟩ := ek_ct_mem_prefixTerms_of_links40Own w40.links
  have hm₁_mem : CompPrefixInvEnc.encOut tr₂ stA₁ cl₁ (tr₂.length + 2) ∈
      prefixTerms r (runTraceMoves r ms') (runVis r ms') :=
    mem_prefixTerms_of_mem_send_filter (by rw [hvis_ms']; simp)
  have hm₂_mem : CompPrefixInvEnc.encOut tr₃ stA₁' cl₂ (tr₃.length + 2) ∈
      prefixTerms r (runTraceMoves r ms') (runVis r ms') :=
    mem_prefixTerms_of_mem_send_filter (by rw [hvis_ms']; simp)
  intro u hu; rw [hvis_send] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem noBscCliAt_16_sub_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {p : PreKeyFields} {τ : List MachineEvent} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex : ExplainsClassical interp r S g ss vis
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5])
    (hp : parsePreKeyWire (wireAt 81) = some p)
    (hex_cli : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 16) τ g ms)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (htr : runTraceMoves r ms = runTrace r ss)
    (hsalts : honestSalts r ms = honestSaltsOf r ss)
    (hpre : prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    ∃ (ms' : List Move) (x : PreKeyRep),
      runTraceMoves r ms' = runTrace r ss ∧ honestSalts r ms' = honestSaltsOf r ss ∧
      (∀ u ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
        u ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms')) ∧
      plaintextTerms (runVis r ms') = plaintextTerms vis ∧
      x ∈ preKeyRepresentations interp r S g ms' (wireAt 81) ∧
      ¬ BobStartCollision interp r S g ms' p x := by
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  obtain ⟨b1, b2, b5, hc1, hc2, hc5, rfl⟩ := explainsCli_take16_cut_real hfit hex_cli
  have hp_c : parsePreKeyWire WsIdx1CensusDefs.wire6Idx1Bytes = some p := by
    rwa [WsIdx1Decomp81Aux.census_wire6_eq]
  obtain ⟨ms', tr₁, tr₂, tr₃, tr_bob_s, tr₄, tr₅, cl₁, cl₂, cl₅, spqrMsgIdx₂, spqr₂',
    hex', hsw, w81⟩ :=
    split81_real hfit hnb hc1 hc2 hc5 ⟨hex_cli.2.1, hex_cli.2.2.1.1⟩ hp_c
  obtain ⟨htr_ms', hsalts_ms', hpt_ms', hrel⟩ := encrypt3_swap_props (r := r)
    (by obtain ⟨P₁, mid₂, P₂, post₅, me, s₁, pq₁, s₂, pq₂, s₅, pq₅, w₁, w₂, w₅, w₁', w₂', w₅', h1, h2⟩ := hsw
        exact ⟨P₁, mid₂, P₂, post₅, me, s₁, cl₁, pq₁, s₂, cl₂, pq₂, s₅, cl₅, pq₅, w₁, w₂, w₅, w₁', w₂', w₅', h1, h2⟩)
  have htr' : runTraceMoves r ms' = runTrace r ss := htr_ms'.trans htr
  have hx : WsIdx1CensusDefs.x81Idx1 r tr₁ tr₂ tr₄ cl₁ ∈
      preKeyRepresentations interp r S g ms' (wireAt 81) := by
    rw [← WsIdx1Decomp81Aux.census_wire6_eq]; exact w81.rep
  have hnb' : CompSetupSecrecy.NoBrk r ms' := CompSetupSecrecy.noBrk_of_eq htr_ms' hnb
  have hmp' := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex'.1
  refine ⟨ms', _, htr', hsalts_ms'.trans hsalts, ?_, hpt_ms'.trans hpt, hx,
    noBsc_x81_real hfit hSpqr hmp'.1 hmp'.2.1.2.2.1.1 hmp'.2.1.2.1 hp w81⟩
  obtain ⟨pre₀, mid₁', mid₂', mid₃', mid₄', mid₅', post₅', hb₁, hb₂, sh₁, sh₂, s₁', s₂', s₅', m₃,
    tr_bob, _, _, _, _, _, _, _, _, _, hm₃_def, hms'_pin, htr₁, htr₂, htr₃, htr_bob, htr₄, htr₅,
    hpre₀, hmid₁', hmid₂', hmid₃', hmid₄', hmid₅', hpost₅', hm₀, hm₁', hm₂', hm₃', hm₄, hm₅'⟩ :=
    decomp81_pin_real hfit hnb' hex'.1.2.2.1 hc1 hc2 hc5 hmp' w81.links
  subst hm₃_def
  let o₁ := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁ := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o₁
  let stA₁' := CompPrefixInvEnc.encSt tr₂ stA₁ cl₁
  let o₂ := CompPrefixInvAlice.iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₂ := CompPrefixInvAlice.iniAliceStartState tr₄ r.bob o₂
  have hvis_ms' : (runVis r ms').filter (·.kind == .send) =
      [⟨.send, received tr₂ [tr₁.length + 3, tr₁.length + 4] ++
          [CompPrefixInvEnc.encOut tr₂ stA₁ cl₁ (tr₂.length + 2)], .preKeySend, none⟩,
       ⟨.send, received tr₃ [tr₁.length + 3, tr₁.length + 4] ++
          [CompPrefixInvEnc.encOut tr₃ stA₁' cl₂ (tr₃.length + 2)], .preKeySend, none⟩,
       ⟨.send, received tr₅ [tr₄.length + 3, tr₄.length + 4] ++
          [CompPrefixInvEnc.encOut tr₅ stA₂ cl₅ (tr₅.length + 2)], .preKeySend, none⟩] := by
    rw [hms'_pin, WsIdx1Prefix81Enum.runVis_split81 hNe htr₁ htr₂ htr₃ htr_bob htr₄ htr₅
          hpre₀ hmid₁' hmid₂' hmid₃' hmid₄' hmid₅' hpost₅']
    simp only [List.filter_append, filter_send_aliceStart_nil, filter_send_bobStart_nil,
      filter_send_encrypt_encNextTr hm₁', filter_send_encrypt_encNextTr hm₂',
      filter_send_encrypt_encNextTr hm₅']; rfl
  obtain ⟨tr_s₁, idx₁, ek₁, ct₁, m₁_out, tr_s₂, idx₂, ek₂, ct₂, m₂_out, tr_s₅, idx₅, ek₅, ct₅, m₅_out,
    hle₁, hppk₁, hle₂, hppk₂, hle₅, hppk₅, hvis_send⟩ :=
    matchesEventsClassical_take16_sendTerms_gen hex.2.2.2
  obtain ⟨rfl, rfl, rfl⟩ := forall₂_sendSwapRel_three_eq (hvis_ms' ▸ hrel)
    ((sendTerms_eq_of_prefixTerms_eq hpre hpt).trans hvis_send)
  have htr_ss : runTrace r ss = (runMoves post₅' ((Move.encrypt r.alice s₅' cl₅ (tr₅.length + 2)
      (some (tr₄.length + 3, tr₄.length + 4))).next tr₅)).1 := by
    rw [← htr', hms'_pin, WsIdx1Prefix81Enum.runTrace_split81 htr₁ htr₂ htr₃ htr_bob htr₄ htr₅]
  obtain ⟨_, _, _, _, _, _, _, _, _, hEv₁⟩ :=
    exists_aliceDone_of_pendingPreKey_local (htr_ss ▸ hle₁) hppk₁
  have hpin₁ := aliceDone_split81_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁') hm₁' htr₃ hmid₂'
    hm₂' htr_bob hmid₃' hm₃' htr₄ hmid₄' hm₄ htr₅ hmid₅' hm₅' hpost₅' hEv₁
  obtain ⟨_, _, _, _, _, _, _, _, _, hEv₂⟩ :=
    exists_aliceDone_of_pendingPreKey_local (htr_ss ▸ hle₂) hppk₂
  have hpin₂ := aliceDone_split81_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁') hm₁' htr₃ hmid₂'
    hm₂' htr_bob hmid₃' hm₃' htr₄ hmid₄' hm₄ htr₅ hmid₅' hm₅' hpost₅' hEv₂
  obtain ⟨_, _, _, _, _, _, _, _, _, hEv₅⟩ :=
    exists_aliceDone_of_pendingPreKey_local (htr_ss ▸ hle₅) hppk₅
  have hpin₅ := aliceDone_split81_pin hNe htr₁ hpre₀ (hm₀ ▸ htr₂) (hm₀ ▸ hmid₁') hm₁' htr₃ hmid₂'
    hm₂' htr_bob hmid₃' hm₃' htr₄ hmid₄' hm₄ htr₅ hmid₅' hm₅' hpost₅' hEv₅
  obtain ⟨hek₁_mem, hct₁_mem, hek₂_mem, hct₂_mem⟩ := ek_ct_mem_prefixTerms_of_links81Own w81.links
  have hm₁_mem : CompPrefixInvEnc.encOut tr₂ stA₁ cl₁ (tr₂.length + 2) ∈
      prefixTerms r (runTraceMoves r ms') (runVis r ms') :=
    mem_prefixTerms_of_mem_send_filter (by rw [hvis_ms']; simp)
  have hm₂_mem : CompPrefixInvEnc.encOut tr₃ stA₁' cl₂ (tr₃.length + 2) ∈
      prefixTerms r (runTraceMoves r ms') (runVis r ms') :=
    mem_prefixTerms_of_mem_send_filter (by rw [hvis_ms']; simp)
  have hm₅_mem : CompPrefixInvEnc.encOut tr₅ stA₂ cl₅ (tr₅.length + 2) ∈
      prefixTerms r (runTraceMoves r ms') (runVis r ms') :=
    mem_prefixTerms_of_mem_send_filter (by rw [hvis_ms']; simp)
  intro u hu; rw [hvis_send] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hpin₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  · rcases hpin₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  · exact hm₁_mem
  · rcases hpin₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  · rcases hpin₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  · exact hm₂_mem
  · rcases hpin₅ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  · rcases hpin₅ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  · exact hm₅_mem

theorem spec_half_real_spqr :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup)
      Witnesses.Cheval26WeakStateIdx1Cli.trace := by
  rintro ⟨interp, W⟩ (r : Records) hfit
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  refine ⟨hwf, fun (S : Sem) hSpqr hdisj => ?_⟩
  change (∃ g ss vis, Explains interp r S g ss vis Witnesses.Cheval26WeakStateIdx1Cli.trace) ∨
    CollisionAfterExplainedPrefix interp r S Witnesses.Cheval26WeakStateIdx1Cli.trace at hdisj
  rw [← cliEvents_eq] at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · have hex_cl := explainsClassical_of hex cliEvents_breakFree
    have hnrc : ¬ ReadCollisionCliClassical interp r S g ss cliEvents := by
      refine not_readCollisionCliClassical_of_real_recv hex_cl fun evs₁ ev evs₂ _ _ hevs hcmd _ => ?_
      rcases list_eq_seven_splits hevs with
        ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ |
        ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ <;> injection hev with hev' <;> subst hev'
      · cases hcmd
      · cases hcmd
      · cases hcmd
      · obtain ⟨p40, hp40⟩ := wireAt40_parses
        exact ⟨⟨p40, hp40, fun _ _ hex₁ => not_knownBaseKeyOn_take3_real hwf hex₁⟩,
               fun _ _ _ _ _ _ _ _ _ _ hex₁ htr_ss w_bob =>
                 not_bobStartMismatch_take3_real hfit hex₁ htr_ss w_bob⟩
      · cases hcmd
      · cases hcmd
      · obtain ⟨p81, hp81⟩ := wireAt81_parses
        exact ⟨⟨p81, hp81, fun _ _ hex₁ => not_knownBaseKeyOn_take6_real hfit hp81 hex₁⟩,
               fun _ _ _ _ _ _ _ _ _ _ hex₁ htr_ss w_bob =>
                 not_bobStartMismatch_take6_real hfit hex₁ htr_ss w_bob⟩
    obtain ⟨τ, ms, hex_cli, _, hnb, _⟩ := xlate_inv_with_noBrk hwf schedFits_cliEvents hex_cl hnrc
    exact no_coinSplit_matchedPrefix_real hnb hex_cli.1 hex_cli.2.1
  · refine not_collisionAfterExplainedPrefix_of_splits cliEvents_breakFree ?_ hcol
    intro evs₁ ev evs₂ g ss vis hevs hex
    rcases list_eq_seven_splits hevs with
      ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ |
      ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ <;> injection hev with hev' <;> subst hev'
    · exact not_nextEventCollidesClassical_init rfl
    · refine not_nextEventCollidesClassical_send hwf
        (schedFits_prefix_cliEvents
          (evs₂ := [.run ev1, .run ev2, .run ev3, .run ev4, .run ev5, .run ev6]) rfl)
        hex (not_readCollisionCliClassical_sub_take3_gen fun _ h => by simp at h ⊢; tauto) rfl
        fun τ ms hex_cli _ hnb hbme hmcol => not_pt_cli_2_self_real hfit hnb hex_cli
          ⟨rfl, by simpa [BytesMatchEntry, ptEntryAt, ptEntryOfNextEncrypt, ev1, eventBytes] using hbme⟩
          hmcol
    · refine not_nextEventCollidesClassical_send hwf
        (schedFits_prefix_cliEvents
          (evs₂ := [.run ev2, .run ev3, .run ev4, .run ev5, .run ev6]) rfl)
        hex (not_readCollisionCliClassical_sub_take3_gen fun _ h => by simp at h ⊢; tauto) rfl
        fun τ ms hex_cli _ hnb hbme hmcol => not_pt_cli_5_self_real hfit hnb hex_cli
          ⟨rfl, by simpa [BytesMatchEntry, ptEntryAt, ptEntryOfNextEncrypt, ev2, eventBytes] using hbme⟩
          hmcol
    · obtain ⟨p40, hp40⟩ := wireAt40_parses; rcases hmsg : wireAt 40 with _ | ⟨tag, body⟩
      · rw [hmsg] at hp40; cases hp40
      · have htag : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :=
          fun h => wireAt_40_head_ne_whisper (by rw [hmsg, h]; rfl)
        refine not_nextEventCollidesClassical_recv_preKey_sub_real hwf
          (schedFits_prefix_cliEvents (evs₂ := [.run ev3, .run ev4, .run ev5, .run ev6]) rfl)
          hex (not_readCollisionCliClassical_sub_take3_gen fun _ h => h)
          rfl hmsg htag (hmsg ▸ hp40) (not_knownBaseKeyOn_take3_real hwf hex)
          fun τ ms hex_cli _ hnb htr hsalts hpre hpt => ?_
        simpa [hmsg] using noBscCliAt_8_sub_real hfit hSpqr hex hp40 hex_cli hnb htr hsalts hpre hpt
    · exact not_nextEventCollidesClassical_init rfl
    · refine not_nextEventCollidesClassical_send hwf
        (schedFits_prefix_cliEvents (evs₂ := [.run ev5, .run ev6]) rfl)
        hex (not_readCollisionCliClassical_take5_real hfit hex) rfl
        fun τ ms hex_cli _ hnb hbme hmcol => not_pt_cli_13_self_real hfit hnb hex_cli
          ⟨rfl, by simpa [BytesMatchEntry, ptEntryAt, ptEntryOfNextEncrypt, ev5, eventBytes] using hbme⟩
          hmcol
    · obtain ⟨p81, hp81⟩ := wireAt81_parses; rcases hmsg : wireAt 81 with _ | ⟨tag, body⟩
      · rw [hmsg] at hp81; cases hp81
      · have htag : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :=
          fun h => wireAt_81_head_ne_whisper (by rw [hmsg, h]; rfl)
        refine not_nextEventCollidesClassical_recv_preKey_sub_real hwf
          (schedFits_prefix_cliEvents (evs₂ := [.run ev6]) rfl)
          hex (not_readCollisionCliClassical_take6_real hfit hex)
          rfl hmsg htag (hmsg ▸ hp81) (not_knownBaseKeyOn_take6_real hfit hp81 hex)
          fun τ ms hex_cli _ hnb htr hsalts hpre hpt => ?_
        simpa [hmsg] using noBscCliAt_16_sub_real hfit hSpqr hex hp81 hex_cli hnb htr hsalts hpre hpt

theorem cliSetupMatchesRealPinned_satisfiable_ws1 :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup iw r :=
  cliSetupMatchesRealPinned_satisfiable Witnesses.Cheval26WeakStateIdx1Cli.setup
    (by decide +kernel)

theorem coinsFresh_real_cheval26WeakStateIdx1Cli :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup iw r →
      CoinsFresh r Witnesses.Cheval26WeakStateIdx1Cli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc
