/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs

/-!
# CLI Model Refinement Trace Assembly

Provides the parametric initial clean-explanation witness (`init_wM`), guarded CLI call
dispatcher (`uaSlot_dispatch`), and whole-trace induction (`uaTracesB_refines`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.Assembly

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (CliEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (Inputs)
open Symbolic.Swarm.CREF (compSemOf TR.setupRandoms_length TR.setupTrace_reachable)
open Symbolic.Swarm.CREF.Cli (interpOfParams)
open Symbolic.Swarm.Coinsplit.Lift (InitClearLeakSpec)
open Symbolic.Swarm.CREF.CliPure (clearSession_leakRecords cliInit_leakRecords_eq_none)
open Symbolic.Proofs.Swarm.UA.Defs
  (UAMode AliceRecordPendingInSession UAInvB UASlotPost UASlotPostM UALeakSpecB UAEnvSpecB
   UASlotInitSpec UASlotInitSpecM UASlotSendSpec UASlotSendSpecM UASlotRecvWSpec UASlotRecvWSpecM
   UASlotRpkNOSpec UASlotRpkNOSpecM UASlotRpkPromSpec UASlotRpkPromSpecM UAInitWSpecM SchedFits
   callsOf)
open Symbolic.Proofs.Swarm.UA.Base
  (callsOf_append callsOf_leaks schedFits_of_append schedFits_exists runRejected_none)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs
  (explainsM_iff readCollisionCliM_iff matchesEventsAtM_nil collisionAtCliM_append
   explainsM_snoc_rejected)

/-- The empty CLI event list has a clean explanation in any mode `m`. -/
theorem init_wM (m : UAMode) : UAInitWSpecM m := by
  intro interp' r S hwf hS
  let g₀ : Ghost := ⟨r.fresh, fun _ => []⟩
  refine ⟨g₀, [], [], (explainsM_iff (m := m)).mpr
    ⟨hS g₀ (fun _ _ => rfl), ?_, ?_, matchesEventsAtM_nil (fun _ h => nomatch h)⟩, ?_⟩
  · exact ⟨(fun _ hv => nomatch hv), fun _ => Or.inl rfl, fun _ hv => nomatch hv⟩
  · refine ⟨TR.setupRandoms_length r hwf.1, TR.setupTrace_reachable r, trivial, ?_⟩
    intro i _ _ _ _ _ _ _ hi; simp at hi
  · intro hrc
    obtain ⟨_, _, _, _, _, _, _, _, heq, -⟩ := (readCollisionCliM_iff (m := m)).mp hrc
    simp at heq

private theorem uaSlot_dispatchM {m : UAMode}
    (hSlotInit : UASlotInitSpecM m) (hSlotSend : UASlotSendSpecM m)
    (hSlotRecvW : UASlotRecvWSpecM m) (hSlotRpkNO : UASlotRpkNOSpecM m)
    (hSlotRpkProm : UASlotRpkPromSpecM m)
    (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hr : ProtocolSetupWF r) {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted : List HwBytes} {evs_pre : List CliEvent}
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hnext : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hRel : PqModelRel interp P i (some (.exited code out files))) :
    UASlotPostM m interp P r t t_clean c code out files accepted evs_pre := by
  obtain ⟨hcoins, hsb, hfb, hbca, hguard⟩ := hnext
  cases hm : c.cmd with
  | keygen _ _ => rw [hm] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hm] at hcoins hguard
    obtain ⟨halice, rfl, rfl, hstdin, hrec_none, hflat, hhon⟩ := hguard
    exact hSlotInit interp P r hext hagree hr hsim halice hm hstdin hcoins
      hrec_none hflat hhon hin hRel
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by simpa [StdinBounded, hm] using hsb
    rw [hm] at hcoins hguard
    obtain ⟨hp, rfl, hbun, hsent, hrec_ne⟩ := hguard
    exact hSlotSend interp P r hext hagree hr hsim hp hm hbun hcoins hsb'
      hfb hbca hsent hrec_ne hin hRel
  | recv peer =>
    have hcoins' : c.coins.length = 32 := by simpa [hm, coinsLen] using hcoins
    rw [hm] at hguard
    obtain ⟨hp, rfl, hbun, hdisj⟩ := hguard
    rcases hdisj with ⟨hrec_ne, body, hstdin, hpqh_w⟩ | ⟨hbob, hkind, hpqh⟩
    · have hbody_lt : body.length < 2 ^ 32 := by
        unfold StdinBounded at hsb; rw [hm] at hsb; exact hsb.1 body hstdin
      exact hSlotRecvW interp P r hext hagree hr hsim hp hm hbun hcoins'
        hstdin hbody_lt hfb hbca hrec_ne hpqh_w hin hRel
    · by_cases hprom_ex :
        ∃ rec_ q, t.records r r.bob = some rec_ ∧
          parsePreKeyWire c.stdin = some q ∧ EligibleForSessionPromotion rec_ c.stdin
      · obtain ⟨rec_, q, hrec_bob, hq, hprom⟩ := hprom_ex
        exact hSlotRpkProm interp P r hext hagree hr hsim hbob (hbob ▸ hm) hbun hcoins'
          hsb hfb hbca hrec_bob hq hprom hpqh hin hRel
      · exact hSlotRpkNO interp P r hext hagree hr hsim hbob (hbob ▸ hm) hbun hcoins'
          hsb hfb hbca hkind hpqh
          (fun rec_ q hrec hq hp => hprom_ex ⟨rec_, q, hrec, hq, hp⟩) hin hRel

/-- Routes a guarded CLI call that exits with `code` to the corresponding `UASlot*Spec`. -/
theorem uaSlot_dispatch
    (hSlotInit : UASlotInitSpec) (hSlotSend : UASlotSendSpec)
    (hSlotRecvW : UASlotRecvWSpec) (hSlotRpkNO : UASlotRpkNOSpec)
    (hSlotRpkProm : UASlotRpkPromSpec)
    (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hr : ProtocolSetupWF r) {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted : List HwBytes} {evs_pre : List CliEvent}
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hnext : ValidCall interp r t c) (hin : InputsFor c (t.dirs c.party) i)
    (hRel : PqModelRel interp P i (some (.exited code out files))) :
    UASlotPost interp P r t t_clean c code out files accepted evs_pre :=
  uaSlot_dispatchM (m := .classical) hSlotInit hSlotSend hSlotRecvW hSlotRpkNO hSlotRpkProm
    interp P r hext hagree hr hsim hnext hin hRel

theorem alicePending_init {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : _root_.DY.ExecTrace}
    {initIds : Option BundlePreKeyIds} :
    AliceRecordPendingInSession interp' r S g tr
      ((CliTurn.init (initDirs interp' r)).leakRecords r) initIds := by
  intro rec _ hrec; rw [cliInit_leakRecords_eq_none] at hrec; cases hrec

/-- Whole-trace induction over `CliTraces` maintaining `UAInvB` across `clear`,
`breakInvert`, `step`, and `stop` transitions. -/
theorem uaTracesB_refines
    (hICL : InitClearLeakSpec) (hLeak : UALeakSpecB) (hEnv : UAEnvSpecB)
    (hSlotInit : UASlotInitSpecM .full) (hSlotSend : UASlotSendSpecM .full)
    (hSlotRecvW : UASlotRecvWSpecM .full) (hSlotRpkNO : UASlotRpkNOSpecM .full)
    (hSlotRpkProm : UASlotRpkPromSpecM .full)
    (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hr : ProtocolSetupWF r) {t : CliTurn} {evs_suf : List CliEvent}
    (htr : CliTraces (PqModelRel interp P) interp r t evs_suf) :
    ∀ (t_clean : CliTurn) (accepted : List HwBytes) (evs_pre : List CliEvent),
      InvertsGuarded interp r (evs_pre ++ evs_suf) →
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      (∀ who ok, SchedFits (callsOf (evs_pre ++ evs_suf)) who ok →
        UAInvB (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) who ok
          t_clean accepted evs_pre) →
      (∃ g ss vis, Explains (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g ss vis (evs_pre ++ evs_suf)) ∨
        CollisionAfterExplainedPrefix (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) (evs_pre ++ evs_suf) := by
  induction htr with
  | done _ =>
    intro t_clean accepted evs_pre _ _ hInv
    rw [List.append_nil] at hInv ⊢
    obtain ⟨who, ok, hfit⟩ := schedFits_exists (callsOf evs_pre)
    rcases hInv who ok hfit with hcol | ⟨_, _, g, ss, vis, hex, _⟩
    · exact Or.inr hcol
    · exact Or.inl ⟨g, ss, vis, hex⟩
  | clear p _ ih =>
    intro t_clean accepted evs_pre hg hsim hInv
    refine ih (t_clean.clearSession r p) accepted evs_pre hg
      (pqTurnSim1A_clearSession p hr hsim) fun who ok hfit => ?_
    rcases hInv who ok hfit with hcol | ⟨hlive, hap, hw⟩
    · exact Or.inl hcol
    · refine Or.inr ⟨hICL.2.1 p hlive, fun g ss vis hex hnrc rec sess hrec => ?_, hw⟩
      rw [clearSession_leakRecords] at hrec
      by_cases hp : r.alice = p
      · simp [hp] at hrec
      · simp only [hp, ↓reduceIte] at hrec; exact hap g ss vis hex hnrc rec sess hrec
  | @breakInvert t e evs hbi _ ih =>
    intro t_clean accepted evs_pre hg hsim hInv
    have hassoc : evs_pre ++ (CliEvent.env e :: evs) = (evs_pre ++ [.env e]) ++ evs := by simp
    rw [hassoc] at hg hInv ⊢
    refine ih t_clean accepted (evs_pre ++ [.env e]) hg hsim fun who ok hfit => ?_
    have h₁ := schedFits_of_append (by rwa [callsOf_append] at hfit)
    have hfit_pre := schedFits_of_append (by rwa [callsOf_append] at h₁)
    exact hEnv interp P r hext hagree hr hsim hbi
      (fun pre post e' heq => hg pre (post ++ evs) e' (by rw [heq]; simp))
      hfit_pre (hInv who ok hfit)
  | @step t leaks c i code out files evs_rest hleaks hnext hin hRel _ ih =>
    intro t_clean accepted evs_pre hg hsim hInv
    obtain ⟨t_clean', accepted', hsim', hpost⟩ :=
      uaSlot_dispatchM (m := .full) hSlotInit hSlotSend hSlotRecvW hSlotRpkNO hSlotRpkProm
        interp P r hext hagree hr (evs_pre := evs_pre ++ leaks) hsim hnext hin hRel
    have hassoc : evs_pre ++ (leaks ++ .run (runEventOf c (some (code, out))) :: evs_rest) =
        (evs_pre ++ leaks ++ [.run (runEventOf c (some (code, out)))]) ++ evs_rest := by
      simp [List.append_assoc]
    rw [hassoc] at hg hInv ⊢
    refine ih t_clean' accepted' (evs_pre ++ leaks ++ [.run (runEventOf c (some (code, out)))])
      hg hsim' fun who ok hfit => ?_
    have hfit_run := schedFits_of_append (by rwa [callsOf_append] at hfit)
    have hfit_pre := schedFits_of_append (by
      rwa [callsOf_append, callsOf_append, callsOf_leaks hleaks, List.append_nil] at hfit_run)
    exact hpost who ok hfit_run
      (hLeak interp P r hext hagree hr hsim hleaks hfit_pre (hInv who ok hfit))
  | @stop t leaks c i o hleaks _ _ _ _ =>
    intro t_clean accepted evs_pre _ hsim hInv
    obtain ⟨who, ok, hfit⟩ :=
      schedFits_exists (callsOf (evs_pre ++ (leaks ++ [.run (runEventOf c none)])))
    have hfit_pre : SchedFits (callsOf evs_pre) who ok := by
      rw [callsOf_append] at hfit; exact schedFits_of_append hfit
    have hInv' := hLeak interp P r hext hagree hr hsim hleaks hfit_pre (hInv who ok hfit)
    rw [← List.append_assoc]
    rcases hInv' with hcol | ⟨_, _, g, ss, vis, hex, _⟩
    · exact Or.inr (collisionAtCliM_append (m := .full) _ hcol)
    · exact Or.inl ⟨g, ss, vis, explainsM_snoc_rejected (m := .full) (runRejected_none c) hex⟩

end Symbolic.Proofs.Swarm.UA.Assembly
