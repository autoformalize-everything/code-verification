/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsRecv4
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network

/-!
# CLI-Level Reachability of `honestSessionTrace` and `exposedSessionTrace`

Discharges `¬ CollisionAfterExplainedPrefix` across every event of `evsHonest` and `evsExposed`
using `PtNoCollision`, `RecvNoCollision`, and the prefix explanations in `SessionSteps`, and proves
`cliReachable_honestSessionTrace` and `cliReachable_exposedSessionTrace`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Session

set_option maxRecDepth 200000

open DY (Bytes ExecTrace)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   runTrace parsePreKeyWire MatchesEventsAt Explains)
open DY.Libsignal.Composed.Refinement.Cli
  (ReadCollisionCli ModelAcceptsTermAfterAttackerSends CollisionAfterExplainedPrefix)
open Symbolic.Tests.Nonvacuity (honestSessionTrace exposedSessionTrace)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (CliTraceReachableProof not_readCollisionCli_of_append)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myInterp myHooks myInterp_total myInterp_contracts myHooks_agree mkRecords_wf not_kyberMismatchOn_myInterp)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollision (not_nextEventCollides_pt)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (NoCollisionFrom not_recvCollisionOn_check not_collisionAfterExplainedPrefix_of_from not_collision_nil
   not_collision_step_run not_collision_step_irrelevant not_collision_steps_irrelevant
   not_nextEventCollides_accepted_whisper_check
   not_nextEventCollides_accepted_prekey_no_recv
   not_nextEventCollides_accepted_prekey_subsequent)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (r0 S0 myGhost move4_dec1 move6_decReply0 move10_dec2 msHonest msLeaks msTail msExposed
   runTrace_msHonest runTrace_msExposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04
  (pkMsg0 pkMsg1 wire0_eq wire1_eq wireReply0_eq wire2_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces
  (runEv7 evLeaks evsHonest evsExposed cliTraces_honest cliTraces_exposed
   evsHonest_all_exit0 evsExposed_all_exit0 invertsGuarded_honest invertsGuarded_exposed
   coinsFresh_honest coinsFresh_exposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux (msPre8 evsPre8 trAt visAt runTrace_take_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps
  (matchesEvents_take explains_pre3 explains_pre4 explains_pre5 explains_pre6
   explains_honest explains_pre8 explains_exposed msg1Term msgReply0Term msg2Term
   x3Rep_mem_pre3 x4Rep_mem_pre4 msg1Term_mem_pre4 msgReply0Term_mem_pre6 msg2Term_mem_pre8)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsRecv4
  (not_bobStartCollides_call3 noBobStartCollision_call4 bobDoneBaseKey_call4
   noReselectCollision_call4 noReselectCollision_call6 noReselectCollision_call8
   noRecvCollision_call4 noRecvCollision_call6 noRecvCollision_call8)

/-! ## Determinism of `MatchesEvents` Without Invisible Steps or Rejected Runs -/

private theorem pre_eq_nil_of_no_invisible {pre tail : List Step} (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hnoInv : ∀ x ∈ pre ++ tail, x.cls ≠ .invisible) : pre = [] := by
  cases pre with
  | nil => rfl
  | cons x _ => exact absurd (hpre x List.mem_cons_self) (hnoInv x (List.mem_append_left _ List.mem_cons_self))

private theorem matchesEvents_len_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAt interp r S g initIds tr ss evs vis) (hnoInv : ∀ x ∈ ss, x.cls ≠ .invisible)
    (hexit : ∀ ev : RunEvent, .run ev ∈ evs → ∃ out, ev.exit = some (0, out)) :
    ss.length = evs.length := by
  induction hm with
  | nil hinv => simp [pre_eq_nil_of_no_invisible (tail := []) hinv (by simpa using hnoInv)]
  | run0 _ hrej => obtain ⟨out, hout⟩ := hexit _ List.mem_cons_self; exact absurd hout (hrej out)
  | run1 hpre _ _ ih | env hpre _ _ ih =>
    have hnil := pre_eq_nil_of_no_invisible hpre hnoInv; subst hnil
    simp only [List.nil_append, List.length_cons] at hnoInv ⊢
    exact congrArg (· + 1) (ih (fun x hx => hnoInv x (List.mem_cons_of_mem _ hx))
      (fun ev hev => hexit ev (List.mem_cons_of_mem _ hev)))

private theorem matchesEvents_vis_unique {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis₁ vis₂ : List VisEntry}
    (hm₁ : MatchesEventsAt interp r S g initIds tr ss evs vis₁)
    (hm₂ : MatchesEventsAt interp r S g initIds tr ss evs vis₂) (hnoInv : ∀ x ∈ ss, x.cls ≠ .invisible)
    (hexit : ∀ ev : RunEvent, .run ev ∈ evs → ∃ out, ev.exit = some (0, out)) : vis₁ = vis₂ := by
  induction evs generalizing initIds tr ss vis₁ vis₂ with
  | nil => cases hm₁; cases hm₂; rfl
  | cons e evs' ih =>
    cases hm₁ with
    | run0 _ hrej => obtain ⟨_, hout⟩ := hexit _ List.mem_cons_self; exact absurd hout (hrej _)
    | run1 hpre₁ hrm₁ hrest₁ =>
      obtain rfl := pre_eq_nil_of_no_invisible hpre₁ hnoInv
      generalize hss : ([] ++ _ :: _) = ss₀ at hm₂
      cases hm₂ with
      | run0 _ hrej => obtain ⟨_, hout⟩ := hexit _ List.mem_cons_self; exact absurd hout (hrej _)
      | run1 hpre₂ hrm₂ hrest₂ =>
        obtain rfl := pre_eq_nil_of_no_invisible hpre₂ (hss ▸ hnoInv)
        simp only [List.nil_append, List.cons.injEq] at hss hnoInv; rcases hss with ⟨rfl, rfl⟩
        exact congrArg₂ (· ++ ·) (hrm₁.2.2.2.2.2.2.1.trans hrm₂.2.2.2.2.2.2.1.symm)
          (ih hrest₁ hrest₂ (fun _ h => hnoInv _ (List.mem_cons_of_mem _ h))
            (fun _ h => hexit _ (List.mem_cons_of_mem _ h)))
    | @env _ _ _ _ _ ev _ _ _ hpre₁ hem₁ hrest₁ =>
      obtain rfl := pre_eq_nil_of_no_invisible hpre₁ hnoInv
      generalize hss : ([] ++ _ :: _) = ss₀ at hm₂
      cases hm₂ with
      | env hpre₂ hem₂ hrest₂ =>
        obtain rfl := pre_eq_nil_of_no_invisible hpre₂ (hss ▸ hnoInv)
        simp only [List.nil_append, List.cons.injEq] at hss hnoInv; rcases hss with ⟨rfl, rfl⟩
        refine congrArg₂ (· ++ ·) ?_ (ih hrest₁ hrest₂ (fun _ h => hnoInv _ (List.mem_cons_of_mem _ h))
          (fun _ h => hexit _ (List.mem_cons_of_mem _ h)))
        cases ev with
        | leak _ _ =>
          obtain ⟨_, _, _, h1, _⟩ := hem₁; obtain ⟨_, _, _, h2, _⟩ := hem₂; exact h1.trans h2.symm
        | breakDH | breakKEM =>
          obtain ⟨_, h1⟩ := hem₁; obtain ⟨_, h2⟩ := hem₂; exact h1.trans h2.symm
        | invertDH _ _ | invertKEM _ _ =>
          obtain ⟨_, _, _, _, h1, _⟩ := hem₁; obtain ⟨_, _, _, _, h2, _⟩ := hem₂; exact h1.trans h2.symm
        | registerCorrupt _ _ => exact False.elim hem₁

private theorem msExposed_no_invisible {x : Step} (hx : x ∈ msExposed) : x.cls ≠ .invisible := by
  simp only [msExposed, msHonest, msLeaks, msTail, List.append_assoc, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nofun

/-! ## Prefix `¬ ReadCollisionCli` and `ModelAcceptsTermAfterAttackerSends` Witnesses -/

section ReadCollisionExposed

open scoped DY.Libsignal.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (NetE)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t6_length t7 t7_length t8 t9_length t13_length)

private theorem getMessageSentAt_append_net (T : ExecTrace) (b : Bytes) {n : Nat} (hn : T.length = n) :
    (T.append (NetE b)).getMessageSentAt n = some b := by
  subst hn; rw [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?_append]

private theorem msg1Term_at_44 : (runTrace r0 (msExposed.take 4)).getMessageSentAt 44 = some msg1Term := by
  rw [runTrace_take_eq 4]; change t8.getMessageSentAt 44 = some msg1Term
  have ⟨b7, ht7⟩ : ∃ b7, t7.getMessageSentAt 44 = some b7 :=
    ⟨_, getMessageSentAt_append_net _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t6_length])⟩
  have hm1 : msg1Term = b7 := by unfold msg1Term; rw [ht7]; rfl
  rw [hm1]; unfold t8; rw [DY.Trace.getMessageSentAt_eq_1]
  repeat rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
    (by simp -failIfUnchanged only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t7_length]; omega)]
  rwa [DY.Trace.getMessageSentAt_eq_1] at ht7

private theorem msgAt_enc_last {k n : Nat} {T : ExecTrace} {b : Bytes}
    (htr : trAt k = T.append (NetE b)) (hn : T.length = n) :
    (runTrace r0 (msExposed.take k)).getMessageSentAt n =
      some ((trAt k).getMessageSentAt n |>.getD (DY.Libsignal.Composed.Refinement.randTerm 0 0)) := by
  rw [runTrace_take_eq k, htr, getMessageSentAt_append_net T b hn]; rfl

private theorem msgReply0Term_at_64 : (runTrace r0 (msExposed.take 6)).getMessageSentAt 64 = some msgReply0Term :=
  msgAt_enc_last (k := 6) rfl (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t9_length])

private theorem msg2Term_at_82 : (runTrace r0 (msExposed.take 10)).getMessageSentAt 82 = some msg2Term :=
  msgAt_enc_last (k := 10) rfl (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t13_length])

private theorem not_readCollisionCli_exposed : ¬ ReadCollisionCli myInterp r0 S0 myGhost msExposed evsExposed := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, _, _, hme, hcol⟩
  have hnoInv₁ : ∀ x ∈ ss₁, x.cls ≠ .invisible := fun x hx => msExposed_no_invisible (hss ▸ List.mem_append_left _ hx)
  have hexit₁ : ∀ rEv : RunEvent, .run rEv ∈ evs₁ → ∃ o, rEv.exit = some (0, o) := fun rEv hrEv =>
    evsExposed_all_exit0 rEv (hevs ▸ List.mem_append_left _ hrEv)
  have hlen_eq : ss₁.length = evs₁.length := matchesEvents_len_eq hme hnoInv₁ hexit₁
  have hk_lt : ss₁.length < 11 := by
    have hms_len : msExposed.length = 11 := rfl; have hss_len := congrArg List.length hss
    simp only [List.length_append, List.length_cons] at hss_len; omega
  have hss₁ : ss₁ = msExposed.take ss₁.length := by conv_lhs => rw [← List.take_left (l₁ := ss₁) (l₂ := m :: ss₂), ← hss]
  have hevs₁ : evs₁ = evsExposed.take ss₁.length := by
    rw [hlen_eq]; conv_lhs => rw [← List.take_left (l₁ := evs₁) (l₂ := .run ev :: evs₂), ← hevs]
  have hm_at : msExposed[ss₁.length]? = some m := by rw [hss, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  generalize hk : ss₁.length = k at hk_lt hss₁ hevs₁ hm_at
  have hvis₁ : vis₁ = visAt k := by
    rw [hss₁] at hme hnoInv₁; rw [hevs₁] at hme hexit₁
    exact matchesEvents_vis_unique hme (matchesEvents_take k (Nat.le_of_lt hk_lt)) hnoInv₁ hexit₁
  rw [hss₁, hvis₁] at hcol
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (injection hm_at with hm; subst hm)
  all_goals first
    | exact hcol
    | (obtain ⟨p, ek, ct, msg, _, _, _, _, hkm⟩ := hcol; exact not_kyberMismatchOn_myInterp false S0 myGhost p ⟨ek, ct, msg⟩ hkm)
    | (obtain ⟨_, _, _, hget, hc⟩ := hcol; rw [msg1Term_at_44] at hget; injection hget with ht; subst ht; exact not_recvCollisionOn_check noRecvCollision_call4 hc)
    | (obtain ⟨_, _, _, hget, hc⟩ := hcol; rw [msgReply0Term_at_64] at hget; injection hget with ht; subst ht; exact not_recvCollisionOn_check noRecvCollision_call6 hc)
    | (obtain ⟨_, _, _, hget, hc⟩ := hcol; rw [msg2Term_at_82] at hget; injection hget with ht; subst ht; exact not_recvCollisionOn_check noRecvCollision_call8 hc)

end ReadCollisionExposed

private theorem not_readCollisionCli_take (k : Nat) :
    ¬ ReadCollisionCli myInterp r0 S0 myGhost (msExposed.take k) (evsExposed.take k) :=
  not_readCollisionCli_of_append (ss₂ := msExposed.drop k) (more := evsExposed.drop k)
    (by rw [List.take_append_drop, List.take_append_drop]; exact not_readCollisionCli_exposed)

private theorem modelAccepts_direct {ss ss' : List Step} {evs₁ evs' : List CliEvent}
    {ev : RunEvent} {m : Step} {msgIdx : Nat} {t : Bytes} {vis₁ : List VisEntry}
    (hdec : m.decryptMsgIdx? = some msgIdx) (hget : (runTrace r0 ss).getMessageSentAt msgIdx = some t)
    (hss : ss ++ [m] = ss') (hevs : evs₁ ++ [.run ev] = evs') (hexp : Explains myInterp r0 S0 myGhost ss' vis₁ evs') :
    ModelAcceptsTermAfterAttackerSends myInterp r0 S0 myGhost ss evs₁ ev t :=
  ⟨[], m, msgIdx, myGhost, vis₁, by simp, hdec, rfl, fun _ _ => rfl, by simpa using hget, by simpa [hss, hevs] using hexp⟩

/-! ## Stepping `NoCollisionFrom` Across Calls 0..8 -/

private theorem noCol_pt_step {pre rest : List CliEvent} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (ht : NoCollisionFrom myInterp r0 S0 (pre ++ [.run ev]) rest)
    (hcmd : ev.cmd = .send peer := by rfl)
    (hlen : ev.input.length = 9 := by decide) (hmem : (109#8 : BitVec 8) ∈ ev.input := by decide)
    (hco : (pre.all fun e => match e with
      | .run rEv => !(rEv.coins.contains 109#8) | .env _ => true) = true := by decide +kernel) :
    NoCollisionFrom myInterp r0 S0 pre (.run ev :: rest) :=
  not_collision_step_run (fun _ _ _ hExp => not_nextEventCollides_pt hcmd hlen hmem hco hExp) ht

private theorem noCollision_prefix06 {rest : List CliEvent} (hTail : NoCollisionFrom myInterp r0 S0 evsHonest rest) :
    NoCollisionFrom myInterp r0 S0 [] (evsHonest ++ rest) := by
  obtain ⟨p3, hp3⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (parsePreKeyWire (wirePrekeyTag :: pkMsg0.bytes)).isSome = true)
  obtain ⟨p4, hp4⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes)).isSome = true)
  dsimp only [evsHonest, List.cons_append, List.nil_append]
  refine not_collision_step_irrelevant (by rfl) (noCol_pt_step (noCol_pt_step
    (not_collision_step_run (fun _ _ _ hOuter => not_nextEventCollides_accepted_prekey_no_recv rfl wire0_eq hOuter (by rfl) hp3
      explains_pre3 (not_readCollisionCli_take 3) x3Rep_mem_pre3 (not_bobStartCollides_call3 hp3))
    (not_collision_step_run (fun _ _ _ _ => not_nextEventCollides_accepted_prekey_subsequent rfl wire1_eq hp4
      explains_pre4 (not_readCollisionCli_take 4) (msg1Term_mem_pre4 hp4)
      (modelAccepts_direct (m := move4_dec1) rfl msg1Term_at_44 rfl rfl explains_pre5)
      noRecvCollision_call4 noReselectCollision_call4 x4Rep_mem_pre4 bobDoneBaseKey_call4 (noBobStartCollision_call4 hp4))
    (noCol_pt_step (not_collision_step_run (fun _ _ _ _ => not_nextEventCollides_accepted_whisper_check rfl wireReply0_eq
      explains_pre6 (not_readCollisionCli_take 6) msgReply0Term_mem_pre6
      (modelAccepts_direct (m := move6_decReply0) rfl msgReply0Term_at_64 rfl rfl explains_honest)
      noRecvCollision_call6 noReselectCollision_call6) hTail))))))

theorem not_collision_honest : ¬ CollisionAfterExplainedPrefix myInterp r0 S0 evsHonest :=
  not_collisionAfterExplainedPrefix_of_from (by simpa using noCollision_prefix06 not_collision_nil)

theorem not_collision_exposed : ¬ CollisionAfterExplainedPrefix myInterp r0 S0 evsExposed := by
  refine not_collisionAfterExplainedPrefix_of_from (noCollision_prefix06
    (not_collision_steps_irrelevant (blk := evLeaks) (by rfl)
    (noCol_pt_step (not_collision_step_run (fun _ _ _ _ => ?_) not_collision_nil))))
  rw [show (evsHonest ++ evLeaks) ++ [.run runEv7] = evsPre8 by simp [evsPre8, evLeaks, List.append_assoc]]
  exact not_nextEventCollides_accepted_whisper_check rfl wire2_eq
    explains_pre8 (not_readCollisionCli_take 10) msg2Term_mem_pre8
    (modelAccepts_direct (m := move10_dec2) rfl msg2Term_at_82
      (by simp [msPre8, msExposed, msTail, List.append_assoc])
      (by simp [evsPre8, evsExposed, List.append_assoc]) explains_exposed)
    noRecvCollision_call8 noReselectCollision_call8

/-! ## CLI-Level Reachability Theorems -/

theorem cliReachable_honestSessionTrace : CliTraceReachableProof honestSessionTrace :=
  ⟨myInterp, myHooks, r0, S0, evsHonest, myGhost, msHonest, visAt 7,
   cliTraces_honest, evsHonest_all_exit0, explains_honest, runTrace_msHonest,
   myInterp_total, myInterp_contracts, myHooks_agree, mkRecords_wf false,
   invertsGuarded_honest, coinsFresh_honest, not_collision_honest⟩

theorem cliReachable_exposedSessionTrace : CliTraceReachableProof exposedSessionTrace :=
  ⟨myInterp, myHooks, r0, S0, evsExposed, myGhost, msExposed, visAt 11,
   cliTraces_exposed, evsExposed_all_exit0, explains_exposed, runTrace_msExposed,
   myInterp_total, myInterp_contracts, myHooks_agree, mkRecords_wf false,
   invertsGuarded_exposed, coinsFresh_exposed, not_collision_exposed⟩

end Symbolic.Proofs.Tests.CliNonvacuity.Session
