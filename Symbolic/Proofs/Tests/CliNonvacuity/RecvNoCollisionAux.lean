/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.UA.XlateSteps
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Pre-Key `¬ KnownBaseKeyOn` Helper Before Any `recv` Run

Proves that under every CLI prefix explanation `Explains interp r S g ss vis evs₁` of a prefix
`evs₁` containing no `.recv` run events (`evs₁.all noRecvEvent = true`), no `PQXDHEvent.BobDone`
event occurs in `runTrace r ss`, so `bobDoneBaseKeys (runTrace r ss) = []` and
`¬ KnownBaseKeyOn interp S g (runTrace r ss) p` holds across all `(g, ss, vis)`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux

cref_hide_foreign_instances
open DY
open DY.Libsignal.Composed (ComposedEvent)
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TREvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry PreKeyFields BundlePreKeyIds
   ProtocolSetupWF KnownBaseKeyOn EnvMatches MatchesEventsAt Explains
   setupTrace runSteps runTrace bobDoneBaseKeys)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next invisible_eq_network)
open Symbolic.Swarm.CREF.TR (setupTrace_eq setupTr1 setupTr2 setupTr3 setupTr4 setupTr5)
open Symbolic.Proofs.DyWP.ComposedWP
  (PQXDHEntry evIdxOf evIdxOf_nil evIdxOf_append_non evIdxOf_append_ev_false
   mem_evIdxOf eventLoggedAt_of_at? Preserves NonDonePQX
   preservesWith_aliceHandshake preserves_messageEncryptAbort
   preserves_exposeSpqr preserves_exposeSkipped
   preserves_compromiseIK preserves_compromiseSPK preserves_compromisePQSPK
   preserves_compromiseOPK preserves_invertDH preserves_invertKEM)

@[expose] def noRecvEvent : CliEvent → Bool
  | .run ev => match ev.cmd with | .recv _ => false | _ => true
  | .env _ => true

theorem not_knownBaseKeyOn_of_bobDoneBaseKeys_nil {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {p : PreKeyFields}
    (hnil : bobDoneBaseKeys tr = []) :
    ¬ KnownBaseKeyOn interp S g tr p := by
  rintro ⟨_, hek, _⟩; rw [hnil] at hek; cases hek

private def isBobDoneEv : PQXDHEvent → Bool
  | .BobDone .. => true
  | _ => false

private abbrev NoBobDone (tr : ExecTrace) : Prop := evIdxOf PQXDHEvent tr isBobDoneEv = []

private theorem nbd_nonPQ {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (x : E)
    (hp : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (h : NoBobDone tr) : NoBobDone (tr.append x) := by
  rw [NoBobDone, evIdxOf_append_non _ _ _ hp]; exact h

private theorem nbd_pqx (ev : PQXDHEvent) (hne : isBobDoneEv ev = false) :
    Preserves NoBobDone (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ h => by rw [NoBobDone, evIdxOf_append_ev_false _ _ _ hne]; exact h

private theorem nbd_pqx_nonDone (ev : PQXDHEvent) (h : NonDonePQX ev) :
    Preserves NoBobDone (ProtocolEvent.logEvent ev) :=
  nbd_pqx ev (by cases ev <;> first | rfl | exact absurd rfl (h _ _ _ _ _ _ _ _ _ _).2)

private abbrev nbd_net := Preserves.sendMessage (Inv := NoBobDone) (fun _ _ => nbd_nonPQ _ rfl)
private abbrev nbd_rnd := Preserves.genRand (Inv := NoBobDone) (fun _ _ => nbd_nonPQ _ rfl)
private abbrev nbd_trEv (ev : TREvent) := Preserves.logEvent (Inv := NoBobDone) (ev := ev) (fun _ => nbd_nonPQ _ rfl)

private theorem noBobDone_setupTrace (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    NoBobDone (setupTrace r) := by
  rw [NoBobDone, setupTrace_eq r hNe]
  cases r.withOpk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; try unfold setupTr5
     unfold setupTr4 setupTr3 setupTr2 setupTr1; dy_ev_peel; exact evIdxOf_nil _ _)

local macro "nbd_step" rch:term "," arg:term "," p:term : tactic =>
  `(tactic| (
    dsimp only [Step.next, Step.toInput]
    erw [stepIn_next $rch $arg _]
    exact ($p : Preserves NoBobDone _) _ ‹NoBobDone _›))

private theorem noBobDone_invisible : ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) → NoBobDone tr → NoBobDone (runSteps pre tr)
  | [], _, _, htr => htr
  | x :: xs, tr, hinv, htr => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv x List.mem_cons_self)
    refine noBobDone_invisible xs (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) ?_
    nbd_step DY.Network.reachability, msg, (nbd_net msg)

private theorem noBobDone_nonRecvParty {s : Step} {tr : ExecTrace} (htr : NoBobDone tr)
    {cmd : CryptoVerification.SignalSession.Cmd}
    (hcmd : (match cmd with | .recv _ => false | _ => true) = true) (hfits : s.FitsCmd cmd) :
    NoBobDone (s.next tr) := by
  cases cmd with
  | keygen _ _ => cases s <;> exact False.elim hfits
  | recv _ => cases hcmd
  | init _ _ =>
    cases s <;> try exact False.elim hfits
    rename_i a b i r h
    nbd_step DY.Libsignal.Composed.aliceStart.reachability, (a, b, i, r, h), by
      dsimp only [DY.Libsignal.Composed.aliceStart.reachability, ReachabilityConfig.make]
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
        only [DY.Libsignal.Composed.aliceStart_eq_inline]
      exact Preserves.bind_with (preservesWith_aliceHandshake (fun _ _ => nbd_nonPQ _ rfl) a b i r h) fun _ _ =>
        Preserves.bind (nbd_rnd 32) fun _ => Preserves.bind (nbd_net _) fun _ =>
        Preserves.bind (nbd_net _) fun _ => Preserves.bind Preserves.traceLength fun _ =>
        Preserves.bind (nbd_pqx _ rfl) fun _ => Preserves.bind (nbd_trEv _) fun _ =>
        Preserves.bind (Preserves.logEvent (ev := (ComposedEvent.HandshakeSession _ _)) fun _ => nbd_nonPQ _ rfl) fun _ =>
        Preserves.storeLocalState_tr fun _ => nbd_nonPQ _ rfl
  | send _ =>
    cases s <;> try exact False.elim hfits
    · rename_i me si cl pq
      nbd_step DY.Libsignal.TripleRatchet.messageEncrypt.reachability, (me, si, cl, pq), by
        dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, ReachabilityConfig.make]
        unfold DY.Libsignal.TripleRatchet.messageEncrypt DY.Libsignal.TripleRatchet.logMessageKeyAndStore
        exact Preserves.bind (Preserves.getLocalState_tr me si) fun _ =>
          Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (nbd_rnd 32) fun _ =>
          Preserves.bind (nbd_rnd cl) fun _ => Preserves.bind (nbd_net _) fun _ =>
          Preserves.bind (Preserves.receiveMessage pq) fun _ => Preserves.bind (nbd_trEv _) fun _ =>
          Preserves.bind (Preserves.bind (nbd_trEv _) fun _ =>
            Preserves.storeLocalState_tr fun _ => nbd_nonPQ _ rfl) fun _ => nbd_net _
    · rename_i me si
      nbd_step DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, (me, si),
        (preserves_messageEncryptAbort nbd_rnd me si)

private theorem noBobDone_envMatches {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {s : Step}
    {ev : DY.Libsignal.HwEvents.EnvEvent} {vis : List VisEntry}
    (htr : NoBobDone tr) (hem : EnvMatches interp r S g tr s ev vis) : NoBobDone (s.next tr) := by
  open DY.Libsignal.PQXDH (breakDH breakKEM invertDH invertKEM compromiseIK compromiseSPK
    compromisePQSPK compromiseOPK) in
  open DY.Libsignal.TripleRatchet (exposeKey exposeSpqr exposeSkipped) in
  cases ev with
  | registerCorrupt _ _ => exact False.elim hem
  | breakDH => rcases hem with ⟨rfl, _⟩; nbd_step breakDH.reachability, (), (nbd_pqx .BrokenDH rfl)
  | breakKEM => rcases hem with ⟨rfl, _⟩; nbd_step breakKEM.reachability, (), (nbd_pqx .BrokenKEM rfl)
  | invertDH _ _ => rcases hem with ⟨h, rfl, _⟩; nbd_step invertDH.reachability, h, (preserves_invertDH nbd_net h)
  | invertKEM _ _ => rcases hem with ⟨h, rfl, _⟩; nbd_step invertKEM.reachability, h, (preserves_invertKEM nbd_net h)
  | leak _ _ =>
    have hleak : s.IsLeak := hem.2.1; cases s <;> try exact False.elim hleak
    · rename_i me si k
      nbd_step exposeKey.reachability, (me, si, k), by
        dsimp only [exposeKey.reachability, ReachabilityConfig.make]; unfold exposeKey
        refine Preserves.bind (Preserves.getLocalState_tr me si) fun _ => ?_
        cases k with
        | rk | dhs | cks => exact Preserves.bind (nbd_trEv _) fun _ => nbd_net _
        | ckr _ => dsimp only; split <;> [exact Preserves.bind (nbd_trEv _) fun _ => nbd_net _; exact Preserves.failure]
    · rename_i me si
      nbd_step exposeSpqr.reachability, (me, si), (preserves_exposeSpqr nbd_net (fun _ _ _ => nbd_trEv _) me si)
    · rename_i sk
      nbd_step exposeSkipped.reachability, sk, (preserves_exposeSkipped nbd_net (fun _ _ _ _ => nbd_trEv _) sk)
    · rename_i p si
      nbd_step compromiseIK.reachability, (p, si), (preserves_compromiseIK nbd_net nbd_pqx_nonDone p si)
    · rename_i b si
      nbd_step compromiseSPK.reachability, (b, si), (preserves_compromiseSPK nbd_net nbd_pqx_nonDone b si)
    · rename_i b si
      nbd_step compromisePQSPK.reachability, (b, si), (preserves_compromisePQSPK nbd_net nbd_pqx_nonDone b si)
    · rename_i b si
      nbd_step compromiseOPK.reachability, (b, si), (preserves_compromiseOPK nbd_net nbd_pqx_nonDone b si)

private theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
      runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | x :: xs, ys, tr => runSteps_append xs ys (x.next tr)

private theorem noBobDone_matchesEvents {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hMe : MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hNoRecv : evs.all noRecvEvent = true) (htr : NoBobDone tr) : NoBobDone (runSteps ss tr) := by
  induction hMe with
  | nil hinv => exact noBobDone_invisible _ hinv htr
  | run0 hinv _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hNoRecv; rw [runSteps_append]
    exact ih hNoRecv.2 (noBobDone_invisible _ hinv htr)
  | run1 hinv hrm _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hNoRecv; rw [runSteps_append]
    exact ih hNoRecv.2 (noBobDone_nonRecvParty (noBobDone_invisible _ hinv htr) hNoRecv.1 hrm.2.2.1)
  | env hinv hem _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hNoRecv; rw [runSteps_append]
    exact ih hNoRecv.2 (noBobDone_envMatches (noBobDone_invisible _ hinv htr) hem)

private theorem bobDoneBaseKeys_eq_nil_of_noBobDone {tr : ExecTrace} (htr : NoBobDone tr) :
    bobDoneBaseKeys tr = [] := by
  unfold bobDoneBaseKeys; rw [List.filterMap_eq_nil_iff]
  intro i _; simp only [DY.Trace.getEventAt_eq_1]
  rcases h : (tr.at? i : Option PQXDHEntry) with _ | ⟨⟨ev⟩⟩
  · rfl
  · cases ev <;> try rfl
    have hmem := mem_evIdxOf (p := isBobDoneEv) (eventLoggedAt_of_at? h) rfl
    rw [htr] at hmem; cases hmem

theorem bobDoneBaseKeys_eq_nil_of_no_recv {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} (hwf : ProtocolSetupWF r)
    (hExp : Explains interp r S g ss vis evs₁) (hNoRecv : evs₁.all noRecvEvent = true := by decide) :
    bobDoneBaseKeys (runTrace r ss) = [] :=
  bobDoneBaseKeys_eq_nil_of_noBobDone
    (noBobDone_matchesEvents hExp.2.2.2 hNoRecv (noBobDone_setupTrace r hwf.1))

theorem not_knownBaseKeyOn_of_no_recv {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} {p : PreKeyFields}
    (hwf : ProtocolSetupWF r) (hExp : Explains interp r S g ss vis evs₁)
    (hNoRecv : evs₁.all noRecvEvent = true := by decide) :
    ¬ KnownBaseKeyOn interp S g (runTrace r ss) p :=
  not_knownBaseKeyOn_of_bobDoneBaseKeys_nil (bobDoneBaseKeys_eq_nil_of_no_recv hwf hExp hNoRecv)

end Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
