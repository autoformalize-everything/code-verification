/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import withKindFuels2 appears in exported signatures
public import Computational.Proofs.WordRAM.Form1.TruncKindTransfer  -- proof-setup: allow-public-import transitive caller Pqxdh.KernelSimCompile
public import Computational.Proofs.WordRAM.Form1.LiftCapTransfer2  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Compile.TwoStage  -- proof-setup: allow-public-import mkTwoStage appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import MidRelQ, Stage1RelQ, AnswersInOpt appear in exported signatures

/-!
# Two-Stage Per-Kind Handler Fuel Simulation (`withKindFuels2`, SC1)

Untrusted, proofs only. Provides `runRAMHandleLoop_coupNQF`, `eval1Kernel_coup_phases_kind`,
`eval2Kernel_eq_phases_kind`, and `ramTwoStageTotalTime_withKindFuels2` for 2-stage `withKindFuels2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindFuelSim2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot GameWireCodec WireCodec
  TwoStageRAMTransducer RAMTransducerMid TwoStageWireSpec evalRAMPhase
  runRAMHandleLoop runRAMStage1Loop stepFuel)
open _root_.MainSecurity.RAMBound (RAMTwoStageTotalTime)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface GameCodec TwoStageCostedReduction Mid)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_coup AllGameQueries)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireRunFuel wireRunFuel_pure
  wireRunFuel_inl wireRunFuel_inr_zero wireRunFuel_inr_succ wireRun1 wireRun1_pure wireRun1_inl
  wireRun1_inr_zero wireRun1_inr_succ wireChDone wireEval1 wireEval2
  runRAMHandleLoop_pure' runRAMHandleLoop_inl' runRAMHandleLoop_inr_zero runRAMHandleLoop_inr_succ
  runRAMStage1Loop_pure runRAMStage1Loop_inl runRAMStage1Loop_inr_zero runRAMStage1Loop_inr_succ
  optionT_lift_inj' mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  coup_opt_of_implA MidRelQ Stage1RelQ)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2 phaseOKG_mono)

/-! ## Two-stage per-kind loop couplings & kernel simulation (`withKindFuels2`) -/

section TwoStageKernels

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]

/-- **Fuelled handle loop coupling at a per-query fuel function `tStep : G.Domain → Nat`** under
`AllGameQueries Q_in oa`. -/
theorem runRAMHandleLoop_coupNQF {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (Q_in : G.Domain → Prop) {σ : Ty S} (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (hP : RAMProgram r) (tStep : G.Domain → Nat) {α : Type} (cA : WireCodec α)
    (Inv : Nat → RAMSnapshot r → σ.denote → Prop) (N : Nat)
    (hstep : ∀ n t snap s, Q_in t → n < N → Inv (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G.Range t × σ.denote) =>
          game.decR t p.1 = q.1 ∧ Inv n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval h (.cons s (.cons (Cd.qenc t) .nil)))))
    (oa : OracleComp (unifSpec + G) α) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : σ.denote), n ≤ N → Inv n snap s →
      Coup (fun (p : α × RAMSnapshot r) (q : α × σ.denote) => p.1 = q.1 ∧ ∃ m ≤ N, Inv m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := wireSpec J) w M hP tStep game cA oa n snap))
        (simulateQ gd (wireRunFuel h cA.defaultVal oa n s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMHandleLoop_pure', wireRunFuel_pure]; simp only [simulateQ_pure]
    exact Coup.pure ⟨rfl, n, hn, hInv⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv; rcases q with u | t
    · rw [runRAMHandleLoop_inl', wireRunFuel_inl]; simp only [simulateQ_bind]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMHandleLoop_inr_zero, wireRunFuel_inr_zero]; simp only [simulateQ_pure]
        exact Coup.pure ⟨rfl, 0, hn, hInv⟩
      | succ n =>
        rw [runRAMHandleLoop_inr_succ, wireRunFuel_inr_succ]; simp only [simulateQ_bind]
        refine (hstep n t snap s hq.1 (by omega) hInv).bind fun p q hpq => ?_
        rw [hpq.1]; exact ih q.1 (hq.2 q.1) n p.2 q.2 (by omega) hpq.2

private theorem runRAMStage1Loop_coupNQF {r : Nat} (w : Nat) (M : RAMMacros)
    (game : GameWireCodec G) {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop) (hPre cdP : RAMProgram r) (tPre : G.Domain → Nat) (tCD : Nat)
    (cCh : WireCodec ch.denote) (cA : WireCodec aOut.denote)
    (Inv1 : Nat → RAMSnapshot r → R.σ.denote → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop) (N : Nat)
    (hpre : ∀ n t snap s, Q_in t → n < N → Inv1 (n + 1) snap s →
      Coup (PreRel R t game cCh (Inv1 n) InvP)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hPre (tPre t) snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ n snap s b, n ≤ N → Inv1 n snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (c : ch.denote) =>
          cCh.decodeOut p.1 = c ∧ Inv2 p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) aOut.denote) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : R.σ.denote), n ≤ N → Inv1 n snap s →
      Coup (Stage1RelQ R Q_in Inv2 InvP)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec J) w M hPre tPre cdP tCD game cCh cA
          oa n snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa n s) >>= fun m =>
          simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd n snap s b hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv; rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]; simp only [simulateQ_bind, bind_assoc]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 snap s _ hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ n =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]; simp only [simulateQ_bind, bind_assoc]
        refine (hpre n t snap s hq.1 (by omega) hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hp, hdec, hI⟩ := hpo; rw [hp]; dsimp only; rw [hdec]
          exact ih _ (hq.2 _) n p.2 s' (by omega) hI
        · obtain ⟨chBits, hp, hc, hI⟩ := hpo; rw [hp]; dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hI, hq.1, hq.2⟩

/-- **Stage-1 wire-kernel coupling for `withKindFuels2 (mkTwoStage …) ksPre ksPost`** from
`PhaseOK` (`init`), per-query `PhaseOKG` at `fP t ≤ stepFuel …` (`handlePre`), and `PhaseOKG`
(`chDone`). -/
theorem eval1Kernel_coup_phases_kind {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (fP : G.Domain → Nat)
    (hfP : ∀ t : G.Domain, Q_in t → fP t ≤ stepFuel w tPre ksPre ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach1 q₁ v.2)
    (hRpre : ∀ n s, n < q₁ → Reach1 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach1 n u.2) (fun u => ReachP u.2.1 u.2.2) v)
    (hRcd : ∀ n s, n ≤ q₁ → Reach1 n s → Reach2 q₂ s)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2))
    (hpre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
      PhaseOKG w M enc A handlePreP (fP t) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRel R t ws.game ws.cCh (Inv1 n) InvP))
    (hcd : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
      PhaseOKG w M enc A chDoneP tCD snap (ws.cAOut.encode b)
        R.chDone (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s))
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (hA : AnswersInOpt gd A)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a)) :
    Coup (Stage1RelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun snap pv s => InvP snap pv s ∧ ReachP pv s))
      (simulateQ gd
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval1Kernel w M ws Adv x q₁))
      (simulateQ gd (wireEval1 R Adv x q₁ ws.cAOut.defaultVal)) := by
  have hcInit : Coup
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv1 q₁ p.2 q.2 ∧ Reach1 q₁ q.2))
      (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M initP tInit
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)))
      (simulateQ gd (wireEval R.init (.cons x .nil))) := by
    have hC0 := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit (implA J A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach1 q₁ q.2) (fun v hv => hRinit v hv) hC0
    rw [show (fun v : aIn.denote × R.σ.denote => v) = id from rfl, id_map] at hC1
    exact coup_opt_of_implA A gd hA (hC1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hcPre : ∀ n t snap s, Q_in t → n < q₁ → (Inv1 (n + 1) snap s ∧ Reach1 (n + 1) s) →
      Coup (PreRel R t ws.game ws.cCh (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
          (fun sn pv s' => InvP sn pv s' ∧ ReachP pv s'))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePreP
          (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hPM := phaseOKG_mono w M enc A handlePreP (hfP t ht) snap (ws.game.encQ t) R.handlePre
      (.cons s (.cons (Cd.qenc t) .nil)) id _ (hpre n t snap s ht hn hs.1 hs.2)
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPM (implA J A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (Sum.elim (fun u : Cd.R.denote × R.σ.denote => Reach1 n u.2)
        (fun u : ch.denote × R.π.denote × R.σ.denote => ReachP u.2.1 u.2.2))
      (fun v hv => hRpre n s hn hs.2 t ht v hv) hC0
    rw [show (fun v : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote) => v) =
      id from rfl, id_map] at hC1
    refine coup_opt_of_implA A gd hA (hC1.mono fun p o ho => ?_)
    rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
    · obtain ⟨⟨resp, hp, hdec, hI⟩, hr⟩ := ho; exact ⟨resp, hp, hdec, hI, hr⟩
    · obtain ⟨⟨chBits, hp, hc, hI⟩, hr⟩ := ho; exact ⟨chBits, hp, hc, hI, hr⟩
  have hcCD : ∀ n snap s b, n ≤ q₁ → (Inv1 n snap s ∧ Reach1 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ (Inv2 q₂ p.2 s ∧ Reach2 q₂ s))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M chDoneP tCD snap (ws.cAOut.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))) := by
    intro n snap s b hn hs
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hcd n snap s b hn hs.1 hs.2)
      (implA J A) (answersIn_implA A)
    rw [id_map] at hC0
    exact coup_opt_of_implA A gd hA (hC0.mono fun _ _ hq => ⟨hq.1, hq.2, hRcd n s hn hs.2⟩)
  simp only [TwoStageRAMTransducer.eval1Kernel, wireEval1, withKindFuels2, mkTwoStage,
    simulateQ_bind]
  refine hcInit.bind fun p q hpq => ?_
  rw [hpq.1]
  exact runRAMStage1Loop_coupNQF w M ws.game gd R Q_in _ _ _ _ ws.cCh ws.cAOut
    (fun n snap s => Inv1 n snap s ∧ Reach1 n s)
    (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
    (fun snap pv s => InvP snap pv s ∧ ReachP pv s) q₁ hcPre hcCD (Adv q.1) (hAdv q.1) q₁ p.2 q.2
    le_rfl hpq.2

/-- **`implA` Stage-2 kernel equality for `withKindFuels2 (mkTwoStage …) ksPre ksPost`.** -/
theorem eval2Kernel_eq_phases_kind {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₂ : Nat) (fO : G.Domain → Nat)
    (hfO : ∀ t : G.Domain, Q_in t → fO t ≤ stepFuel w tPost ksPost ws.game t)
    (hRres : ∀ pv s, ReachP pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2)
    (hRpost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2)
    (hres : ∀ snap pv s t y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2))
    (hpost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      PhaseOKG w M enc A handlePostP (fO t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hfin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun snap pv s => InvP snap pv s ∧ ReachP pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    simulateQ (implA J A)
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval2Kernel w M ws mid y q₂) =
      simulateQ (implA J A) (wireEval2 R m y q₂ ws.cAOut.defaultVal) := by
  let gd := liftImpl (implA J A)
  have hA := answersInOpt_liftImpl _ A (answersIn_implA A)
  have hcPost : ∀ n t snap s, Q_in t → n < q₂ → (Inv2 (n + 1) snap s ∧ Reach2 (n + 1) s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (Inv2 n p.2 q.2 ∧ Reach2 n q.2))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePostP
          (stepFuel w tPost ksPost ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hPM := phaseOKG_mono w M enc A handlePostP (hfO t ht) snap (ws.game.encQ t) R.handlePost
      (.cons s (.cons (Cd.qenc t) .nil)) _ _ (hpost n t snap s ht hn hs.1 hs.2)
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPM (implA J A) (answersIn_implA A)
    have hC' := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (fun q : G.Range t × R.σ.denote => Reach2 n q.2)
      (fun v hv => hRpost n s hn hs.2 t ht v hv) hC
    exact coup_opt_of_implA A gd hA (hC'.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hcFin : ∀ n snap s b, n ≤ q₂ → (Inv2 n snap s ∧ Reach2 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M finishP tFin snap
          (ws.cAOut.encode b ++ ws.cIn₂.encode y)))
        (simulateQ gd (wireEval R.finish (.cons s (.cons b (.cons y .nil))))) := by
    intro n snap s b hn hs
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hfin n snap s b y hy hn hs.1 hs.2)
      (implA J A) (answersIn_implA A)
    rw [id_map] at hC; exact coup_opt_of_implA A gd hA hC
  have hCoup : Coup (· = ·)
      (simulateQ gd ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP
        finishP tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval2Kernel w M ws mid y q₂))
      (simulateQ gd (wireEval2 R m y q₂ ws.cAOut.defaultVal)) := by
    rcases mid with ⟨b, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨b', s⟩ | ⟨t', c, pv, s, k'⟩ <;>
      simp only [MidRelQ] at hm
    · obtain ⟨rfl, hI⟩ := hm
      simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, withKindFuels2, mkTwoStage,
        simulateQ_bind, simulateQ_pure, pure_bind]
      have := (hcFin q₂ snap s b le_rfl hI).bind fun p o ho => Coup.pure (R := (· = ·)) ho
      rwa [bind_pure] at this
    · obtain ⟨rfl, hk, hI, ht, hkQ⟩ := hm; obtain rfl := eq_of_heq hk
      have hCR0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
        (hres snap pv s t y ht hy hI.1 hI.2) (implA J A) (answersIn_implA A)
      have hCR1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
        (fun q : G.Range t × R.σ.denote => Reach2 q₂ q.2)
        (fun v hv => hRres pv s hI.2 y hy v hv) hCR0
      have hcRes : Coup
          (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
            ws.game.decR t p.1 = q.1 ∧ (Inv2 q₂ p.2 q.2 ∧ Reach2 q₂ q.2))
          (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M resumeP tRes snap
            (ws.cIn₂.encode y)))
          (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
            wireEval R.resume (.cons s (.cons pv (.cons y .nil))))) :=
        coup_opt_of_implA A gd hA (hCR1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
      simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, withKindFuels2, mkTwoStage,
        simulateQ_bind]
      refine hcRes.bind fun p q hpq => ?_; rw [hpq.1]
      refine (runRAMHandleLoop_coupNQF w M ws.game gd Q_in R.handlePost handlePostP
        (stepFuel w tPost ksPost ws.game) ws.cAOut (fun n snap s => Inv2 n snap s ∧ Reach2 n s) q₂
        hcPost (k q.1) (hkQ q.1) q₂ p.2 q.2 le_rfl hpq.2).bind fun p' q' hpq' => ?_
      rw [hpq'.1]; simp only [simulateQ_pure]
      obtain ⟨m', hm', hI'⟩ := hpq'.2
      have := (hcFin m' p'.2 q'.2 q'.1 hm' hI').bind fun p'' o h'' => Coup.pure (R := (· = ·)) h''
      rwa [bind_pure] at this
  have hK0 := hCoup.eq
  dsimp only [gd] at hK0
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK0
  exact optionT_lift_inj' hK0

end TwoStageKernels

/-- `RAMTwoStageTotalTime` is unchanged by `withKindFuels2` (`rfl`). -/
@[simp] theorem ramTwoStageTotalTime_withKindFuels2 (P : TwoStageRAMTransducer)
    (ksPre ksPost : List Nat) (q T : Nat) :
    RAMTwoStageTotalTime (withKindFuels2 P ksPre ksPost) q T ↔ RAMTwoStageTotalTime P q T :=
  Iff.rfl

end Computational.Proofs.WordRAM.Form1.KindFuelSim2
