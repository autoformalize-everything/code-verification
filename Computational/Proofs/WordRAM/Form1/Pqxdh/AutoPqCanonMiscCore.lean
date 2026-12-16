/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.KindFuelSim2

/-!
# Shared Proof-Compression Core (`AutoPqCanonMiscCore`)

**Not trusted.** Untrusted proof module (`Computational/Proofs/`, `std3` axioms only).
Provides `allGameQueries_mono'` and the `(k, rem)`-indexed 2-stage kernel coupling
(`isGameKindB`, `isQueryBoundP_step_rem`, `MidRelKR`, `kernelSim2Q_withKindFuels2_coupKR`,
`kernelSim2_withKindFuels2_coupKR`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec RAMMacros RAMProgram RAMSnapshot RAMTransducerMid
  TwoStageRAMTransducer TwoStageWireSpec WireCodec evalRAMPhase runRAMHandleLoop runRAMStage1Loop
  stepFuel)
open _root_.ReductionDsl (Comp GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty pqAtomicOps
  pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  coup_opt_of_implA)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel mkTwoStage optionT_lift_inj'
  runRAMHandleLoop_inl' runRAMHandleLoop_inr_succ runRAMHandleLoop_inr_zero runRAMHandleLoop_pure'
  runRAMStage1Loop_inl runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure
  wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero
  wireRun1_pure wireRunFuel wireRunFuel_inl wireRunFuel_inr_succ wireRunFuel_inr_zero
  wireRunFuel_pure)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## §1. `AllGameQueries` Monotonicity & `(k, rem)`-Indexed 2-Stage Kernel Coupling -/

theorem allGameQueries_mono' {κ : Type} {G : OracleSpec κ} {P₁ P₂ : G.Domain → Prop}
    (h : ∀ q, P₁ q → P₂ q) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries P₁ oa → AllGameQueries P₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind]
    rcases q with _ | t
    · exact fun h1 u => ih u (h1 u)
    · exact fun h1 => ⟨h t h1.1, fun u => ih u (h1.2 u)⟩

section AdvGameBoundedCoupling

variable {S_sig : Sig} {O : Ops S_sig} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S_sig T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S_sig G} {rIn ch rIn2 out : Ty S_sig}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]

/-- Predicate on `unifSpec + G` testing whether a right-query has `game.kind t = kk.val`. -/
@[expose] def isGameKindB (game : GameWireCodec G) (kk : Fin 2) : (unifSpec + G).Domain → Prop
  | .inl _ => False
  | .inr t => game.kind t = kk.val

instance (game : GameWireCodec G) (kk : Fin 2) : DecidablePred (isGameKindB game kk) := by
  intro q; cases q <;> unfold isGameKindB <;> infer_instance

theorem isQueryBoundP_step_rem {α : Type} (game : GameWireCodec G)
    (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (t : G.Domain) (mx : G.Range t → OracleComp (unifSpec + G) α) (rem : Fin 2 → ℕ)
    (hrem : ∀ kk : Fin 2, IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx)
      (isGameKindB game kk) (rem kk)) :
    0 < rem ⟨game.kind t, hkind_lt t⟩ ∧ ∀ ans (kk' : Fin 2),
      IsQueryBoundP (mx ans) (isGameKindB game kk')
        (Function.update rem ⟨game.kind t, hkind_lt t⟩
          (rem ⟨game.kind t, hkind_lt t⟩ - 1) kk') := by
  set kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
  have hkk := hrem kk; rw [isQueryBoundP_query_bind_iff] at hkk
  have hP : isGameKindB game kk (.inr t) := rfl
  refine ⟨hkk.1.resolve_left (by simp [hP]), fun ans kk' => ?_⟩
  have hkk' := hrem kk'; rw [isQueryBoundP_query_bind_iff] at hkk'
  by_cases he : kk' = kk
  · subst he; rw [Function.update_self]; simpa [hP] using hkk'.2 ans
  · have hP' : ¬ isGameKindB game kk' (.inr t) := fun h => he (Fin.ext h.symm)
    rw [Function.update_of_ne he]; simpa [hP'] using hkk'.2 ans

private theorem isQueryBoundP_inl_rem {α : Type} (game : GameWireCodec G)
    {u : unifSpec.Domain} {mx : unifSpec.Range u → OracleComp (unifSpec + G) α} {rem : Fin 2 → ℕ}
    (hrem : ∀ kk : Fin 2, IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx)
      (isGameKindB game kk) (rem kk)) (a : unifSpec.Range u) (kk : Fin 2) :
    IsQueryBoundP (mx a) (isGameKindB game kk) (rem kk) := by
  have hk := hrem kk; rw [isQueryBoundP_query_bind_iff] at hk
  simpa [isGameKindB] using hk.2 a

/-- Mid-state coupling relation between `RAMTransducerMid` and `Mid` carrying remaining per-kind
counts `rem : Fin 2 → ℕ` and query-boundedness of the paused adversary continuation. -/
@[expose] def MidRelKR (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (game : GameWireCodec G) (n : ℕ)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G Bool numRegs → Mid G Bool R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ InvD b snap s
  | .paused t snap k, .paused t' _ pv s k' =>
      t = t' ∧ HEq k k' ∧ (game.encQ t).length ≤ n ∧
      ∃ rem : Fin 2 → ℕ,
        InvP rem t snap pv s ∧
        (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ n) (k ans)) ∧
        (∀ ans (kk : Fin 2), IsQueryBoundP (k ans) (isGameKindB game kk) (rem kk))
  | _, _ => False

private theorem runRAMStage1Loop_coupKR (w : ℕ) (M : RAMMacros) (game : GameWireCodec G)
    (hkind_lt : ∀ t : G.Domain, game.kind t < 2) (n : ℕ)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (hPre cdP : RAMProgram numRegs) (tPre : G.Domain → ℕ) (tCD : ℕ)
    (cCh : WireCodec ch.denote) (cA : WireCodec Bool)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (hpre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      game.kind t = kk.val → 0 < rem kk → (game.encQ t).length ≤ n → Inv₁ (k + 1) rem snap s →
      Coup (PreRel R t game cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hPre (tPre t) snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ k rem snap s (b : Bool), Inv₁ k rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          cCh.decodeOut p.1 = c ∧ InvD b p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (game.encQ t).length ≤ n) oa) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : R.σ.denote),
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      Inv₁ k rem snap s →
      Coup (fun p q => p.1 = q.1 ∧ MidRelKR R game n InvD InvP p.2 q.2)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec J) w M hPre tPre cdP tCD game cCh cA
          oa k snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa k s) >>= fun m =>
          simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro k rem snap s _ hInv
    rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd k rem snap s b hInv).bind fun _ _ h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hFit
    intro k rem snap s hrem hInv
    rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]; simp only [simulateQ_bind, bind_assoc]
      exact (Coup.refl _).bind fun a _ hab =>
        hab ▸ ih a (hFit a) k rem snap s (isQueryBoundP_inl_rem game hrem a) hInv
    · cases k with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 rem snap s _ hInv).bind fun _ _ h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ k =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]; simp only [simulateQ_bind, bind_assoc]
        obtain ⟨hpos, hrem_next⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
        let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
        refine (hpre k rem snap s t kk rfl hpos hFit.1 hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨_, hp, hdec, hI⟩ := hpo; rw [hp]; dsimp only; rw [hdec]
          exact ih _ (hFit.2 _) k (Function.update rem kk (rem kk - 1)) p.2 s' (hrem_next _) hI
        · obtain ⟨_, hp, hc, hI⟩ := hpo; rw [hp]; dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hFit.1,
            Function.update rem kk (rem kk - 1), hI, hFit.2, hrem_next⟩

private theorem runRAMHandleLoop_coupKR (w : ℕ) (M : RAMMacros) (game : GameWireCodec G)
    (hkind_lt : ∀ t : G.Domain, game.kind t < 2) (n : ℕ)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    {σ : Ty S_sig} (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (hP : RAMProgram numRegs) (tStep : G.Domain → ℕ) (cA : WireCodec Bool)
    (Inv₂ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → σ.denote → Prop)
    (hstep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      game.kind t = kk.val → 0 < rem kk → (game.encQ t).length ≤ n → Inv₂ (k + 1) rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × σ.denote) =>
          game.decR t p.1 = q.1 ∧ Inv₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval h (.cons s (.cons (Cd.qenc t) .nil)))))
    (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (game.encQ t).length ≤ n) oa) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote),
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      Inv₂ k rem snap s →
      Coup (fun (p : Bool × RAMSnapshot numRegs) (q : Bool × σ.denote) =>
          p.1 = q.1 ∧ ∃ k' rem', Inv₂ k' rem' p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := wireSpec J) w M hP tStep game cA oa k snap))
        (simulateQ gd (wireRunFuel h cA.defaultVal oa k s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro k rem snap s _ hInv
    rw [runRAMHandleLoop_pure', wireRunFuel_pure]; simp only [simulateQ_pure]
    exact Coup.pure ⟨rfl, k, rem, hInv⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hFit
    intro k rem snap s hrem hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl', wireRunFuel_inl]; simp only [simulateQ_bind]
      exact (Coup.refl _).bind fun a _ hab =>
        hab ▸ ih a (hFit a) k rem snap s (isQueryBoundP_inl_rem game hrem a) hInv
    · cases k with
      | zero =>
        rw [runRAMHandleLoop_inr_zero, wireRunFuel_inr_zero]; simp only [simulateQ_pure]
        exact Coup.pure ⟨rfl, 0, rem, hInv⟩
      | succ k =>
        rw [runRAMHandleLoop_inr_succ, wireRunFuel_inr_succ]; simp only [simulateQ_bind]
        obtain ⟨hpos, hrem_next⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
        let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
        refine (hstep k rem snap s t kk rfl hpos hFit.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        exact ih q.1 (hFit.2 q.1) k (Function.update rem kk (rem kk - 1)) p.2 q.2
          (hrem_next q.1) hpq.2

private theorem eval12Kernel_coupKR {w q n : ℕ} {M : RAMMacros}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool} {A : AnsPred J}
    {YOK : rIn2.denote → Prop} (counts : Fin 2 → ℕ)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : ℕ) (ksPre ksPost : List ℕ)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote Unit
      Bool out.denote)
    (hkind_lt : ∀ t : G.Domain, ws.game.kind t < 2)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (ReachD : Bool → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → G.Domain → R.π.denote → R.σ.denote → Prop)
    (Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop)
    (x₁ : rIn.denote)
    (hInit : PhaseOKG w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)
      R.init (.cons x₁ .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ q counts p.2 r.2))
    (rInit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)), Reach₁ q counts v.2)
    (hPre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
      PhaseOKG w M enc A handlePreP (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRel R t ws.game ws.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2) v)
    (hCD : ∀ k rem snap s (b : Bool), Inv₁ k rem snap s → Reach₁ k rem s →
      PhaseOKG w M enc A chDoneP tCD snap (ws.cAOut.encode b)
        R.chDone (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ InvD b p.2 s))
    (rCD : ∀ k rem s (b : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp J A (wireEval R.chDone (.cons s (.cons b .nil))), ReachD b s)
    (hDone : ∀ b snap s, InvD b snap s → ReachD b s → ∀ y, YOK y →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (hRes : ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ y, YOK y →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = r.1 ∧ Inv₂ y q rem p.2 r.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach₂ y q rem v.2)
    (hPost : ∀ y k rem snap s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Inv₂ y (k + 1) rem snap s → Reach₂ y (k + 1) rem s →
      PhaseOKG w M enc A handlePostP (stepFuel w tPost ksPost ws.game t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = r.1 ∧ Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2))
    (rPost : ∀ y k rem s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Reach₂ y (k + 1) rem s →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
        Reach₂ y k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ y k rem s → ∀ b : Bool,
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (ws.game.encQ t).length ≤ n) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB ws.game kk) (counts kk)) :
    let T := withKindFuels2
      (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
        tInit tPre tCD tRes tPost tFin) ksPre ksPost
    let RelMid := MidRelKR R ws.game n
      (fun c snap s => InvD c snap s ∧ ReachD c s)
      (fun rem t snap pv s => InvP rem t snap pv s ∧ ReachP rem t pv s)
    Coup (fun p r => p.1 = r.1 ∧ RelMid p.2 r.2)
      (simulateQ (liftImpl (implA J A)) (T.eval1Kernel w M ws (fun _ => oa) x₁ q))
      (simulateQ (liftImpl (implA J A)) (wireEval1 R (fun _ => oa) x₁ q ws.cAOut.defaultVal)) ∧
    (∀ mid m, RelMid mid m → ∀ y, YOK y →
      simulateQ (implA J A) (T.eval2Kernel w M ws mid y q) =
        simulateQ (implA J A) (wireEval2 R m y q ws.cAOut.defaultVal)) := by
  let T := withKindFuels2
    (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
      tInit tPre tCD tRes tPost tFin) ksPre ksPost
  let Inv₁' := fun k rem snap s => Inv₁ k rem snap s ∧ Reach₁ k rem s
  let InvD' := fun c snap s => InvD c snap s ∧ ReachD c s
  let InvP' := fun rem t snap pv s => InvP rem t snap pv s ∧ ReachP rem t pv s
  let Inv₂' := fun y k rem snap s => Inv₂ y k rem snap s ∧ Reach₂ y k rem s
  let gd := liftImpl (implA J A)
  have hA_opt : AnswersInOpt gd A := answersInOpt_liftImpl _ A (answersIn_implA A)
  have mkId : ∀ {Γ t} {P0 : RAMProgram numRegs} {tf : ℕ} {snap : RAMSnapshot numRegs}
      {inp : List Bool} {c : Comp O J Γ t} {ρ : _root_.ReductionDsl.Env Γ}
      {Rel1 : List Bool × RAMSnapshot numRegs → t.denote → Prop} (Rel2 : _) {Q : t.denote → Prop},
      PhaseOKG w M enc A P0 tf snap inp c ρ id Rel1 →
      (∀ v ∈ gsupp J A (wireEval c ρ), Q v) →
      (∀ p r, Rel1 p r → Q r → Rel2 p r) →
      Coup Rel2 (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M P0 tf snap inp))
        (simulateQ gd (wireEval c ρ)) := by
    intro _ _ _ _ _ _ _ _ _ Rel2 Q hPh hQ hMono
    have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _ Q hQ
      (phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPh (implA J A) (answersIn_implA A))
    rw [show (fun v => v) = id from rfl, id_map] at hC1
    exact coup_opt_of_implA A gd hA_opt (hC1.mono fun p r ⟨h1, h2⟩ => hMono p r h1 h2)
  have mkMap : ∀ {Γ t β} {P0 : RAMProgram numRegs} {tf : ℕ} {snap : RAMSnapshot numRegs}
      {inp : List Bool} {c : Comp O J Γ t} {ρ : _root_.ReductionDsl.Env Γ} {f : t.denote → β}
      {Rel1 : List Bool × RAMSnapshot numRegs → β → Prop} (Rel2 : _) {Q : t.denote → Prop},
      PhaseOKG w M enc A P0 tf snap inp c ρ f Rel1 →
      (∀ v ∈ gsupp J A (wireEval c ρ), Q v) →
      (∀ p r, Rel1 p (f r) → Q r → Rel2 p (f r)) →
      Coup Rel2 (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M P0 tf snap inp))
        (simulateQ gd (f <$> wireEval c ρ)) := by
    intro _ _ _ _ _ _ _ _ _ f _ Rel2 Q hPh hQ hMono
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPh (implA J A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (fun b => ∃ r, f r = b ∧ Q r) (fun v hv => ⟨v, rfl, hQ v hv⟩) hC0
    exact coup_opt_of_implA A gd hA_opt
      (hC1.mono fun p b ⟨h1, r, hr, hq⟩ => hr ▸ hMono p r (hr ▸ h1) hq)
  have mkFin : ∀ {snap : RAMSnapshot numRegs} {s : R.σ.denote} {bb : Bool} {y : rIn2.denote},
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode bb ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons bb (.cons y .nil))) id
        (fun p o => ws.cOut.decodeOut p.1 = o) →
      Coup (· = ·)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M finishP tFin snap
          (ws.cAOut.encode bb ++ ws.cIn₂.encode y)) >>= fun p => pure (ws.cOut.decodeOut p.1))
        (simulateQ gd (wireEval R.finish (.cons s (.cons bb (.cons y .nil))))) := by
    intro _ _ _ _ hPh
    have hC := mkId _ hPh (Q := fun _ => True) (fun _ _ => trivial) (fun _ _ h _ => h)
    have := hC.bind fun _ _ ho => Coup.pure (R := (· = ·)) ho
    rwa [bind_pure] at this
  refine ⟨?_, ?_⟩
  · simp only [TwoStageRAMTransducer.eval1Kernel, wireEval1, withKindFuels2, mkTwoStage,
      simulateQ_bind]
    refine (mkId (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = r.1 ∧ Inv₁' q counts p.2 r.2)
      hInit rInit fun _ _ h hq => ⟨h.1, h.2, hq⟩).bind fun p r hpq => ?_
    exact runRAMStage1Loop_coupKR w M ws.game hkind_lt n gd R handlePreP chDoneP
      (stepFuel w tPre ksPre ws.game) tCD ws.cCh ws.cAOut Inv₁' InvD' InvP'
      (fun k rem snap s t kk hk hr hqn ⟨hI, hR⟩ =>
        mkId (PreRel R t ws.game ws.cCh
            (Inv₁' k (Function.update rem kk (rem kk - 1)))
            (InvP' (Function.update rem kk (rem kk - 1)) t))
          (hPre k rem snap s t kk hk hr hqn hI hR) (rPre k rem s t kk hk hr hqn hR)
          fun _ o ho hq => by
            rcases o with ⟨_, _⟩ | ⟨_, _, _⟩
            · obtain ⟨resp, hp, hdec, hI'⟩ := ho; exact ⟨resp, hp, hdec, hI', hq⟩
            · obtain ⟨chBits, hp, hc, hI'⟩ := ho; exact ⟨chBits, hp, hc, hI', hq⟩)
      (fun k rem snap s bb ⟨hI, hR⟩ =>
        mkId (fun p c => ws.cCh.decodeOut p.1 = c ∧ InvD' bb p.2 s)
          (hCD k rem snap s bb hI hR) (rCD k rem s bb hR) fun _ _ h hq => ⟨h.1, h.2, hq⟩)
      oa hFit q counts p.2 r.2 hrem0 hpq.2
  · intro mid m hm y hy
    have hc2 : Coup (· = ·)
        (simulateQ gd (T.eval2Kernel w M ws mid y q))
        (simulateQ gd (wireEval2 R m y q ws.cAOut.defaultVal)) := by
      rcases mid with ⟨bb, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨bb', s⟩ | ⟨t', c, pv, s, k'⟩
      · simp only [MidRelKR] at hm; obtain ⟨rfl, hI, hR⟩ := hm
        simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, T, withKindFuels2, mkTwoStage,
          simulateQ_bind, simulateQ_pure, pure_bind]
        exact mkFin (hDone bb snap s hI hR y hy)
      · cases hm
      · cases hm
      · simp only [MidRelKR] at hm
        obtain ⟨rfl, hk, _, rem, ⟨hI, hR⟩, hkFit, hkRem⟩ := hm
        obtain rfl := eq_of_heq hk
        simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, T, withKindFuels2, mkTwoStage,
          simulateQ_bind]
        refine (mkMap (fun p r => ws.game.decR t p.1 = r.1 ∧ Inv₂' y q rem p.2 r.2)
          (hRes rem t snap pv s hI hR y hy) (rRes rem t pv s hR y hy)
          fun _ _ h hq => ⟨h.1, h.2, hq⟩).bind fun p r hpq => ?_
        rw [hpq.1]
        refine (runRAMHandleLoop_coupKR w M ws.game hkind_lt n gd R.handlePost handlePostP
          (stepFuel w tPost ksPost ws.game) ws.cAOut (Inv₂' y)
          (fun k₀ rem₀ snap₀ s₀ t₀ kk hk₀ hr₀ hqn₀ ⟨hI₀, hR₀⟩ =>
            mkMap (fun p r => ws.game.decR t₀ p.1 = r.1 ∧
                Inv₂' y k₀ (Function.update rem₀ kk (rem₀ kk - 1)) p.2 r.2)
              (hPost y k₀ rem₀ snap₀ s₀ t₀ kk hk₀ hr₀ hqn₀ hI₀ hR₀)
              (rPost y k₀ rem₀ s₀ t₀ kk hk₀ hr₀ hqn₀ hR₀) fun _ _ h hq => ⟨h.1, h.2, hq⟩)
          (k r.1) (hkFit r.1) q rem p.2 r.2 (hkRem r.1) hpq.2).bind fun p' r' hpq' => ?_
        rw [hpq'.1]; simp only [simulateQ_pure]
        obtain ⟨k', rem', hI', hR'⟩ := hpq'.2
        exact mkFin (hPostFin y k' rem' p'.2 r'.2 hI' hR' r'.1)
    have hEq := hc2.eq
    rw [simulateQ_liftImpl, simulateQ_liftImpl] at hEq
    exact optionT_lift_inj' hEq

end AdvGameBoundedCoupling

section CoupKRBridges

variable {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
  {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}

abbrev arm2TPhase (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I) (w : ℕ)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    {Γ t β} (P : RAMProgram numRegs) (tf : ℕ) (snap : RAMSnapshot numRegs) (inp : List Bool)
    (c : Comp pqAtomicOps (reSampI I f) Γ t) (ρ : _root_.ReductionDsl.Env Γ) (g : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans P tf snap inp c ρ g Rel

/-- **Abstract O(1)-`whnf` `(k, rem)`-indexed `arm2T` → `KernelSim2Q` bridge.** -/
theorem kernelSim2Q_withKindFuels2_coupKR
    (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (Rd' : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn .unit .bool ch rIn2 out)
    (hRd : Rd' = reSampR2 f Rd) (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {Bm w qFuel n : ℕ} (counts : Fin 2 → ℕ)
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (rc : RedCode2) (ksPre ksPost : List ℕ)
    (hkind_lt : ∀ t : G.Domain, wire.game.kind t < 2)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (ReachD : Bool → Rd'.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → Rd'.π.denote → Rd'.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → G.Domain → Rd'.π.denote → Rd'.σ.denote → Prop)
    (Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x₁ : rIn.denote)
    (hInit : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      arm2TPhase B_ws f Ans w enc TR.initP TR.tInit (RAMSnapshot.empty numRegs)
        (wire.cIn₁.encode x₁) Rd'.init (.cons x₁ .nil) id
        (fun p r => wire.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ qFuel counts p.2 r.2))
    (rInit : ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.init (.cons x₁ .nil)),
      Reach₁ qFuel counts v.2)
    (hPre : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
        (wire.game.encQ t).length ≤ n → Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
        arm2TPhase B_ws f Ans w enc TR.handlePreP (stepFuel w TR.tPre TR.tPreK wire.game t)
          snap (wire.game.encQ t) Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRel Rd' t wire.game wire.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
            (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2) v)
    (hCD : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (b : Bool), Inv₁ k rem snap s → Reach₁ k rem s →
        arm2TPhase B_ws f Ans w enc TR.chDoneP TR.tCD snap (wire.cAOut.encode b)
          Rd'.chDone (.cons s (.cons b .nil)) id
          (fun p c => wire.cCh.decodeOut p.1 = c ∧ InvD b p.2 s))
    (rCD : ∀ k rem s (b : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.chDone (.cons s (.cons b .nil))), ReachD b s)
    (hDone : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ b snap s, InvD b snap s → ReachD b s → ∀ y, YOK y →
        arm2TPhase B_ws f Ans w enc TR.finishP TR.tFin snap
          (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id (fun p o => wire.cOut.decodeOut p.1 = o))
    (hRes : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ y, YOK y →
        arm2TPhase B_ws f Ans w enc TR.resumeP TR.tRes snap (wire.cIn₂.encode y)
          Rd'.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
          (fun p r => wire.game.decR t p.1 = r.1 ∧ Inv₂ y qFuel rem p.2 r.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach₂ y qFuel rem v.2)
    (hPost : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
        (wire.game.encQ t).length ≤ n → Inv₂ y (k + 1) rem snap s → Reach₂ y (k + 1) rem s →
        arm2TPhase B_ws f Ans w enc TR.handlePostP (stepFuel w TR.tPost TR.tPostK wire.game t)
          snap (wire.game.encQ t) Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun p r => wire.game.decR t p.1 = r.1 ∧
            Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2))
    (rPost : ∀ y k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → Reach₂ y (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
        Reach₂ y k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ y k rem s → ∀ b : Bool,
        arm2TPhase B_ws f Ans w enc TR.finishP TR.tFin snap
          (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id (fun p o => wire.cOut.decodeOut p.1 = o))
    (hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB wire.game kk) (counts kk))
    (hQW1 : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
      (wireEval1 Rd' (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal))
    (hQW2 : ∀ mid m,
      MidRelKR Rd' wire.game n
        (fun c snap s => InvD c snap s ∧ ReachD c s)
        (fun rem t snap pv s => InvP rem t snap pv s ∧ ReachP rem t pv s) mid m →
      ∀ y, YOK y →
        GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
          (wireEval2 Rd' m y qFuel wire.cAOut.defaultVal)) :
    KernelSim2Q B_ws f Ans Q Rd YOK wire (arm2T Bm w E EC Rd' rc ksPre ksPost) w qFuel oa x₁ := by
  subst hRd
  let _ := (B_ws.reSamp f).domCodec; let _ := (B_ws.reSamp f).pairCodec
  let J := reSampI I f
  obtain ⟨hK₁, hK₂⟩ := eval12Kernel_coupKR (J := J) (A := Ans) (YOK := YOK) counts _ _ _ _ _ _
    _ _ _ _ _ _ ksPre ksPost (reSampR2 f Rd)
    (wire.withBridges (wireBridgeT J) (wireBridgeT J))
    hkind_lt Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ x₁
    hInit rInit hPre rPre hCD rCD hDone hRes rRes hPost rPost hPostFin oa hFit hrem0
  exact ⟨_, hK₁, hQW1, fun mid m hm y hy => ⟨hQW2 mid m hm y hy, hK₂ mid m hm y hy⟩⟩

/-- **Abstract O(1)-`whnf` `(k, rem)`-indexed `arm2T` → `KernelSim2` bridge.** -/
theorem kernelSim2_withKindFuels2_coupKR
    (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (Rd' : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn .unit .bool ch rIn2 out)
    (hRd : Rd' = reSampR2 f Rd) (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {Bm w qFuel n : ℕ} (counts : Fin 2 → ℕ)
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (rc : RedCode2) (ksPre ksPost : List ℕ)
    (hkind_lt : ∀ t : G.Domain, wire.game.kind t < 2)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (ReachD : Bool → Rd'.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → Rd'.π.denote → Rd'.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → G.Domain → Rd'.π.denote → Rd'.σ.denote → Prop)
    (Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x₁ : rIn.denote)
    (hInit : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      arm2TPhase B_ws f Ans w enc TR.initP TR.tInit (RAMSnapshot.empty numRegs)
        (wire.cIn₁.encode x₁) Rd'.init (.cons x₁ .nil) id
        (fun p r => wire.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ qFuel counts p.2 r.2))
    (rInit : ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.init (.cons x₁ .nil)),
      Reach₁ qFuel counts v.2)
    (hPre : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
        (wire.game.encQ t).length ≤ n → Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
        arm2TPhase B_ws f Ans w enc TR.handlePreP (stepFuel w TR.tPre TR.tPreK wire.game t)
          snap (wire.game.encQ t) Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRel Rd' t wire.game wire.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
            (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2) v)
    (hCD : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (b : Bool), Inv₁ k rem snap s → Reach₁ k rem s →
        arm2TPhase B_ws f Ans w enc TR.chDoneP TR.tCD snap (wire.cAOut.encode b)
          Rd'.chDone (.cons s (.cons b .nil)) id
          (fun p c => wire.cCh.decodeOut p.1 = c ∧ InvD b p.2 s))
    (rCD : ∀ k rem s (b : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.chDone (.cons s (.cons b .nil))), ReachD b s)
    (hDone : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ b snap s, InvD b snap s → ReachD b s → ∀ y, YOK y →
        arm2TPhase B_ws f Ans w enc TR.finishP TR.tFin snap
          (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id (fun p o => wire.cOut.decodeOut p.1 = o))
    (hRes : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ y, YOK y →
        arm2TPhase B_ws f Ans w enc TR.resumeP TR.tRes snap (wire.cIn₂.encode y)
          Rd'.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
          (fun p r => wire.game.decR t p.1 = r.1 ∧ Inv₂ y qFuel rem p.2 r.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach₂ y qFuel rem v.2)
    (hPost : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
        (wire.game.encQ t).length ≤ n → Inv₂ y (k + 1) rem snap s → Reach₂ y (k + 1) rem s →
        arm2TPhase B_ws f Ans w enc TR.handlePostP (stepFuel w TR.tPost TR.tPostK wire.game t)
          snap (wire.game.encQ t) Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun p r => wire.game.decR t p.1 = r.1 ∧
            Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2))
    (rPost : ∀ y k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → Reach₂ y (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
        Reach₂ y k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ y k rem s → ∀ b : Bool,
        arm2TPhase B_ws f Ans w enc TR.finishP TR.tFin snap
          (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id (fun p o => wire.cOut.decodeOut p.1 = o))
    (hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB wire.game kk) (counts kk)) :
    KernelSim2 B_ws f Ans Rd YOK wire (arm2T Bm w E EC Rd' rc ksPre ksPost) w qFuel oa x₁ := by
  subst hRd
  let _ := (B_ws.reSamp f).domCodec; let _ := (B_ws.reSamp f).pairCodec
  let J := reSampI I f
  obtain ⟨hK₁, hK₂⟩ := eval12Kernel_coupKR (J := J) (A := Ans) (YOK := YOK) counts _ _ _ _ _ _
    _ _ _ _ _ _ ksPre ksPost (reSampR2 f Rd)
    (wire.withBridges (wireBridgeT J) (wireBridgeT J))
    hkind_lt Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ x₁
    hInit rInit hPre rPre hCD rCD hDone hRes rRes hPost rPost hPostFin oa hFit hrem0
  exact ⟨_, hK₁, hK₂⟩

end CoupKRBridges

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore
