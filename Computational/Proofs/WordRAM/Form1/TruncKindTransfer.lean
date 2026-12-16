/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.LiftCapTransfer2  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.KindFuelSim  -- proof-setup: allow-public-import withKindFuels and PhaseOKG appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.QueryCountSim  -- proof-setup: allow-public-import transitive signature types

/-!
# Fuel-truncated adversary transfer and `withKindFuels` kernel bridge (`TruncKindTransfer`, SC1)

Untrusted, proofs only. Provides `truncGame` (truncating an adversary tree after `fuel` `.inr` game
queries), its kernel invariance (`evalKernel_truncGame`), query-bound / `AllGameQueries` facts,
and `withKindFuels_compileRedB_kernel_eq_of_phases`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.TruncKindTransfer

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot GameWireCodec WireCodec
  OracleRAMTransducer TransducerWireSpec runRAMHandleLoop stepFuel)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB AllGameQueries)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindFuelSim (kernel_eq_phasesR_qIn_kind)

section TruncGame

variable {ιG α : Type} {G : OracleSpec ιG}

/-- Truncate `oa : OracleComp (unifSpec + G) α` after `fuel` `.inr` game queries (returning
`pure dflt` on exhaustion, while forwarding `.inl` coin queries without consuming fuel). -/
@[expose] def truncGame (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ℕ → OracleComp (unifSpec + G) α :=
  OracleComp.construct
    (C := fun _ => ℕ → OracleComp (unifSpec + G) α)
    (fun b _ => pure b)
    (fun q _ rec fuel =>
      match q with
      | .inl u =>
          (liftM ((unifSpec + G).query (.inl u)) :
            OracleComp (unifSpec + G) (unifSpec.Range u)) >>= fun r => rec r fuel
      | .inr t =>
          match fuel with
          | 0 => pure dflt
          | fuel' + 1 =>
              (liftM ((unifSpec + G).query (.inr t)) :
                OracleComp (unifSpec + G) (G.Range t)) >>= fun r => rec r fuel')
    oa

/-- **`evalKernel` is unchanged under `truncGame` at `qFuel`.** -/
theorem evalKernel_truncGame {ιW ιT : Type} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TransducerWireSpec G W_chal T In aIn α Out)
    (Adv : aIn → OracleComp (unifSpec + G) α) (x : In) (qFuel : Nat) :
    Rram.evalKernel wd M w (fun a => truncGame w.cAOut.defaultVal (Adv a) qFuel) x qFuel =
      Rram.evalKernel wd M w Adv x qFuel := by
  have hLoop : ∀ (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (snap : RAMSnapshot Rram.r),
      runRAMHandleLoop (W_chal := W_chal) wd M Rram.handleP
          (stepFuel wd Rram.tStep Rram.tStepK w.game) w.game w.cAOut
          (truncGame w.cAOut.defaultVal oa fuel) fuel snap =
        runRAMHandleLoop (W_chal := W_chal) wd M Rram.handleP
          (stepFuel wd Rram.tStep Rram.tStepK w.game) w.game w.cAOut oa fuel snap := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b => intro _ _; simp [truncGame, runRAMHandleLoop]
    | query_bind q mx ih =>
      intro fuel snap; rcases q with u | t
      · simp only [truncGame, runRAMHandleLoop, construct_query_bind]
        exact bind_congr fun r => ih r fuel snap
      · cases fuel with
        | zero => simp [truncGame, runRAMHandleLoop]
        | succ fuel' =>
          simp only [truncGame, runRAMHandleLoop, construct_query_bind]
          exact bind_congr fun p => ih (w.game.decR t p.1) fuel' p.2
  unfold OracleRAMTransducer.evalKernel
  exact bind_congr fun ⟨_, snap₀⟩ => by dsimp only; rw [hLoop]

/-- **`truncGame` makes at most `fuel` game queries.** -/
theorem isQueryBoundP_truncGame_isRight (dflt : α) (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) :
    IsQueryBoundP (truncGame dflt oa fuel) (fun q => q.isRight = true) fuel := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure b => simp [truncGame]
  | query_bind q mx ih =>
    rcases q with u | t
    · change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>=
        fun r => truncGame dflt (mx r) fuel) _ fuel
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun r => by simpa using ih r fuel⟩
    · cases fuel with
      | zero => simp [truncGame]
      | succ fuel' =>
        change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>=
          fun r => truncGame dflt (mx r) fuel') _ (fuel' + 1)
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (Nat.succ_pos _), fun r => by simpa using ih r fuel'⟩

/-- **`truncGame` preserves `AllGameQueries`.** -/
theorem allGameQueries_truncGame {Q_in : G.Domain → Prop} (dflt : α)
    {oa : OracleComp (unifSpec + G) α} (hG : AllGameQueries Q_in oa) (fuel : ℕ) :
    AllGameQueries Q_in (truncGame dflt oa fuel) := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure b => simp [truncGame, AllGameQueries]
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · simp only [truncGame, AllGameQueries, construct_query_bind]
      exact fun r => ih r (hG r) fuel
    · cases fuel with
      | zero => simp [truncGame, AllGameQueries]
      | succ fuel' =>
        simp only [truncGame, AllGameQueries, construct_query_bind]
        exact ⟨hG.1, fun r => ih r (hG.2 r) fuel'⟩

end TruncGame

/-- **`implA` wire-kernel equality for `withKindFuels (compileRedB B w E EC R rc) ks`** from
per-query handle fuel `fS t ≤ stepFuel …` (`KindFuelSim.kernel_eq_phasesR_qIn_kind`). -/
theorem withKindFuels_compileRedB_kernel_eq_of_phases {S : Sig} {O : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) (ks : List Nat)
    (ws : TransducerWireSpec G (wireSpec J) T' rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel B rc.init R.init)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOKG w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel B rc.fin R.finish) snap
        (ws.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    simulateQ (implA J A)
        ((withKindFuels (compileRedB B w E EC R rc) ks).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA J A) (wireRedR R Adv x) :=
  kernel_eq_phasesR_qIn_kind R w M enc A Q_in _ _ _ _ _ _ ks ws InvN Reach x qFuel fS hfS
    hRinit hRstep hinit hstep hfin Adv hQ hG (implA J A) (answersIn_implA A)

end Computational.Proofs.WordRAM.Form1.TruncKindTransfer
