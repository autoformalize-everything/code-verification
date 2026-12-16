/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransferS  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Stateful `primElimL` cap transfer, `WireIso` eval transport, and distributional 2-stage caps (L5)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros OracleRAMTransducer TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec GameWireCodec capDec capQ capQ₀)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction Mid)
open _root_.SignalPqxdh (Primitives PrimQuery PrimBaseSpec primBaseImpl isPrimQuery₀)
open _root_.SignalPqxdh.Security.RAM (cpaWire cpaAdvOf)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primVal primElimL primBaseImpl_inr)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA run_eq_of_implA
  transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2 simulateQ_wireEval1
  simulateQ_wireEval2)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval1_reSampR2 eval2_reSampR2)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval_transport eval1_transport
  eval2_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ capQ_eq_self
  answersInSInv_capChal)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (capChalS)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (coup_implA_witness)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimOnly PrimFree
  simulateQ_capQ_eq_of_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 cpaSplit)

section ElimS

variable {ιX : Type} {X : OracleSpec.{0, 0} ιX} {k : ℕ}

theorem implS_prim_liftTarget_add (P : Primitives) {n : Type → Type} [Monad n] [LawfulMonad n]
    [MonadLiftT ProbComp n] [LawfulMonadLiftT ProbComp n] (Y : QueryImpl X n) :
    ∀ q : PrimQuery, ((primBaseImpl P).liftTarget n + Y) (Sum.inl (Sum.inr q)) =
      pure (primVal P q) := fun q => by
  rw [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseImpl_inr, liftM, monadLift_pure]

private theorem coinUnif_capChalS_of_query {ι : Type} {T : OracleSpec ι}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) (coin : QueryImpl unifSpec (OracleComp T))
    (hcoin : ∀ (n : ℕ) {σ' : Type} (impl' : QueryImpl T (StateT σ' ProbComp)) (b : Fin k → ℕ)
      (s : σ'),
      (simulateQ (AdvTransfer.capChalS ps d impl') (coin n)).run (b, s) =
        (fun p => (p.1, (b, p.2))) <$> (simulateQ impl' (coin n)).run s)
    {σ : Type} (impl : QueryImpl T (StateT σ ProbComp)) (hc : CoinUnif coin impl) :
    CoinUnif coin (AdvTransfer.capChalS ps d impl) := fun n ⟨b, s⟩ => by
  rw [hcoin n impl b s]
  exact ((hc n s).map (fun p => (p.1, (b, p.2)))).trans (by simp [Functor.map_map])

private theorem capChalS_query_uncapped {ι : Type} {T : OracleSpec ι}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) (i : ι) (hps : ∀ j, ps j i = false)
    {σ : Type} (impl : QueryImpl T (StateT σ ProbComp)) (b : Fin k → ℕ) (s : σ) :
    (simulateQ (AdvTransfer.capChalS ps d impl) (query (spec := T) i)).run (b, s) =
      (fun p => (p.1, (b, p.2))) <$> (simulateQ impl (query (spec := T) i)).run s := by
  have hnb : ¬ ∃ j, ps j i = true ∧ (b, s).1 j = 0 := by
    rintro ⟨j, hj, -⟩; rw [hps j] at hj; exact Bool.false_ne_true hj
  have hdec : capDec ps i b = b := funext fun j => by simp [capDec, hps j]
  rw [simulateQ_HasQuery_query, simulateQ_HasQuery_query]
  change (if ∃ j, ps j i = true ∧ (b, s).1 j = 0 then pure (d i, (b, s))
    else (fun p => (p.1, (capDec ps i (b, s).1, p.2))) <$> (impl i).run (b, s).2) =
    (fun p => (p.1, (b, p.2))) <$> (impl i).run s
  simp [hnb, hdec]

theorem coinUnif_capChalS_prim0
    (ps : Fin k → ℕ ⊕ PrimQuery → Bool) (d : (i : ℕ ⊕ PrimQuery) → PrimBaseSpec.Range i)
    (hps : ∀ j n, ps j (Sum.inl n) = false)
    {σ : Type} (impl : QueryImpl PrimBaseSpec (StateT σ ProbComp))
    (hc : CoinUnif (fun n => query (spec := PrimBaseSpec) (Sum.inl n)) impl) :
    CoinUnif (fun n => query (spec := PrimBaseSpec) (Sum.inl n))
      (AdvTransfer.capChalS ps d impl) :=
  coinUnif_capChalS_of_query ps d _ (fun n _ impl' b s =>
    capChalS_query_uncapped ps d (Sum.inl n) (fun j => hps j n) impl' b s) impl hc

theorem coinUnif_capChalS_primL
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool)
    (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hps : ∀ j n, ps j (Sum.inl (Sum.inl n)) = false)
    {σ : Type} (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp))
    (hc : CoinUnif (fun n => query (spec := PrimBaseSpec + X) (Sum.inl (Sum.inl n))) impl) :
    CoinUnif (fun n => query (spec := PrimBaseSpec + X) (Sum.inl (Sum.inl n)))
      (AdvTransfer.capChalS ps d impl) :=
  coinUnif_capChalS_of_query ps d _ (fun n _ impl' b s =>
    capChalS_query_uncapped ps d (Sum.inl (Sum.inl n)) (fun j => hps j n) impl' b s) impl hc

theorem runEqD_capQ_primElim (P : Primitives)
    {Good₁ Good₂ : ImplClass (PrimBaseSpec + X)} {α : Type}
    {X₀ Z Y : OracleComp (PrimBaseSpec + X) α}
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool) (b : Fin k → ℕ)
    (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hXZ : RunEqD Good₁ X₀ Z)
    (hcl : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s,
      Good₂ σ impl s → Good₁ _ (AdvTransfer.capChalS ps d impl) (b, s))
    (hprim : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s,
      Good₂ σ impl s → ∀ q : PrimQuery, impl (Sum.inl (Sum.inr q)) = pure (primVal P q))
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j))
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP Z (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) Z) (fun i => ps j i = true) (b j))
    (hZY : RunEqD Good₂ Z Y) :
    RunEqD Good₂ (capQ ps b d X₀) Y := by
  intro σ impl s hg
  have h1 : (simulateQ impl (capQ ps b d X₀)).run s =ᵈ
      (simulateQ impl (capQ ps b d Z)).run s := by
    rw [AdvTransfer.run_simulateQ_capQ, AdvTransfer.run_simulateQ_capQ]
    exact (hXZ _ _ _ (hcl σ impl s hg)).map _
  have h2 : (simulateQ impl (capQ ps b d Z)).run s = (simulateQ impl Z).run s :=
    congrArg (fun z => z.run s)
      (simulateQ_capQ_eq_of_primElim P impl (hprim σ impl s hg) ps b d hsplit Z hP hE)
  rw [h2] at h1; exact h1.trans (hZY σ impl s hg)

end ElimS

section ReSampBounds

theorem runEqD2_reSampR2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (f : SampFn I)
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T} {YOK : rIn2.denote → Prop}
    (hc₁ : ∀ impl, Good₁ impl → ∀ n, simulateQ impl (I.fwdU n) =ᵈ $[0..n])
    (hc₂ : ∀ σ impl s, Good₂ σ impl s → CoinUnif (fun n => I.fwdU n) impl)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (fuel₁ fuel₂ : ℕ) (dflt : aOut.denote) :
    RunEqD2 Good₁ Good₂ YOK
      ((reSampR2 f R).eval1 Adv x fuel₁ dflt) (fun m y => (reSampR2 f R).eval2 m y fuel₂ dflt)
      (R.eval1 Adv x fuel₁ dflt) (fun m y => R.eval2 m y fuel₂ dflt) := by
  intro impl hg₁ β Φ hΦ
  have h1 := (eval1_reSampR2 f hf R Adv x fuel₁ dflt).probComp impl (hc₁ impl hg₁)
  refine EvalDistEq.bind h1 fun o => hΦ o.1 _ _ fun y _ => ?_
  exact RunEqD.of_DEqS (eval2_reSampR2 f hf R o.2 y fuel₂ dflt) hc₂

end ReSampBounds

section OneStageWire

theorem runEqD_of_kernel_wire {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    {Good : ImplClass T'} (R : CostedReduction O J G Cd rIn aIn aOut out)
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge) (Ans : AnsPred J)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA J Ans)
        (Rram.evalKernel wd M (wt.withBridge (wireBridgeT J)) Adv x qFuel) =
      simulateQ (implA J Ans) (wireRedR R Adv x))
    (hG : ∀ σ (chal : QueryImpl T' (StateT σ ProbComp)) s, Good σ chal s →
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge J) Ans Inv ∧ Inv s) :
    RunEqD Good (Rram.eval wd M wt Adv x qFuel) (R.eval Adv x) :=
  RunEqD.of_run_eq fun σ chal s hg => by
    obtain ⟨Inv, hA, hs⟩ := hG σ chal s hg
    rw [eval_transport e Rram wd M wt (wireBridgeT J) Adv x qFuel
      (fun q => by rw [hcompat q, wireBridgeT_toQueryImpl])]
    exact transducer_eval_eq_stateful_of_kernel R Rram wd M (wt.withBridge (wireBridgeT J))
      (wireBridgeT_toQueryImpl J) Ans Adv x qFuel hK chal Inv hA s hs

end OneStageWire

section TwoStageDist

theorem bind_run'_evalDistEq_of_coup_implA {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [OracleSpec.AnswerMeasure spec']
    {σ : Type} (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Inv : σ → Prop) (hA : AnswersInSInv impl A Inv) {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (s : σ) (hs : Inv s) (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, Rel a b → f a =ᵈ g b) :
    ((simulateQ impl X).run' s >>= f) =ᵈ ((simulateQ impl Y).run' s >>= g) := by
  obtain ⟨Z, hZX, hZY, hZR⟩ := coup_implA_witness A impl Inv hA hC s hs
  let D : OracleComp spec' γ := (simulateQ impl X).run' s >>= f
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ),
      (simulateQ impl Z0).run' s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D h := fun _ _ => by
    rw [StateT.run'_eq, bind_map_left, bind_map_left]; rfl
  rw [hrw X f, hrw Y g, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  obtain ⟨a, b, hzo, hrel⟩ := hZR z hz; simp only [hzo, Option.map_some, Option.elim_some]
  exact hfg a b hrel

theorem transducer2_wire_capQ_runEqD2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {w : Nat} {M : RAMMacros} {A : AnsPred J} {YOK : rIn2.denote → Prop} {k : ℕ}
    {Good₁ : QueryImpl T' ProbComp → Prop} {Good₂ : ImplClass T'}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Rram : TwoStageRAMTransducer)
    (e₁ : WireIso (wireSpec J) S₁) (e₂ : WireIso (wireSpec J) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ T' rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote
      out.denote)
    (hc₁ : BridgeCompatJ e₁ ws.bridge₁) (hc₂ : BridgeCompatJ e₂ ws.bridge₂)
    (RelMid : MainSecurity.RAMTransducerMid G aOut.denote Rram.r →
      Mid G aOut.denote R.π.denote R.σ.denote ch.denote → Prop)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (hK₁ : Coup (fun p q => p.1 = q.1 ∧ RelMid p.2 q.2)
      (simulateQ (liftImpl (implA J A))
        (Rram.eval1Kernel w M (ws.withBridges (wireBridgeT J) (wireBridgeT J)) Adv x q₁))
      (simulateQ (liftImpl (implA J A)) (wireEval1 R Adv x q₁ ws.cAOut.defaultVal)))
    (hK₂ : ∀ mid m, RelMid mid m → ∀ y, YOK y →
      simulateQ (implA J A)
          (Rram.eval2Kernel w M (ws.withBridges (wireBridgeT J) (wireBridgeT J)) mid y q₂) =
        simulateQ (implA J A) (wireEval2 R m y q₂ ws.cAOut.defaultVal))
    (ps : Fin k → ι' → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g x, A g x (J.dec g x (d (J.enc g x))))
    (hG₁ : ∀ impl, Good₁ impl → ∀ g x u, u ∈ support (impl (J.enc g x)) → A g x (J.dec g x u))
    (hG₂ : ∀ σ (impl₂ : QueryImpl T' (StateT σ ProbComp)) s, Good₂ σ impl₂ s →
      ∃ Inv, AnswersInSInv (capChalS ps d impl₂ ∘ₛ wireBridge J) A Inv ∧ Inv (b₂, s))
    (hY₁ : ∀ j, IsQueryBoundP (R.eval1 Adv x q₁ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j, IsQueryBoundP (R.eval2 m y q₂ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₂ j)) :
    RunEqD2 Good₁ Good₂ YOK
      (capQ ps b₁ d (Rram.eval1 w M ws Adv x q₁))
      (fun mid y => capQ ps b₂ d (Rram.eval2 w M ws mid y q₂))
      (R.eval1 Adv x q₁ ws.cAOut.defaultVal)
      (fun m y => R.eval2 m y q₂ ws.cAOut.defaultVal) := by
  intro impl hg₁ β Φ hΦ
  have hev₁ := eval1_transport e₁ (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
    (R := Rram) (wd := w) (M := M) (w := ws)
    (fun q => by rw [hc₁ q, wireBridgeT_toQueryImpl]) Adv x q₁
  have hev₂ : ∀ mid y, Rram.eval2 w M ws mid y q₂ =
      Rram.eval2 w M (ws.withBridges (wireBridgeT J) (wireBridgeT J)) mid y q₂ := fun mid y =>
    eval2_transport e₂ (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
      (R := Rram) (wd := w) (M := M) (w := ws)
      (fun q => by rw [hc₂ q, wireBridgeT_toQueryImpl]) mid y q₂
  simp only [hev₁, hev₂]
  let ws' := ws.withBridges (wireBridgeT J) (wireBridgeT J)
  have hA₁ := answersInSInv_capChal ps d impl A hd (hG₁ impl hg₁)
  have hL : simulateQ impl (capQ ps b₁ d (Rram.eval1 w M ws' Adv x q₁)) =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge J)
        (Rram.eval1Kernel w M ws' Adv x q₁)).run' b₁ := by
    rw [simulateQ_capQ, QueryImpl.simulateQ_compose]
    change (simulateQ (capChal ps d impl) (simulateQ ws'.bridge₁.toQueryImpl
      (Rram.eval1Kernel w M ws' Adv x q₁))).run' b₁ = _
    dsimp only [ws', MainSecurity.TwoStageWireSpec.withBridges]; rw [wireBridgeT_toQueryImpl]
  have hR : simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal) =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge J)
        (wireEval1 R Adv x q₁ ws.cAOut.defaultVal)).run' b₁ := by
    conv_lhs => rw [← capQ_eq_self ps b₁ d _ hY₁]
    rw [simulateQ_capQ, QueryImpl.simulateQ_compose, simulateQ_wireEval1]
  rw [hL, hR]
  refine bind_run'_evalDistEq_of_coup_implA A _ (fun _ => True) hA₁ hK₁ b₁ trivial _ _
    fun p q hpq => ?_
  rw [hpq.1]; refine hΦ q.1 _ _ fun y hy => RunEqD.of_run_eq fun σ impl₂ s hg₂ => ?_
  obtain ⟨Inv, hA₂, hs⟩ := hG₂ σ impl₂ s hg₂
  refine QueryCapTransferS.simulateQ_capQ_run_eq_of_stateful ps b₂ d impl₂ _ _ s ?_ (hY₂ q.2 y hy)
  have hRun := run_eq_of_implA A (capChalS ps d impl₂ ∘ₛ wireBridge J) Inv hA₂
    ws'.cOut.defaultVal (hK₂ p.2 q.2 hpq.2 y hy) (b₂, s) hs
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun
  change (simulateQ (capChalS ps d impl₂) (simulateQ ws'.bridge₂.toQueryImpl
    (Rram.eval2Kernel w M ws' p.2 y q₂))).run (b₂, s) = _
  dsimp only [ws', MainSecurity.TwoStageWireSpec.withBridges]; rwa [wireBridgeT_toQueryImpl]

@[simp] theorem cpaSplit_cpaAdvOf_choose {ιG : Type} {G' : OracleSpec ιG} (w : Nat)
    (R : TwoStageRAMTransducer) (g : GameWireCodec G') (A : OracleComp (unifSpec + G') Bool)
    (q q_prim : Nat) :
    cpaSplit <$> (cpaAdvOf w R g A q q_prim).choose =
      capQ₀ ![isPrimQuery₀] ![q_prim]
        (R.eval1 w RAMMacros.none (cpaWire g) (fun _ => A) () q) := by
  simp [cpaAdvOf, cpaSplit]

end TwoStageDist

end Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS
