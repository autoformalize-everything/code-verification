/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq/PrgEq/FsCongr/Fig8Congr/SessCongr appear in public signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import SessionRAMReds/SessPrimArgs/runAdv/runCoin/runAdv2/runCoin2 appear in public signatures
import Computational.Proofs.WordRAM.Form1.AdvTransfer

/-!
# Unconditional `AdvEq` / `PrgEq` congruence of `SessionRAMReds.toMaps`

Untrusted, proofs only. Proves unconditionally that `runRAMHandleLoop`, `evalKernel`,
`eval12Kernel`, `capQ` (with uncapped coins), `runAdv`, `runCoin`, `runAdv2`, `runCoin2`,
and `R.toMaps` preserve `MapsCongr.AdvEq` (`ReSampDist.DEqS`) / `PrgEq`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoVerification.E2E.RAM (Fig8RAMReds FsRAMReds SessPrimArgs SessionRAMReds advCls advDflt
  advWire advWire2 coinCls coinDflt coinWire coinWire2 fsQ runAdv runCoin runAdv2 runCoin2)
open MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec capDec capQ evalRAMPhase
  runRAMHandleLoop runRAMStage1Loop stepFuel)
open MainSecurity.RAMBound (unifBridge)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Fig8Congr FsCongr SessCongr advCoin
  advEqW_true_iff)

namespace Computational.Proofs.WordRAM.Session.ToMapsCongr

/-! ## 1. Constant-bind absorption on `$[0..u]` -/

private theorem uniformFin_bind_const {β : Type} (u : ℕ) (y : β) :
    (($[0..u] : ProbComp (Fin (u + 1))) >>= fun _ => (pure y : ProbComp β)) =ᵈ
      (pure y : ProbComp β) := by
  let : MeasurableSpace β := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_const _ _)

/-! ## 2. 1-Stage `runRAMHandleLoop` and `evalKernel` preserve `AdvEq` -/

section OneStage

private inductive S1State (aOut : Type) (r : Nat) (σ : Type) : Type
  | halted (b : aOut) (snap : RAMSnapshot r) (s : σ)
  | live (fuel : Nat) (snap : RAMSnapshot r) (s : σ)

private def s1Extract {aOut : Type} {r : Nat} {σ : Type} :
    aOut × S1State aOut r σ → (aOut × RAMSnapshot r) × σ
  | (_, .halted b snap s) => ((b, snap), s)
  | (a, .live _ snap s) => ((a, snap), s)

section S1Helpers

variable {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {aOut : Type}
  [∀ t, Inhabited (G.Range t)]
  [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
  {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
  (game : GameWireCodec G) (cAOut : WireCodec aOut)

private def s1LoopImpl {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + G) (StateT (S1State aOut r σ) ProbComp)
  | .inl u => fun
      | .halted b snap s => (fun v => (v, .halted b snap s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      | .live fuel snap s =>
          (fun p => (p.1, .live fuel snap p.2)) <$> (simulateQ impl (advCoin W_chal u)).run s
  | .inr t => fun
      | .halted b snap s => pure (default, .halted b snap s)
      | .live 0 snap s => pure (default, .halted cAOut.defaultVal snap s)
      | .live (fuel' + 1) snap s =>
          (fun p => (game.decR t p.1.1, .live fuel' p.1.2 p.2)) <$>
            (simulateQ impl (evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap
              (game.encQ t))).run s

private theorem coinUnif_s1LoopImpl {σ : Type}
    {impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)}
    (hc : CoinUnif (advCoin W_chal) impl) :
    CoinUnif (advCoin G) (s1LoopImpl w M handleP tStep game cAOut impl) := by
  intro n st
  rw [show advCoin G n = liftM ((unifSpec + G).query (.inl n)) from rfl, simulateQ_spec_query]
  rcases st with ⟨b, snap, s⟩ | ⟨fuel, snap, s⟩
  · exact EvalDistEq.rfl
  · simpa [s1LoopImpl, StateT.run, Functor.map_map] using
      (hc n s).map (fun p => (p.1, S1State.live fuel snap p.2))

private theorem s1LoopImpl_halted {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (b : aOut) (snap : RAMSnapshot r) (s : σ) :
    s1Extract <$> (simulateQ (s1LoopImpl w M handleP tStep game cAOut impl) oa).run
        (.halted b snap s) =ᵈ
      (pure ((b, snap), s) : ProbComp ((aOut × RAMSnapshot r) × σ)) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [s1Extract]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rcases q with u | t
    · dsimp only [s1LoopImpl, StateT.run]; rw [bind_map_left, map_bind]
      exact (EvalDistEq.rfl.bind fun v => ih v).trans (uniformFin_bind_const u _)
    · dsimp only [s1LoopImpl, StateT.run]; rw [pure_bind]; exact ih default

private theorem s1LoopImpl_live {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot r) (s : σ) :
    s1Extract <$> (simulateQ (s1LoopImpl w M handleP tStep game cAOut impl) oa).run
        (.live fuel snap s) =ᵈ
      (simulateQ impl
        (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap)).run s := by
  induction oa using OracleComp.inductionOn generalizing fuel snap s with
  | pure b => simp [runRAMHandleLoop, s1Extract]
  | query_bind q k ih =>
    rcases q with u | t
    · rw [runRAMHandleLoop, construct_query_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      dsimp only [s1LoopImpl, StateT.run]; rw [bind_map_left, map_bind]
      exact EvalDistEq.rfl.bind fun p => ih p.1 fuel snap p.2
    · cases fuel with
      | zero =>
        rw [runRAMHandleLoop, construct_query_bind]
        simp only [simulateQ_pure, StateT.run_pure, simulateQ_bind, StateT.run_bind,
          simulateQ_spec_query]
        dsimp only [s1LoopImpl, StateT.run]; rw [pure_bind]
        exact s1LoopImpl_halted w M handleP tStep game cAOut impl (k default) cAOut.defaultVal snap s
      | succ fuel' =>
        rw [runRAMHandleLoop, construct_query_bind]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        dsimp only [s1LoopImpl, StateT.run]; rw [bind_map_left, map_bind]
        exact EvalDistEq.rfl.bind fun p => ih (game.decR t p.1.1) fuel' p.1.2 p.2

end S1Helpers

theorem runRAMHandleLoop_advEq {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {oa₁ oa₂ : OracleComp (unifSpec + G) aOut} (h : AdvEq oa₁ oa₂)
    (fuel : Nat) (snap : RAMSnapshot r) :
    AdvEq (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa₁ fuel snap)
      (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa₂ fuel snap) := by
  intro σ impl hc s
  have hrun := (h _ (s1LoopImpl w M handleP tStep game cAOut impl)
    (coinUnif_s1LoopImpl w M handleP tStep game cAOut hc) (.live fuel snap s)).map s1Extract
  exact (s1LoopImpl_live w M handleP tStep game cAOut impl oa₁ fuel snap s).symm.trans
    (hrun.trans (s1LoopImpl_live w M handleP tStep game cAOut impl oa₂ fuel snap s))

theorem evalKernel_advEq {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (wt : TransducerWireSpec G W_chal T In aIn aOut Out)
    {A₁ A₂ : aIn → OracleComp (unifSpec + G) aOut} (hA : ∀ a, AdvEq (A₁ a) (A₂ a))
    (x : In) (qFuel : Nat) :
    AdvEq (R.evalKernel wd M wt A₁ x qFuel) (R.evalKernel wd M wt A₂ x qFuel) := by
  unfold OracleRAMTransducer.evalKernel
  refine (DEqS.refl _).bind fun p₀ => ?_
  exact (runRAMHandleLoop_advEq wd M R.handleP (stepFuel wd R.tStep R.tStepK wt.game) wt.game
    wt.cAOut (hA (wt.cAIn.decodeOut p₀.1)) qFuel p₀.2).bind fun _ => DEqS.refl _

end OneStage

/-! ## 3. 2-Stage `eval1Kernel >>= eval2Kernel` preserves `AdvEq` -/

section TwoStage

private inductive S2State (Out : Type) (r : Nat) (σ : Type) : Type
  | halted (out : Out) (s : σ)
  | stage1 (fuel : Nat) (snap : RAMSnapshot r) (s : σ)
  | stage2 (fuel : Nat) (snap : RAMSnapshot r) (s : σ)

section S2Helpers

variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
  {In₁ Ch In₂ aIn aOut Out : Type}
  [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
  (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
  (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out) (x₂ : In₂)

private def s2Finish {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (b : aOut) (snap : RAMSnapshot R.r) (s : σ) : ProbComp (Out × σ) :=
  (fun p => (wt.cOut.decodeOut p.1.1, p.2)) <$>
    (simulateQ impl (evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap
      (wt.cAOut.encode b ++ wt.cIn₂.encode x₂))).run s

private def s2Done1 {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (b : aOut) (snap : RAMSnapshot R.r) (s : σ) : ProbComp (Out × σ) := do
  let p ← (simulateQ impl
    (evalRAMPhase (spec := W_chal) wd M R.chDoneP R.tCD snap (wt.cAOut.encode b))).run s
  s2Finish R wd M wt x₂ impl b p.1.2 p.2

private def s2Post {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)) :
    aOut × S2State Out R.r σ → ProbComp (Out × σ)
  | (_, .halted out s) => pure (out, s)
  | (b, .stage1 _ snap s) => s2Done1 R wd M wt x₂ impl b snap s
  | (b, .stage2 _ snap s) => s2Finish R wd M wt x₂ impl b snap s

private def s2PostRun (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + W_chal) Out := do
  let (b, snap₂) ← runRAMHandleLoop (W_chal := W_chal) wd M R.handlePostP
    (stepFuel wd R.tPost R.tPostK wt.game) wt.game wt.cAOut oa fuel snap
  let (outBits, _) ← evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap₂
    (wt.cAOut.encode b ++ wt.cIn₂.encode x₂)
  pure (wt.cOut.decodeOut outBits)

private def s2Stage12Run (qFuel₂ : Nat) (oa : OracleComp (unifSpec + G) aOut)
    (fuel : Nat) (snap : RAMSnapshot R.r) : OracleComp (unifSpec + W_chal) Out := do
  let r ← runRAMStage1Loop (W_chal₁ := W_chal) wd M R.handlePreP
    (stepFuel wd R.tPre R.tPreK wt.game) R.chDoneP R.tCD wt.game wt.cCh wt.cAOut oa fuel snap
  R.eval2Kernel wd M wt r.2 x₂ qFuel₂

variable [∀ t, Inhabited (G.Range t)] (qFuel₂ : Nat)

private def s2LoopImpl {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + G) (StateT (S2State Out R.r σ) ProbComp)
  | .inl u => fun
      | .halted out s => (fun v => (v, .halted out s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      | .stage1 fuel snap s =>
          (fun p => (p.1, .stage1 fuel snap p.2)) <$> (simulateQ impl (advCoin W_chal u)).run s
      | .stage2 fuel snap s =>
          (fun p => (p.1, .stage2 fuel snap p.2)) <$> (simulateQ impl (advCoin W_chal u)).run s
  | .inr t => fun
      | .halted out s => pure (default, .halted out s)
      | .stage1 0 snap s =>
          (fun p => (default, .halted p.1 p.2)) <$>
            s2Done1 R wd M wt x₂ impl wt.cAOut.defaultVal snap s
      | .stage1 (fuel' + 1) snap s => do
          let p ← (simulateQ impl (evalRAMPhase (spec := W_chal) wd M R.handlePreP
            (stepFuel wd R.tPre R.tPreK wt.game t) snap (wt.game.encQ t))).run s
          match p.1.1 with
          | true :: _ =>
              let r ← (simulateQ impl (evalRAMPhase (spec := W_chal) wd M R.resumeP R.tRes p.1.2
                (wt.cIn₂.encode x₂))).run p.2
              pure (wt.game.decR t r.1.1, .stage2 qFuel₂ r.1.2 r.2)
          | false :: respBits => pure (wt.game.decR t respBits, .stage1 fuel' p.1.2 p.2)
          | [] => pure (wt.game.decR t [], .stage1 fuel' p.1.2 p.2)
      | .stage2 0 snap s =>
          (fun p => (default, .halted p.1 p.2)) <$>
            s2Finish R wd M wt x₂ impl wt.cAOut.defaultVal snap s
      | .stage2 (fuel' + 1) snap s =>
          (fun p => (wt.game.decR t p.1.1, .stage2 fuel' p.1.2 p.2)) <$>
            (simulateQ impl (evalRAMPhase (spec := W_chal) wd M R.handlePostP
              (stepFuel wd R.tPost R.tPostK wt.game t) snap (wt.game.encQ t))).run s

private theorem coinUnif_s2LoopImpl {σ : Type}
    {impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)}
    (hc : CoinUnif (advCoin W_chal) impl) :
    CoinUnif (advCoin G) (s2LoopImpl R wd M wt x₂ qFuel₂ impl) := by
  intro n st
  rw [show advCoin G n = liftM ((unifSpec + G).query (.inl n)) from rfl, simulateQ_spec_query]
  rcases st with ⟨out, s⟩ | ⟨fuel, snap, s⟩ | ⟨fuel, snap, s⟩
  · exact EvalDistEq.rfl
  · simpa [s2LoopImpl, StateT.run, Functor.map_map] using
      (hc n s).map (fun p => (p.1, S2State.stage1 fuel snap p.2))
  · simpa [s2LoopImpl, StateT.run, Functor.map_map] using
      (hc n s).map (fun p => (p.1, S2State.stage2 fuel snap p.2))

private theorem s2LoopImpl_halted {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (out : Out) (s : σ) :
    ((simulateQ (s2LoopImpl R wd M wt x₂ qFuel₂ impl) oa).run (.halted out s) >>=
        s2Post R wd M wt x₂ impl) =ᵈ
      (pure (out, s) : ProbComp (Out × σ)) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp [s2Post]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
    rcases q with u | t
    · dsimp only [s2LoopImpl, StateT.run]; rw [bind_map_left]
      exact (EvalDistEq.rfl.bind fun v => ih v).trans (uniformFin_bind_const u _)
    · dsimp only [s2LoopImpl, StateT.run]; rw [pure_bind]; exact ih default

private theorem s2LoopImpl_stage2 {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot R.r) (s : σ) :
    ((simulateQ (s2LoopImpl R wd M wt x₂ qFuel₂ impl) oa).run (.stage2 fuel snap s) >>=
        s2Post R wd M wt x₂ impl) =ᵈ
      (simulateQ impl (s2PostRun R wd M wt x₂ oa fuel snap)).run s := by
  induction oa using OracleComp.inductionOn generalizing fuel snap s with
  | pure b => simp [s2PostRun, runRAMHandleLoop, s2Post, s2Finish, map_eq_bind_pure_comp]
  | query_bind q k ih =>
    rcases q with u | t
    · have hrhs : s2PostRun R wd M wt x₂ (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel snap =
          (advCoin W_chal u >>= fun r => s2PostRun R wd M wt x₂ (k r) fuel snap) := by
        unfold s2PostRun; rw [runRAMHandleLoop, construct_query_bind, bind_assoc]; rfl
      rw [hrhs, simulateQ_bind, StateT.run_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
      dsimp only [s2LoopImpl, StateT.run]; rw [bind_map_left]
      exact EvalDistEq.rfl.bind fun p => ih p.1 fuel snap p.2
    · cases fuel with
      | zero =>
        have hrhs : (simulateQ impl (s2PostRun R wd M wt x₂
              (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 snap)).run s =
            s2Finish R wd M wt x₂ impl wt.cAOut.defaultVal snap s := by
          unfold s2PostRun; rw [runRAMHandleLoop, construct_query_bind]
          simp [s2Finish, map_eq_bind_pure_comp]
        rw [hrhs]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        dsimp only [s2LoopImpl, StateT.run]; rw [bind_map_left]
        refine (EvalDistEq.rfl.bind fun (p : Out × σ) =>
          s2LoopImpl_halted R wd M wt x₂ qFuel₂ impl (k default) p.1 p.2).trans ?_
        simp
      | succ fuel' =>
        have hrhs : s2PostRun R wd M wt x₂ (liftM ((unifSpec + G).query (.inr t)) >>= k)
              (fuel' + 1) snap =
            (evalRAMPhase (spec := W_chal) wd M R.handlePostP
                (stepFuel wd R.tPost R.tPostK wt.game t) snap (wt.game.encQ t) >>= fun r =>
              s2PostRun R wd M wt x₂ (k (wt.game.decR t r.1)) fuel' r.2) := by
          unfold s2PostRun; rw [runRAMHandleLoop, construct_query_bind, bind_assoc]; rfl
        rw [hrhs, simulateQ_bind, StateT.run_bind]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        dsimp only [s2LoopImpl, StateT.run]; rw [bind_map_left]
        exact EvalDistEq.rfl.bind fun p => ih (wt.game.decR t p.1.1) fuel' p.1.2 p.2

private theorem s2LoopImpl_stage1 {σ : Type}
    (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot R.r) (s : σ) :
    ((simulateQ (s2LoopImpl R wd M wt x₂ qFuel₂ impl) oa).run (.stage1 fuel snap s) >>=
        s2Post R wd M wt x₂ impl) =ᵈ
      (simulateQ impl (s2Stage12Run R wd M wt x₂ qFuel₂ oa fuel snap)).run s := by
  induction oa using OracleComp.inductionOn generalizing fuel snap s with
  | pure b =>
    simp [s2Stage12Run, runRAMStage1Loop, TwoStageRAMTransducer.eval2Kernel, s2Post, s2Done1,
      s2Finish, map_eq_bind_pure_comp]
  | query_bind q k ih =>
    rcases q with u | t
    · have hrhs : s2Stage12Run R wd M wt x₂ qFuel₂
            (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel snap =
          (advCoin W_chal u >>= fun r => s2Stage12Run R wd M wt x₂ qFuel₂ (k r) fuel snap) := by
        unfold s2Stage12Run; rw [runRAMStage1Loop, construct_query_bind, bind_assoc]; rfl
      rw [hrhs, simulateQ_bind, StateT.run_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
      dsimp only [s2LoopImpl, StateT.run]; rw [bind_map_left]
      exact EvalDistEq.rfl.bind fun p => ih p.1 fuel snap p.2
    · cases fuel with
      | zero =>
        have hrhs : (simulateQ impl (s2Stage12Run R wd M wt x₂ qFuel₂
              (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 snap)).run s =
            s2Done1 R wd M wt x₂ impl wt.cAOut.defaultVal snap s := by
          unfold s2Stage12Run; rw [runRAMStage1Loop, construct_query_bind]
          simp [TwoStageRAMTransducer.eval2Kernel, s2Done1, s2Finish, map_eq_bind_pure_comp]
        rw [hrhs]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        dsimp only [s2LoopImpl, StateT.run]; rw [bind_map_left]
        refine (EvalDistEq.rfl.bind fun (p : Out × σ) =>
          s2LoopImpl_halted R wd M wt x₂ qFuel₂ impl (k default) p.1 p.2).trans ?_
        simp
      | succ fuel' =>
        have hrhs : (simulateQ impl (s2Stage12Run R wd M wt x₂ qFuel₂
              (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) snap)).run s =
            ((simulateQ impl (evalRAMPhase (spec := W_chal) wd M R.handlePreP
                (stepFuel wd R.tPre R.tPreK wt.game t) snap (wt.game.encQ t))).run s >>= fun p =>
              match p.1.1 with
              | true :: _ =>
                (simulateQ impl (evalRAMPhase (spec := W_chal) wd M R.resumeP R.tRes p.1.2
                    (wt.cIn₂.encode x₂))).run p.2 >>= fun r =>
                  (simulateQ impl (s2PostRun R wd M wt x₂ (k (wt.game.decR t r.1.1)) qFuel₂
                    r.1.2)).run r.2
              | false :: respBits =>
                (simulateQ impl (s2Stage12Run R wd M wt x₂ qFuel₂ (k (wt.game.decR t respBits))
                  fuel' p.1.2)).run p.2
              | [] =>
                (simulateQ impl (s2Stage12Run R wd M wt x₂ qFuel₂ (k (wt.game.decR t []))
                  fuel' p.1.2)).run p.2) := by
          conv_lhs =>
            unfold s2Stage12Run
            rw [runRAMStage1Loop, construct_query_bind, bind_assoc, simulateQ_bind, StateT.run_bind]
          refine bind_congr fun ⟨⟨bits, snap'⟩, s'⟩ => ?_
          rcases bits with _ | ⟨hd, tl⟩
          · rfl
          · cases hd
            · rfl
            · dsimp only [TwoStageRAMTransducer.eval2Kernel, s2PostRun]
              rw [pure_bind, simulateQ_bind, StateT.run_bind]
        rw [hrhs]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        dsimp only [s2LoopImpl, StateT.run]; rw [bind_assoc]
        refine EvalDistEq.rfl.bind fun ⟨⟨bits, snap'⟩, s'⟩ => ?_
        rcases bits with _ | ⟨hd, tl⟩
        · rw [pure_bind]; exact ih (wt.game.decR t []) fuel' snap' s'
        · cases hd
          · rw [pure_bind]; exact ih (wt.game.decR t tl) fuel' snap' s'
          · rw [bind_assoc]; refine EvalDistEq.rfl.bind fun r => ?_
            rw [pure_bind]
            exact s2LoopImpl_stage2 R wd M wt x₂ qFuel₂ impl (k (wt.game.decR t r.1.1)) qFuel₂
              r.1.2 r.2

end S2Helpers

theorem eval12Kernel_advEq {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {T : OracleSpec ιT} {In₁ Ch In₂ aIn aOut Out : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out)
    {A₁ A₂ : aIn → OracleComp (unifSpec + G) aOut} (hA : ∀ a, AdvEq (A₁ a) (A₂ a))
    (x₁ : In₁) (x₂ : In₂) (qFuel₁ qFuel₂ : Nat) :
    AdvEq
      (do
        let r ← R.eval1Kernel wd M wt A₁ x₁ qFuel₁
        R.eval2Kernel wd M wt r.2 x₂ qFuel₂)
      (do
        let r ← R.eval1Kernel wd M wt A₂ x₁ qFuel₁
        R.eval2Kernel wd M wt r.2 x₂ qFuel₂) := by
  unfold TwoStageRAMTransducer.eval1Kernel
  simp only [bind_assoc]
  refine (DEqS.refl _).bind fun p₀ => fun σ impl hc s => ?_
  have hrun := EvalDistEq.bind
    (hA (wt.cAIn.decodeOut p₀.1) _ (s2LoopImpl R wd M wt x₂ qFuel₂ impl)
      (coinUnif_s2LoopImpl R wd M wt x₂ qFuel₂ hc) (.stage1 qFuel₁ p₀.2 s))
    fun z => EvalDistEq.refl (s2Post R wd M wt x₂ impl z)
  exact (s2LoopImpl_stage1 R wd M wt x₂ qFuel₂ impl _ qFuel₁ p₀.2 s).symm.trans
    (hrun.trans (s2LoopImpl_stage1 R wd M wt x₂ qFuel₂ impl _ qFuel₁ p₀.2 s))

end TwoStage

/-! ## 4. Bridge, `capQ`, and `SessPrimArgs` simulations preserve `AdvEq` / `=ᵈ` -/

section Transfer

private theorem unifBridge_advEq {ιW : Type} {W_chal : OracleSpec ιW} {α : Type}
    {X₁ X₂ : OracleComp (unifSpec + W_chal) α} (h : AdvEq X₁ X₂) :
    AdvEq (simulateQ (unifBridge W_chal).toQueryImpl X₁)
      (simulateQ (unifBridge W_chal).toQueryImpl X₂) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact h σ (impl ∘ₛ (unifBridge W_chal).toQueryImpl)
    (fun n s' => by rw [QueryImpl.simulateQ_compose]; exact hc n s') s

theorem capQ_advEq {ιW : Type} {W_chal : OracleSpec ιW} {k : ℕ} {α : Type}
    (ps : Fin k → ℕ ⊕ ιW → Bool) (hps : ∀ j u, ps j (.inl u) = false)
    (b : Fin k → ℕ) (d : (i : ℕ ⊕ ιW) → (unifSpec + W_chal) i)
    {X₁ X₂ : OracleComp (unifSpec + W_chal) α} (h : AdvEq X₁ X₂) :
    AdvEq (capQ ps b d X₁) (capQ ps b d X₂) := by
  intro σ impl hc s
  rw [run_simulateQ_capQ, run_simulateQ_capQ]
  refine (h _ (capChalS ps d impl) (fun n bs => ?_) (b, s)).map (fun p => (p.1, p.2.2))
  rw [show advCoin W_chal n = liftM ((unifSpec + W_chal).query (.inl n)) from rfl,
    simulateQ_spec_query]
  have hnb : ¬ ∃ j, ps j (.inl n) = true ∧ bs.1 j = 0 := by
    rintro ⟨j, hj, _⟩; rw [hps j n] at hj; exact Bool.false_ne_true hj
  have hdec : capDec ps (.inl n) bs.1 = bs.1 := funext fun j => by simp [capDec, hps j n]
  dsimp only [capChalS, StateT.run]; simp only [hnb, ↓reduceIte, hdec]
  have hc' := hc n bs.2
  rw [show advCoin W_chal n = liftM ((unifSpec + W_chal).query (.inl n)) from rfl,
    simulateQ_spec_query] at hc'
  simpa [StateT.run, Functor.map_map] using hc'.map (fun p => (p.1, (bs.1, p.2)))

theorem simAdv_advEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    {X₁ X₂ : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α} (h : AdvEq X₁ X₂) :
    AdvEq (simulateQ (P.simAdv W) X₁) (simulateQ (P.simAdv W) X₂) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact h σ (impl ∘ₛ P.simAdv W)
    (fun n s' => by rw [QueryImpl.simulateQ_compose]; exact hc n s') s

theorem simCoin_deq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) {α : Type}
    {X₁ X₂ : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α} (h : AdvEq X₁ X₂) :
    simulateQ P.simCoin X₁ =ᵈ simulateQ P.simCoin X₂ :=
  DEqS.probComp h P.simCoin fun n => by
    rw [show advCoin (sessPrimSpec ℓ Pt) n =
      liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl n)) from rfl,
      simulateQ_spec_query, ProbComp.uniformFin_def]
    exact EvalDistEq.rfl

end Transfer

/-! ## 5. `runAdv`, `runCoin`, `runAdv2`, `runCoin2`, and `sessCongr_of_toMaps` -/

section Maps

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

theorem runAdv_advEq {ι ιW : Type} {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In) (dA : aIn) (w qF qOut c : ℕ)
    (R : OracleRAMTransducer)
    {A₁ A₂ : aIn → OracleComp (unifSpec + G) Bool} (hA : ∀ a, AdvEq (A₁ a) (A₂ a)) (x : In) :
    AdvEq (runAdv P W g dIn dA w qF qOut c R A₁ x) (runAdv P W g dIn dA w qF qOut c R A₂ x) :=
  simAdv_advEq P W (capQ_advEq (advCls ℓ Pt ιW) (fun _ _ => rfl) ![qOut, c] (advDflt ℓ Pt W)
    (unifBridge_advEq (evalKernel_advEq R w RAMMacros.none (advWire ℓ Pt W g dIn dA) hA x qF)))

theorem runCoin_deq {ι : Type} {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)]
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G)
    {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In) (dA : aIn) (w qF c : ℕ)
    (R : OracleRAMTransducer)
    {A₁ A₂ : aIn → OracleComp (unifSpec + G) Bool} (hA : ∀ a, AdvEq (A₁ a) (A₂ a)) (x : In) :
    runCoin P g dIn dA w qF c R A₁ x =ᵈ runCoin P g dIn dA w qF c R A₂ x :=
  simCoin_deq P (capQ_advEq (coinCls ℓ Pt) (fun _ _ => rfl) ![c] (coinDflt ℓ Pt)
    (unifBridge_advEq (evalKernel_advEq R w RAMMacros.none (coinWire ℓ Pt g dIn dA) hA x qF)))

theorem runAdv2_advEq {ι ιW : Type} {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In) (dA : aIn) (w qF qOut c : ℕ)
    (R : TwoStageRAMTransducer)
    {A₁ A₂ : aIn → OracleComp (unifSpec + G) Bool} (hA : ∀ a, AdvEq (A₁ a) (A₂ a)) (x : In) :
    AdvEq (runAdv2 P W g dIn dA w qF qOut c R A₁ x) (runAdv2 P W g dIn dA w qF qOut c R A₂ x) := by
  unfold runAdv2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
  dsimp only [advWire2]; rw [← simulateQ_bind, ← simulateQ_bind]
  exact simAdv_advEq P W (capQ_advEq (advCls ℓ Pt ιW) (fun _ _ => rfl) ![qOut, c] (advDflt ℓ Pt W)
    (unifBridge_advEq
      (eval12Kernel_advEq R w RAMMacros.none (advWire2 ℓ Pt W g dIn dA) hA x () qF qF)))

theorem runCoin2_deq {ι : Type} {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)]
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G)
    {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In) (dA : aIn) (w qF c : ℕ)
    (R : TwoStageRAMTransducer)
    {A₁ A₂ : aIn → OracleComp (unifSpec + G) Bool} (hA : ∀ a, AdvEq (A₁ a) (A₂ a)) (x : In) :
    runCoin2 P g dIn dA w qF c R A₁ x =ᵈ runCoin2 P g dIn dA w qF c R A₂ x := by
  unfold runCoin2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
  dsimp only [coinWire2]; rw [← simulateQ_bind, ← simulateQ_bind]
  exact simCoin_deq P (capQ_advEq (coinCls ℓ Pt) (fun _ _ => rfl) ![c] (coinDflt ℓ Pt)
    (unifBridge_advEq
      (eval12Kernel_advEq R w RAMMacros.none (coinWire2 ℓ Pt g dIn dA) hA x () qF qF)))

private theorem raEq {ι ιW : Type} {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In) (dA : aIn) (w qF qOut c : ℕ)
    (R : OracleRAMTransducer) {A₁ A₂ : OracleComp (unifSpec + G) Bool}
    (h : AdvEqW (fun _ _ => True) A₁ A₂) (x : In) :
    AdvEq (runAdv P W g dIn dA w qF qOut c R (fun _ => A₁) x)
      (runAdv P W g dIn dA w qF qOut c R (fun _ => A₂) x) :=
  runAdv_advEq P W g dIn dA w qF qOut c R (fun _ => advEqW_true_iff.mp h) x

private theorem raW {ι ιW : Type} {G : OracleSpec ι} [∀ t, Inhabited (G.Range t)]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    {In aIn : Type} [BitCodec In] [BitCodec aIn] (dIn : In) (dA : aIn) (w qF qOut c : ℕ)
    (R : OracleRAMTransducer) {A₁ A₂ : OracleComp (unifSpec + G) Bool}
    (h : AdvEqW (fun _ _ => True) A₁ A₂) (x : In) :
    AdvEqW (fun _ _ => True) (runAdv P W g dIn dA w qF qOut c R (fun _ => A₁) x)
      (runAdv P W g dIn dA w qF qOut c R (fun _ => A₂) x) :=
  (raEq P W g dIn dA w qF qOut c R h x).toAdvEqW

theorem fsCongr_of_toMaps (R : FsRAMReds) (P : SessPrimArgs ℓ Pt) (w qR qep : ℕ) :
    FsCongr qR (R.toMaps P w qR qep) where
  pubRed {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  prgRedZero _ _ {_ _} _ h rc := runCoin2_deq P _ rc () _ _ _ _ (fun _ => advEqW_true_iff.mp h) rc
  multiRed _ {_ _} _ h :=
    (runAdv2_advEq P _ _ () () _ _ _ _ _ (fun _ => advEqW_true_iff.mp h) ()).toAdvEqW
  slotSaltRed _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  lSaltRed {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  slotWireRed _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  lWireRed {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  prgRedAuth _ _ {_ _} _ h rc := runCoin2_deq P _ rc () _ _ _ _ (fun _ => advEqW_true_iff.mp h) rc
  multiRedAuth _ {_ _} _ h :=
    (runAdv2_advEq P _ _ () () _ _ _ _ _ (fun _ => advEqW_true_iff.mp h) ()).toAdvEqW

theorem fig8Congr_of_toMaps (R : Fig8RAMReds) (P : SessPrimArgs ℓ Pt) (w q qe : ℕ) :
    Fig8Congr qe q (R.toMaps P w q qe) where
  challSim {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  privRedB _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  redCKAAuth _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  redPRNGAuth _ _ _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  redFSAuth _ _ _ _ _ _ _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  redCKAPriv _ _ _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  redCKAPrivU _ _ _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  redPRNGPriv _ _ _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  redFSPriv _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  redFSPrivCoin _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()

/-- **`SessCongr` holds unconditionally at the adversary maps of every Session RAM bundle.** -/
theorem sessCongr_of_toMaps (R : SessionRAMReds) (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) :
    SessCongr qep q (R.toMaps P w q qep) where
  fs := fsCongr_of_toMaps R.fs P w (fsQ q) (qep + 1)
  fig8 := fig8Congr_of_toMaps R.fig8 P w q (qep + 1)
  spkLeakRedU {_ _} h := runAdv_advEq P _ _ () (0 : BitVec 256) _ _ _ _ _ h ()
  challSimDF {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  B_cka2 _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  B_prng2 _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  B_fs2 _ _ _ _ _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  B_cka3 _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  B_prng3 _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  B_fs3 _ _ _ _ _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()
  B_cka_u _ _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  B_prng_u _ _ _ _ _ {_ _} _ h := raEq P _ _ () () _ _ _ _ _ h ()
  B_fs_u _ _ _ _ _ _ _ _ _ {_ _} _ h := raW P _ _ () () _ _ _ _ _ h ()

end Maps

end Computational.Proofs.WordRAM.Session.ToMapsCongr
