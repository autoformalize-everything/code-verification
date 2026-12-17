/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Transducer  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseFromSpec

/-!
# Form-1 bridge: phase halting from the T1 phase obligation `PhaseOK` (`PhaseOKHalts`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PhaseOKHalts

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot ramLoad ramRunPhase
  wordsFor Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_of_compOK_eq)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK obind_map_det blockSpec_supp)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_halts)
open OracleComp OracleSpec

theorem mem_support_sim_map_some {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α β : Type} (k : α → β)
    (X : OracleComp spec (Option α)) (b : β) :
    some b ∈ support (simulateQ impl (Option.map k <$> X)) ↔
      ∃ a, some a ∈ support (simulateQ impl X) ∧ k a = b := by
  rw [simulateQ_map, support_map]
  exact ⟨fun ⟨o, ho, he⟩ => by rcases o with _ | a; cases he; exact ⟨a, ho, Option.some_inj.mp he⟩,
    fun ⟨a, ha, h⟩ => ⟨some a, ha, by simp [h]⟩⟩

theorem none_mem_support_sim_map {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α β : Type} (k : α → β)
    (X : OracleComp spec (Option α)) :
    none ∈ support (simulateQ impl (Option.map k <$> X)) ↔ none ∈ support (simulateQ impl X) := by
  rw [simulateQ_map, support_map]
  exact ⟨fun ⟨o, ho, he⟩ => (by rcases o with _ | _; exact ho; cases he),
    fun h => ⟨none, h, rfl⟩⟩

theorem phase3_sim_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS hw : Nat} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := spec) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + spec) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := spec) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop)
    (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := spec) w M p (lP + lB) lS PreS PostS tS (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w M p fuel snap bs)),
      ∃ z, some z ∈ support (simulateQ impl Fz) ∧
        o = some (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2)) ∧
        (haltCfg w ptr len (gS z.2)).time ≤ tP + tB + tS + 1 + hw := by
  have hB0 : BlockSpec (spec := spec) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by rw [Nat.zero_add]; exact blockSpec_supp hB
  have hPB := BlockSpec.seq (blockSpec_supp hP) hB0
    (by rintro c c' - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hS0 : BlockSpec (spec := spec) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp; rcases o with _ | z; cases he; cases he
    exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz)
    (by rintro c ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det Fz Prod.snd gS)
  have hsim : ∀ c', some c' ∈ support (simulateQ impl (Option.map (gS ∘ Prod.snd) <$> Fz)) →
      ∃ z, some z ∈ support (simulateQ impl Fz) ∧ gS z.2 = c' := fun c' hc' =>
    (mem_support_sim_map_some impl _ Fz c').mp hc'
  intro o ho
  obtain ⟨c', hc', -, rfl, htime⟩ := ramRunPhase_sim_halts impl w M p fuel snap bs hload hBlk
    (c0 := c0) rfl ptr len hhalt ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => let ⟨z, hz, h⟩ := hsim c' hc'; h ▸ hfit z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (fun c' hc' => let ⟨z, hz, h⟩ := hsim c' hc'; h ▸ hwords z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega) (o := o) ho
  obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact ⟨z, hz, rfl, htime⟩

section CompOKPhase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- Shared no-fault and value-support extraction from `simulateQ_of_compOK_eq`. -/
theorem compOK_sim_noFault_and_val {ι' : Type} {spec' : OracleSpec ι'}
    {V : Type} {α : Type} {Fz : OracleComp (unifSpec + wireSpec I) (Option (V × α))}
    {W : OracleComp (unifSpec + wireSpec I) V}
    {impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')}
    (hEq : Option.map Prod.fst <$> simulateQ impl Fz = some <$> simulateQ impl W) :
    none ∉ support (simulateQ impl Fz) ∧
      ∀ z, some z ∈ support (simulateQ impl Fz) → z.1 ∈ support (simulateQ impl W) := by
  refine ⟨fun hn => ?_, fun z hz => ?_⟩
  · have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ impl Fz) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  · have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ impl Fz) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨v, hv, he⟩ := h1; cases he; exact hv

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem answersIn_implWhere (Ans : AnsPred I)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    AnswersIn (implWhere (spec := wireSpec I) P) Ans := by
  intro g x y hy; simp only [implWhere, support_map, Set.mem_image] at hy
  obtain ⟨⟨y', hy'⟩, -, rfl⟩ := hy; exact hPA g x y' hy'

theorem phaseOK_where_halts (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  simp only [supportWhere_eq_support_simulateQ]
  let impl := implWhere (spec := wireSpec I) P
  have hA := answersIn_implWhere Ans P hPA
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ, hB⟩ := hok ρ hb
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hB.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2
      (hB.post (gP c0) ⟨hP1, hpre, hfits⟩ z.2 (by rw [support_map]; exact ⟨some z, hz, rfl⟩)).1.1
      (hJ (gP c0) ⟨hpre, hfits⟩ z.1 z.2 hz)
  obtain ⟨hnn, hval⟩ := compOK_sim_noFault_and_val
    (simulateQ_of_compOK_eq impl Ans hA cm ρ (F (gP c0)) (hEqA (gP c0)))
  intro o ho
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts impl w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt hF hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho
  exact ⟨_, _, rfl, by omega, z.1, hval z hz, (hsufz z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz)).2.2.2⟩

end CompOKPhase

end Computational.Proofs.WordRAM.Form1.PhaseOKHalts
