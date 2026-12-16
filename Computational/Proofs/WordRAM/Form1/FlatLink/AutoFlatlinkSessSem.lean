/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import restrictAnsPred, specAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import AdvQueryNextCfg, RAMKindBudgetAt, advContOfCfg, advQueryCont, RAMPhaseHaltsFlat, ramRunHaltsFlat, bankSz appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import ModelPrimBundle, simMPrimAdv appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose

/-!
# Shared Semantic Step-Classification & Loop-Commutation Library (`AutoFlatlinkSessSem`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Consolidates `ramStepWithin` query/rand/deterministic step classifiers and
`runRAM*Loop`/`simMPrimAdv`/`restrictAns*` commutation lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget simMPrimAdv)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep RAMTransducerMid ShortAnsAt ansBudgetSum evalOracleRAM evalRAMPhase
  packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt supportAnsAt
  unpackWords wordsFor)
open SessionPrim (sessPrimImpl)
open _root_.SignalPqxdh (primImpl)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt
  supportAnsAt_subset_support unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (AdvQueryNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (RAMKindBudgetAt
  advContOfCfg advQueryCont)

/-! ## §1. Polymorphic `ramStepWithin` Step Classifiers -/

theorem ramStepWithin_query_classify {ιS : Type} (sp : OracleSpec ιS)
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : sp.Domain → ℕ} {c : RAMCfg r}
    {ptr len outR outLen : Fin r}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hNoFault : RAMStep.fault ∉ supportAnsAt (spec := sp) ansB
      (ramStepWithin (spec := sp) w RAMMacros.none T p c)) :
    ∃ (_ : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
      (_ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
      (q : sp.Domain) (rem : List Bool),
      BitCodec.decode (α := sp.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) ∧
      ∀ (ans : sp.Range q), ShortAnsAt sp ansB q ans →
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', sp.Range q')
        let ws := packBits w bits
        let c' := AdvQueryNextCfg (G := sp) w c ptr len outR outLen q ans
        Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ T ∧
        RAMStep.next c' ∈ supportAnsAt (spec := sp) ansB
          (ramStepWithin (spec := sp) w RAMMacros.none T p c) := by
  have hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
    by_contra hN; apply hNoFault; unfold ramStepWithin; rw [hp]
    simp [ramInstrPreCost, show ¬ c.time + (1 + wordsFor w (c.data.regs len)) ≤ T by omega, supportAnsAt]
  have hPre' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
  have hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
    by_contra hN; apply hNoFault; unfold ramStepWithin ramStep; rw [hp]
    simp [ramInstrPreCost, hPre', hN, supportAnsAt]
  cases hDec : BitCodec.decode (α := sp.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
  | none =>
      exfalso; apply hNoFault; unfold ramStepWithin ramStep; rw [hp]
      simp [ramInstrPreCost, hPre', hFit, hDec, supportAnsAt]
  | some qrem =>
      rcases qrem with ⟨q, rem⟩
      refine ⟨hPre, hFit, q, rem, rfl, fun ans hSh => ?_⟩
      let mkC (a : sp.Range q) := AdvQueryNextCfg (G := sp) w c ptr len outR outLen q a
      have hStepEq : ramStepWithin (spec := sp) w RAMMacros.none T p c =
          (liftM (OracleSpec.query (spec := unifSpec + sp) (.inr q)) >>= fun a =>
            let bits := BitCodec.encode (⟨q, a⟩ : Σ q', sp.Range q')
            if Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) then
              if (mkC a).time ≤ T then pure (RAMStep.next (mkC a)) else pure RAMStep.fault
            else pure RAMStep.fault) := by
        unfold ramStepWithin ramStep; rw [hp]
        dsimp only [ramInstrPreCost, mkC, AdvQueryNextCfg]
        simp only [hPre', ↓reduceIte, hFit, hDec, bind_assoc]
        refine bind_congr fun a => ?_
        split_ifs <;> simp_all [pure_bind, Finset.union_assoc]
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', sp.Range q')
      let ws := packBits w bits
      have hIn : (if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
          if (mkC ans).time ≤ T then RAMStep.next (mkC ans) else RAMStep.fault else RAMStep.fault) ∈
          supportAnsAt (spec := sp) ansB (ramStepWithin (spec := sp) w RAMMacros.none T p c) := by
        rw [hStepEq]; unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
        refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ?_⟩
        · simp only [restrictAnsAt, map_eq_bind_pure_comp]
          exact (mem_support_bind_iff _ _ _).2 ⟨⟨ans, hSh⟩, by simp, by simp⟩
        · dsimp only [bits, ws, mkC]; split_ifs <;> simp [simulateQ_pure]
      by_cases hF : Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length)
      · by_cases hT : (mkC ans).time ≤ T
        · simp only [hF, hT, ↓reduceIte] at hIn; exact ⟨hF.1, hF.2, hT, hIn⟩
        · simp only [hF, hT, ↓reduceIte] at hIn; exact False.elim (hNoFault hIn)
      · simp only [hF, ↓reduceIte] at hIn; exact False.elim (hNoFault hIn)

theorem ramStepWithin_rand_classify {ιS : Type} (sp : OracleSpec ιS)
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : sp.Domain → ℕ} {c : RAMCfg r} {dst lim : Fin r}
    (hp : p[c.pc]? = some (.rand dst lim))
    (hNoFault : RAMStep.fault ∉ supportAnsAt (spec := sp) ansB
      (ramStepWithin (spec := sp) w RAMMacros.none T p c)) :
    let c1 := fun v : Fin (c.data.regs lim + 1) =>
      ({ c with pc := c.pc + 1, data := c.data.set dst v.val, time := c.time + 1 } : RAMCfg r)
    c.time + 1 ≤ T ∧
    (∀ v : Fin (c.data.regs lim + 1),
      Fits w v.val ∧ RAMStep.next (c1 v) ∈ supportAnsAt (spec := sp) ansB
        (ramStepWithin (spec := sp) w RAMMacros.none T p c)) ∧
    (∀ {ιS' : Type} (sp' : OracleSpec ιS')
      [BitCodec sp'.Domain] [BitCodec (Σ q : sp'.Domain, sp'.Range q)],
      ramStepWithin (spec := sp') w RAMMacros.none T p c =
        (liftM (OracleSpec.query (spec := unifSpec + sp') (.inl (c.data.regs lim))) >>= fun v =>
          pure (RAMStep.next (c1 v)))) := by
  intro c1
  have hPre : c.time + 1 ≤ T := by
    by_contra hN; apply hNoFault; unfold ramStepWithin; rw [hp]
    simp [ramInstrPreCost, show ¬ c.time + 1 ≤ T by omega, supportAnsAt]
  have hRaw : ∀ {ιS' : Type} (sp' : OracleSpec ιS')
      [BitCodec sp'.Domain] [BitCodec (Σ q : sp'.Domain, sp'.Range q)],
      ramStepWithin (spec := sp') w RAMMacros.none T p c =
        (liftM (OracleSpec.query (spec := unifSpec + sp') (.inl (c.data.regs lim))) >>= fun v =>
          if Fits w v.val then pure (RAMStep.next (c1 v)) else pure RAMStep.fault) := by
    intro _ sp' _ _; unfold ramStepWithin ramStep; rw [hp]
    simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
    exact bind_congr fun v => by split_ifs <;> simp only [pure_bind, hPre, ↓reduceIte, c1]
  have hAll : ∀ v : Fin (c.data.regs lim + 1),
      Fits w v.val ∧ RAMStep.next (c1 v) ∈ supportAnsAt (spec := sp) ansB
        (ramStepWithin (spec := sp) w RAMMacros.none T p c) := fun v => by
    have hIn : (if Fits w v.val then RAMStep.next (c1 v) else RAMStep.fault) ∈
        supportAnsAt (spec := sp) ansB (ramStepWithin (spec := sp) w RAMMacros.none T p c) := by
      rw [hRaw sp]; unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
      refine (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], ?_⟩
      split_ifs <;> simp [simulateQ_pure]
    by_cases hFv : Fits w v.val
    · simp only [hFv, ↓reduceIte] at hIn; exact ⟨hFv, hIn⟩
    · simp only [hFv, ↓reduceIte] at hIn; exact False.elim (hNoFault hIn)
  exact ⟨hPre, hAll, fun sp' _ _ => by rw [hRaw sp']; exact bind_congr fun v => by simp [(hAll v).1]⟩

theorem ramStepWithin_det_of_nonQueryNonRand {ι₁ ι₂ : Type}
    (s₁ : OracleSpec ι₁) (s₂ : OracleSpec ι₂)
    [BitCodec s₁.Domain] [BitCodec (Σ q : s₁.Domain, s₁.Range q)]
    [BitCodec s₂.Domain] [BitCodec (Σ q : s₂.Domain, s₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen)
    (hNR : ∀ dst lim, instr ≠ .rand dst lim) :
    ∃ st : RAMStep r,
      ramStepWithin (spec := s₁) w RAMMacros.none T p c = pure st ∧
      ramStepWithin (spec := s₂) w RAMMacros.none T p c = pure st := by
  have hStep : ∃ st₀ : RAMStep r,
      ramStep (spec := s₁) w RAMMacros.none p c = pure st₀ ∧
      ramStep (spec := s₂) w RAMMacros.none p c = pure st₀ := by
    unfold ramStep; rw [hp]
    cases instr with
    | query ptr len outR outLen => exact absurd rfl (hNQ ptr len outR outLen)
    | rand dst lim => exact absurd rfl (hNR dst lim)
    | const _ _ | bin _ _ _ _ | halt _ _ => dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩
    | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
    | copy _ _ | load _ _ | store _ _ | jump _ => exact ⟨_, rfl, rfl⟩
    | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩)
  obtain ⟨st₀, h1, h2⟩ := hStep
  unfold ramStepWithin; rw [hp]; dsimp only
  split_ifs with hP
  · simp only [h1, h2, pure_bind]
    cases st₀ with
    | fault => exact ⟨.fault, rfl, rfl⟩
    | next c' | halt _ c' => by_cases hT : c'.time ≤ T <;> simp [hT]
  · exact ⟨.fault, rfl, rfl⟩

theorem pc_isSome_of_noFault {ιS : Type} (sp : OracleSpec ιS)
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : sp.Domain → ℕ} {c : RAMCfg r}
    (hNoFault : RAMStep.fault ∉ supportAnsAt (spec := sp) ansB
      (ramStepWithin (spec := sp) w RAMMacros.none T p c)) :
    ∃ instr : RAMInstr r, p[c.pc]? = some instr := by
  cases hp : p[c.pc]? with
  | some instr => exact ⟨instr, rfl⟩
  | none => exfalso; apply hNoFault; unfold ramStepWithin ramStep; simp [hp, supportAnsAt, simulateQ_pure]

/-! ## §2. Shared `r1_query_step_next`, `adv_query_step_next` & Non-Query Support Lemmas -/

theorem r1_query_step_next {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ w T₁ memBound fuel qP qG wP : ℕ}
    {p₁ : RAMProgram r₁} {ansG1 : G₁.Domain → ℕ}
    {post₁ : List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop}
    {qBufOK : ℕ → List Bool → Prop} {c : RAMCfg r₁} {ptr len outR outLen : Fin r₁}
    (hp : p₁[c.pc]? = some (.query ptr len outR outLen))
    (hH : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ memBound
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < memBound)
      post₁ (fuel + 1) qP qG wP c)
    (hC : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p₁ T₁
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fuel + 1) c) :
    ∃ (_ : c.time + 1 + wordsFor w (c.data.regs len) ≤ T₁)
      (_ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
      (q : (MPrimGA ℓ Pt + G₁).Domain) (rem : List Bool),
      BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) ∧
      qBufOK (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) ∧
      ∀ (ans : (MPrimGA ℓ Pt + G₁).Range q),
        ShortAnsAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) q ans →
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        let c' := AdvQueryNextCfg (G := MPrimGA ℓ Pt + G₁) w c ptr len outR outLen q ans
        Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ T₁ ∧
        (∀ x ∈ Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length), x < memBound) ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ memBound
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < memBound)
          post₁ fuel
          (if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false then qP + 1 else qP)
          (if true && !((unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false) then qG + 1 else qG)
          (if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false
           then wP + (c'.time - c.time - 1) else wP) c' ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p₁ T₁
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c' := by
  obtain ⟨hPre, hFit, q, rem, hDec, hNext⟩ :=
    ramStepWithin_query_classify (MPrimGA ℓ Pt + G₁) hp (hH.2.2.2.2.2 .fault)
  have hQBuf : qBufOK (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) := by
    have h1 := hC.1; rw [hp] at h1; exact h1 (by omega)
  refine ⟨hPre, hFit, q, rem, hDec, hQBuf, fun ans hSh => ?_⟩
  obtain ⟨hF1, hF2, hT, hIn⟩ := hNext ans hSh
  have hNextH := hH.2.2.2.2.2 (.next _) hIn; simp only [hp] at hNextH
  have hIco : ∀ x ∈ Finset.Ico (c.data.regs outR)
      (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length),
      x < memBound := fun x hx => by
    cases fuel with
    | zero => exact False.elim hNextH
    | succ _ => exact hNextH.2.2.2.1 x (Finset.mem_union_right _ hx)
  exact ⟨hF1, hF2, hT, hIco, hNextH, hC.2 (.next _) hIn⟩

theorem adv_query_step_next {ιG0 : Type} {G₀ : OracleSpec ιG0}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    {r_A w T_A Q_A Sp_A n_A memBound fuel : ℕ} {ans_A : G₀.Domain → ℕ} {p_A : RAMProgram r_A}
    {post_A : List Bool → RAMSnapshot r_A → Prop}
    {c : RAMCfg r_A} {ptr len outR outLen : Fin r_A}
    (hw0 : 0 < w) (hp : p_A[c.pc]? = some (.query ptr len outR outLen))
    (hH : ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A
      (fun s => ∀ a ∈ s, a < memBound) post_A (fuel + 1) c)
    (hC : ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
      p_A T_A ans_A (fuel + 1) c)
    (hLawG0 : LawfulBitCodec G₀.Domain) :
    ∃ (_ : c.time + 1 + wordsFor w (c.data.regs len) ≤ T_A)
      (_ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
      (g0q : G₀.Domain),
      BitCodec.decode (α := G₀.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (g0q, []) ∧
      (BitCodec.encode g0q).length ≤ n_A ∧
      ∀ (ans : G₀.Range g0q), ShortAnsAt G₀ ans_A g0q ans →
        let bits := BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q')
        let ws := packBits w bits
        let c' := AdvQueryNextCfg (G := G₀) w c ptr len outR outLen g0q ans
        Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length), x < memBound) ∧
        ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A
          (fun s => ∀ a ∈ s, a < memBound) post_A fuel c' ∧
        ramCanonQueriesWhere G₀ w
          (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
          p_A T_A ans_A fuel c' := by
  obtain ⟨hPre, hFit, q', _, hDec', hNext⟩ :=
    ramStepWithin_query_classify G₀ hp (hH.2.2.2.2.2 .fault)
  have hC1 := hC.1; rw [hp] at hC1; obtain ⟨hLenLe, g0q, hBs⟩ := hC1 hPre
  have hDec : BitCodec.decode (α := G₀.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (g0q, []) := by
    rw [hBs]; simpa using hLawG0 g0q []
  have hEq : q' = g0q := by rw [hDec] at hDec'; exact (Prod.mk.inj (Option.some.inj hDec')).1.symm
  subst hEq
  have hEncLen : (BitCodec.encode q').length ≤ n_A := by
    have hUL := unpackWords_length hw0 c.data.mem (c.data.regs ptr) (c.data.regs len)
    rw [hBs] at hUL; omega
  refine ⟨hPre, hFit, q', hDec, hEncLen, fun ans hSh => ?_⟩
  obtain ⟨hF1, hF2, hT, hIn⟩ := hNext ans hSh
  have hNextH := hH.2.2.2.2.2 (.next _) hIn
  have hIco : ∀ x ∈ Finset.Ico (c.data.regs outR)
      (c.data.regs outR + (packBits w (BitCodec.encode (⟨q', ans⟩ : Σ q', G₀.Range q'))).length),
      x < memBound := fun x hx => by
    cases fuel with
    | zero => exact False.elim hNextH
    | succ _ => exact hNextH.2.2.2.1 x (Finset.mem_union_right _ hx)
  exact ⟨hF1, hF2, hT, hIco, hNextH, hC.2 (.next _) hIn⟩

theorem shortAnsNonemptyAt_sum {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {b₁ : W₁.Domain → ℕ} {b₂ : W₂.Domain → ℕ}
    (h₁ : ShortAnsNonemptyAt W₁ b₁) (h₂ : ShortAnsNonemptyAt W₂ b₂) :
    ShortAnsNonemptyAt (W₁ + W₂) (ansBudgetSum b₁ b₂) := by
  rintro (q₁ | q₂)
  · obtain ⟨a, ha⟩ := h₁ q₁; exact ⟨a, (shortAnsAt_sum_inl_iff b₁ b₂ q₁ a).2 ha⟩
  · obtain ⟨a, ha⟩ := h₂ q₂; exact ⟨a, (shortAnsAt_sum_inr_iff b₁ b₂ q₂ a).2 ha⟩

theorem ramKindBudgetAt_step_query {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w T_A fuel : ℕ} {p_A : RAMProgram r_A} {ansG : G.Domain → ℕ}
    {kindOf : G.Domain → Fin K} {rem : Fin K → ℕ} {c : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {remQ : List Bool}
    (hK : RAMKindBudgetAt G w p_A T_A ansG kindOf (fuel + 1) rem c)
    (hp : p_A[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T_A)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (gq, remQ)) :
    0 < rem (kindOf gq) ∧
    ∀ ans : G.Range gq, ShortAnsAt G ansG gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      let c' := AdvQueryNextCfg (G := G) w c ptr len outR outLen gq ans
      Fits w bits.length → Fits w (c.data.regs outR + ws.length) → c'.time ≤ T_A →
      RAMKindBudgetAt G w p_A T_A ansG kindOf fuel
        (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c' := by
  unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
  rw [hp] at hK; simpa only [hPre, hFit, ↓reduceIte, hDec] using hK

theorem ramKindBudgetAt_step_nonquery {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w T_A fuel : ℕ} {p_A : RAMProgram r_A} {ansG : G.Domain → ℕ}
    {kindOf : G.Domain → Fin K} {rem : Fin K → ℕ} {c c' : RAMCfg r_A}
    (hK : RAMKindBudgetAt G w p_A T_A ansG kindOf (fuel + 1) rem c)
    (hNoQ : ∀ ptr len outR outLen, p_A[c.pc]? ≠ some (.query ptr len outR outLen))
    (hMem : RAMStep.next c' ∈ supportAnsAt (spec := G) ansG
      (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c)) :
    RAMKindBudgetAt G w p_A T_A ansG kindOf fuel rem c' := by
  unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
  have hSupp := supportAnsAt_subset_support ansG _ hMem
  cases hp : p_A[c.pc]? with
  | none => rw [hp] at hK; exact hK c' hSupp
  | some instr =>
      cases instr with
      | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
      | _ => rw [hp] at hK; exact hK c' hSupp

theorem supportAnsAt_ramStepWithin_nonquery_eq {ι₁ ι₂ : Type}
    (s₁ : OracleSpec ι₁) (s₂ : OracleSpec ι₂)
    [BitCodec s₁.Domain] [BitCodec (Σ q : s₁.Domain, s₁.Range q)]
    [BitCodec s₂.Domain] [BitCodec (Σ q : s₂.Domain, s₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    (b₁ : s₁.Domain → ℕ) (b₂ : s₂.Domain → ℕ)
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen)) :
    supportAnsAt (spec := s₁) b₁ (ramStepWithin (spec := s₁) w RAMMacros.none T p c) =
    supportAnsAt (spec := s₂) b₂ (ramStepWithin (spec := s₂) w RAMMacros.none T p c) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => simp [supportAnsAt, simulateQ_pure]
  | some instr =>
      dsimp only
      split_ifs with hP
      · unfold ramStep; rw [hp]
        cases instr with
        | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
        | rand _ _ =>
            ext x; simp only [supportAnsAt, bind_assoc, simulateQ_bind, mem_support_bind_iff]
            constructor <;> (
              rintro ⟨v, _, hv⟩
              refine ⟨v, by simp [restrictAnsAt], ?_⟩
              by_cases hFv : Fits w v.val <;> by_cases hTv : c.time < T <;>
                simp [hFv, hTv, simulateQ_pure] at hv ⊢ <;> exact hv)
        | «macro» _ _ _ _ _ => simp [RAMMacros.none, supportAnsAt, simulateQ_pure]
        | halt _ _ | const _ _ | bin _ _ _ _ => dsimp only; split_ifs <;> simp [supportAnsAt, simulateQ_pure]
        | copy _ _ | load _ _ | store _ _ | jump _ => simp [supportAnsAt, simulateQ_pure]
        | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> simp [supportAnsAt, simulateQ_pure])
      · simp [supportAnsAt, simulateQ_pure]

theorem isQueryBoundP_bind_zero_left {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {P : spec.Domain → Prop} [DecidablePred P] {n : ℕ}
    (h1 : IsQueryBoundP oa P 0) (h2 : ∀ a ∈ support oa, IsQueryBoundP (ob a) P n) :
    IsQueryBoundP (oa >>= ob) P n := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using h2 a (by simp)
  | query_bind t mx ih =>
      rw [bind_assoc]
      have hqb := (isQueryBoundP_query_bind_iff P t mx 0).1 h1
      have hnt : ¬ P t := by rcases hqb.1 with h | h; exact h; omega
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hnt, fun r => ?_⟩
      simp only [hnt, ↓reduceIte]
      exact ih r (by simpa [hnt] using hqb.2 r) fun a ha =>
        h2 a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)

theorem isQueryBoundP_ramStepWithin_nonquery {Pt : Type} [BitCodec Pt]
    {ℓ r w T : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {p : RAMProgram r} {c : RAMCfg r}
    (pred : (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)).Domain → Prop)
    [DecidablePred pred] (hUnif : ∀ u, ¬ pred (.inl u))
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c))
      pred 0 := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => simp [simulateQ_pure]
  | some instr =>
      dsimp only
      split_ifs with hPre
      · rw [simulateQ_bind]
        refine isQueryBoundP_bind_zero_left ?_ fun s _ => by
          cases s <;> (dsimp only; (try split_ifs) <;> simp [simulateQ_pure])
        unfold ramStep; rw [hp]
        cases instr with
        | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
        | rand _ s =>
            rw [simulateQ_bind]
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c.data.regs s)))) >>= _) pred 0
            rw [simulateQ_spec_query]
            change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inl (c.data.regs s))) >>= _) pred 0
            rw [isQueryBoundP_query_bind_iff]
            refine ⟨Or.inl (hUnif _), fun v => ?_⟩
            simp only [hUnif _, ↓reduceIte]; split_ifs <;> simp [simulateQ_pure]
        | «macro» _ _ _ _ _ => simp [RAMMacros.none, simulateQ_pure]
        | halt _ _ | const _ _ | bin _ _ _ _ => dsimp only; split_ifs <;> simp [simulateQ_pure]
        | copy _ _ | load _ _ | store _ _ | jump _ => simp [simulateQ_pure]
        | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> simp [simulateQ_pure])
      · simp [simulateQ_pure]

theorem support_evalRAMPhase_of_haltsFlat {Pt : Type} [BitCodec Pt]
    {ℓ w r₂ T₂ : ℕ} {p₂ : RAMProgram r₂} {ansSess : (SessGA ℓ).Domain → ℕ}
    {post : List Bool → RAMSnapshot r₂ → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r₂} {inBits : List Bool}
    (hH : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ T₂ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post snap inBits)
    (res : List Bool × RAMSnapshot r₂)
    (hMem : res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap inBits)) :
    ∃ tU qP qG wP, post res.1 res.2 tU qP qG wP := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  have hAux : ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r₂},
      ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ T₂ (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post fuel qP qG wP c →
      ∀ r ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ fuel c),
        ∃ out c', r = some (out, c') ∧ ∃ tU qP' qG' wP', post out ⟨c'.data, c'.touched⟩ tU qP' qG' wP' := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ f ih =>
        intro qP qG wP c ⟨_, _, _, _, _, hst⟩ r hr
        unfold supportAnsAt ramRunWithin at hr; rw [simulateQ_bind] at hr
        rcases (mem_support_bind_iff _ _ _).1 hr with ⟨st, hSt, hCont⟩
        have hNext := hst st hSt
        cases st with
        | fault => exact False.elim hNext
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hCont
            exact ⟨out, c', hCont, c'.time, qP, qG, wP, hNext.2.2.2.2⟩
        | next c' => exact ih hNext r hCont
  unfold evalRAMPhase ramRunPhase supportAnsAt at hMem
  rw [hLoad, simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨r, hr, hRes⟩
  obtain ⟨out, c', rfl, tU, qP, qG, wP, hPost⟩ := hAux hRun r hr
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes
  subst hRes; exact ⟨tU, qP, qG, wP, hPost⟩

/-! ## §3. Shared `simulateQ` / `liftComp` / `runRAM*Loop` / `advContOfCfg` Commutation Lemmas -/

private theorem simulateQ_liftComp_unif {ι₁ ι₂ : Type} {s₁ : OracleSpec ι₁} {s₂ : OracleSpec ι₂}
    (impl : QueryImpl (unifSpec + s₁) (OracleComp (unifSpec + s₂)))
    (hInl : ∀ n, impl (.inl n) = OracleSpec.query (spec := unifSpec + s₂) (.inl n))
    {α : Type} (u : ProbComp α) :
    simulateQ impl (liftComp u (unifSpec + s₁)) = liftComp u (unifSpec + s₂) := by
  induction u using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind n mu ih =>
      change simulateQ impl ((OracleSpec.query (spec := unifSpec + s₁) (.inl n) :
          OracleComp (unifSpec + s₁) (Fin (n + 1))) >>= fun v => liftComp (mu v) (unifSpec + s₁)) =
        ((OracleSpec.query (spec := unifSpec + s₂) (.inl n) :
          OracleComp (unifSpec + s₂) (Fin (n + 1))) >>= fun v => liftComp (mu v) (unifSpec + s₂))
      rw [simulateQ_bind, simulateQ_spec_query, hInl]; exact bind_congr ih

theorem simulateQ_restrictAnsAt_liftComp_unif {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (b : spec.Domain → ℕ) {α : Type} (u : ProbComp α) :
    simulateQ (restrictAnsAt (spec := spec) b) (liftComp u (unifSpec + spec)) =
      liftComp u (unifSpec + specAnsAt spec b) :=
  simulateQ_liftComp_unif _ (fun _ => rfl) u

theorem simulateQ_restrictAnsPred_liftComp_unif {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type} (u : ProbComp α) :
    simulateQ (restrictAnsPred (spec := spec) P) (liftComp u (unifSpec + spec)) =
      liftComp u (unifSpec + specAnsPred spec P) :=
  simulateQ_liftComp_unif _ (fun _ => rfl) u

theorem simulateQ_simMPrimAdv_liftComp_unif {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {ιG : Type} (G : OracleSpec ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {α : Type} (u : ProbComp α) :
    simulateQ (simMPrimAdv ℓ Pt MP G) (liftComp u (unifSpec + (MPrimGA ℓ Pt + G))) =
      liftComp u (unifSpec + G) :=
  simulateQ_liftComp_unif _ (fun _ => rfl) u

theorem isQueryBoundP_liftComp_unif_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (u : ProbComp α) :
    IsQueryBoundP (liftComp u (unifSpec + spec)) (fun q => q.isRight = true) 0 := by
  induction u using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mu ih =>
      change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + spec) (.inl n)) >>= fun v =>
        liftComp (mu v) (unifSpec + spec)) (fun q => q.isRight = true) 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun v => by simpa using ih v⟩

section LoopCommutation

variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {Ch aOut α : Type} {r : ℕ}

private theorem loop_liftComp_bind {β : Type}
    (F : OracleComp (unifSpec + G) aOut → OracleComp (unifSpec + W) β)
    (hRand : ∀ n (k : Fin (n + 1) → OracleComp (unifSpec + G) aOut),
      F (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= k) =
        (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>= fun v => F (k v)))
    (u : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) :
    F (liftComp u (unifSpec + G) >>= k) = liftComp u (unifSpec + W) >>= fun a => F (k a) := by
  induction u using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n mu ih =>
      change F (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>=
          fun v => liftComp (mu v) (unifSpec + G) >>= k) =
        (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>=
          fun v => liftComp (mu v) (unifSpec + W) >>= fun a => F (k a))
      rw [hRand]; exact bind_congr ih

variable [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

theorem runRAMStage1Loop_rand (w : ℕ) (M : RAMMacros) (handlePreP : RAMProgram r)
    (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ) (game : MainSecurity.GameWireCodec G)
    (cCh : MainSecurity.WireCodec Ch) (cAOut : MainSecurity.WireCodec aOut)
    (n : ℕ) (k : Fin (n + 1) → OracleComp (unifSpec + G) aOut) (qFuel : ℕ) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= k) qFuel snap =
    (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>= fun v =>
      runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut (k v) qFuel snap) := rfl

theorem runRAMHandleLoop_rand (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r)
    (tStep : G.Domain → ℕ) (game : MainSecurity.GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (n : ℕ) (k : Fin (n + 1) → OracleComp (unifSpec + G) aOut) (qFuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= k) qFuel snap =
    (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>= fun v =>
      runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut (k v) qFuel snap) := rfl

theorem runRAMHandleLoop_query_zero (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r)
    (tStep : G.Domain → ℕ) (game : MainSecurity.GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (gq : G.Domain) (k : G.Range gq → OracleComp (unifSpec + G) aOut) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) >>= k) 0 snap =
    pure (cAOut.defaultVal, snap) := rfl

theorem runRAMStage1Loop_query_zero (w : ℕ) (M : RAMMacros) (handlePreP : RAMProgram r)
    (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ) (game : MainSecurity.GameWireCodec G)
    (cCh : MainSecurity.WireCodec Ch) (cAOut : MainSecurity.WireCodec aOut)
    (gq : G.Domain) (k : G.Range gq → OracleComp (unifSpec + G) aOut) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) >>= k) 0 snap =
    (do let (chBits, snap') ← evalRAMPhase (spec := W) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal)
        pure (cCh.decodeOut chBits, RAMTransducerMid.done cAOut.defaultVal snap')) := rfl

theorem runRAMStage1Loop_query_succ (w : ℕ) (M : RAMMacros) (handlePreP : RAMProgram r)
    (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ) (game : MainSecurity.GameWireCodec G)
    (cCh : MainSecurity.WireCodec Ch) (cAOut : MainSecurity.WireCodec aOut)
    (gq : G.Domain) (k : G.Range gq → OracleComp (unifSpec + G) aOut) (qFuel : ℕ) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) >>= k) (qFuel + 1) snap =
    (do
      let (outBits, snap') ← evalRAMPhase (spec := W) w M handlePreP (tPre gq) snap (game.encQ gq)
      match outBits with
      | true :: chBits => pure (cCh.decodeOut chBits, RAMTransducerMid.paused gq snap' k)
      | false :: respBits =>
          runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut
            (k (game.decR gq respBits)) qFuel snap'
      | [] =>
          runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut
            (k (game.decR gq [])) qFuel snap') := rfl

theorem runRAMHandleLoop_query_succ (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r)
    (tStep : G.Domain → ℕ) (game : MainSecurity.GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (gq : G.Domain) (k : G.Range gq → OracleComp (unifSpec + G) aOut) (qFuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) >>= k) (qFuel + 1) snap =
    (do
      let (outBits, snap') ← evalRAMPhase (spec := W) w M handleP (tStep gq) snap (game.encQ gq)
      runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut (k (game.decR gq outBits)) qFuel snap') := rfl

theorem runRAMStage1Loop_liftComp_bind (w : ℕ) (M : RAMMacros) (handlePreP : RAMProgram r)
    (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ) (game : MainSecurity.GameWireCodec G)
    (cCh : MainSecurity.WireCodec Ch) (cAOut : MainSecurity.WireCodec aOut)
    (u : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (qFuel : ℕ) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut
      (liftComp u (unifSpec + G) >>= k) qFuel snap =
    liftComp u (unifSpec + W) >>= fun a =>
      runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) qFuel snap :=
  loop_liftComp_bind
    (fun oa => runRAMStage1Loop (W_chal₁ := W) w M handlePreP tPre chDoneP tCD game cCh cAOut oa qFuel snap)
    (fun n k' => runRAMStage1Loop_rand w M handlePreP tPre chDoneP tCD game cCh cAOut n k' qFuel snap) u k

theorem runRAMHandleLoop_liftComp_bind (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r)
    (tStep : G.Domain → ℕ) (game : MainSecurity.GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (u : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (qFuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut
      (liftComp u (unifSpec + G) >>= k) qFuel snap =
    liftComp u (unifSpec + W) >>= fun a =>
      runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut (k a) qFuel snap :=
  loop_liftComp_bind
    (fun oa => runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa qFuel snap)
    (fun n k' => runRAMHandleLoop_rand w M handleP tStep game cAOut n k' qFuel snap) u k

end LoopCommutation

section SimMPrim

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {ιG : Type} {G : OracleSpec ιG} {α : Type}

theorem simMPrimAdv_inl_bind (MP : ModelPrimBundle ℓ Pt) (n : ℕ)
    (k : Fin (n + 1) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) :
    simulateQ (simMPrimAdv ℓ Pt MP G)
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl n)) >>= k) =
    liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= fun v =>
      simulateQ (simMPrimAdv ℓ Pt MP G) (k v) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

theorem simMPrimAdv_inr_bind (MP : ModelPrimBundle ℓ Pt) (q : (MPrimGA ℓ Pt + G).Domain)
    (k : (MPrimGA ℓ Pt + G).Range q → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) :
    simulateQ (simMPrimAdv ℓ Pt MP G)
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr q)) >>= k) =
    simMPrimAdv ℓ Pt MP G (.inr q) >>= fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (k v) := by
  rw [simulateQ_bind, simulateQ_spec_query]

theorem simMPrimAdv_inl_eq_liftComp (MP : ModelPrimBundle ℓ Pt) (G : OracleSpec ιG)
    (pq : (MPrimGA ℓ Pt).Domain) :
    simMPrimAdv ℓ Pt MP G (.inr (.inl pq)) =
      liftComp ((primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam) pq) (unifSpec + G) := by
  cases pq <;> simp [simMPrimAdv, liftComp_eq_liftM]

theorem simMPrimAdv_liftM_inl (MP : ModelPrimBundle ℓ Pt) (G : OracleSpec ιG)
    (pq : (MPrimGA ℓ Pt).Domain) :
    simulateQ (simMPrimAdv ℓ Pt MP G)
      (liftM (OracleSpec.query (spec := MPrimGA ℓ Pt + G) (.inl pq))) =
      liftComp ((primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam) pq) (unifSpec + G) := by
  change simulateQ (simMPrimAdv ℓ Pt MP G)
    (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl pq)))) = _
  rw [simulateQ_spec_query, simMPrimAdv_inl_eq_liftComp]

end SimMPrim

theorem advContOfCfg_at_query {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A fuel : ℕ} {p_A : RAMProgram r_A} {dOut : Bool} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hp : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPre : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFit : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem)) :
    advContOfCfg (G := G) w T_A p_A dOut (fuel + 1) c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) : OracleComp (unifSpec + G) (G.Range gq)) >>=
        fun ans => advQueryCont w T_A p_A dOut fuel c_A ptr len outR outLen gq ans) := by
  unfold advContOfCfg ramRunWithin ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, show c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A by omega,
    ↓reduceIte, hFit, hDec, bind_assoc]
  refine bind_congr fun ans => ?_
  unfold advQueryCont FlatSessionPrologueCore.relocQNextCfg
  split_ifs <;> simp_all [pure_bind, Finset.union_assoc]
  split_ifs <;> simp_all [pure_bind, advContOfCfg]

theorem advContOfCfg_at_nonquery {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A fuel : ℕ} {p_A : RAMProgram r_A} {dOut : Bool} {c_A : RAMCfg r_A} :
    advContOfCfg (G := G) w T_A p_A dOut (fuel + 1) c_A =
      (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c' => advContOfCfg (G := G) w T_A p_A dOut fuel c'
        | .halt out _ => pure (match BitCodec.decode (α := Bool) out with | some (y, _) => y | none => dOut)
        | .fault => pure dOut) := by
  conv_lhs => unfold advContOfCfg ramRunWithin
  rw [bind_assoc]
  refine bind_congr fun st => ?_
  cases st with
  | next _ => rfl
  | halt out _ => simp only [pure_bind]; cases BitCodec.decode (α := Bool) out <;> rfl
  | fault => rfl

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
