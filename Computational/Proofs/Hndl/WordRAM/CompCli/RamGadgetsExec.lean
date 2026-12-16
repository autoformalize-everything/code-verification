/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import wrapper gadgets and projections appear in public execution specs
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import restrictHonest appears in public shiftLift8/budget-congruence specs
import Computational.Proofs.WordRAM.Link.NativePhaseReloc

/-!
# Verified Execution Specs for Shared HNDL Word-RAM Gadgets (`RamGadgetsExec`)

Proves unified deterministic & single-query execution specifications for the Word-RAM gadgets in
`RamGadgets`, plus the reusable straight-line pure-execution engine (`PureExec`, `runPureSeq`,
`pureSeqOK`, `pureExec_runPureSeq`, `fetch_of_slice`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt bitsToNat natToBits packBits
  ramCanonQueriesWhere ramInstrPreCost ramRunHaltsAt ramRunWithin ramStep ramStepWithin
  supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftLtRel CfgLiftRel
  bitsToNat_natToBits bitsToNat_take_lt_pow bitsToNat_take_succ corrEpilogueCode corrHandlerCode
  emb8 natEncode_data_bit natEncode_pair_bit packBits_getD packBits_getD_lt_two_pow proj8
  proj8Data proj8Data_set_hi proj8Lt proj8LtData revDhHandlerCode s0 s1 s2 s3 s4 s5 s6 s7
  scanSmCorrCode scanSmGuardCode shiftLiftInstr8 shiftPrefixCode shiftedWord
  shiftedWord_lt_two_pow testBit_packBits_getD two_pow_pred_le_of_natToBits_len
  unpackWords_shifted)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest
  unpackWords_writeWords_packBits)

/-! ## §1. Unified Deterministic Pure Execution (`PureExec` & `runPureSeq`) -/

section PureExecSec

private theorem mem_supportAnsAt_pure {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (a x : α) :
    x ∈ supportAnsAt (spec := W) ansW (pure a) ↔ x = a := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_query_inl_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= k) ↔
      ∃ v : unifSpec.Range u, x ∈ supportAnsAt (spec := W) ansW (k v) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inl u)) =
      _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inl u) := by
    simp [OracleSpec.query]
  rw [hQ]; simp [_root_.MainSecurity.restrictAnsAt]

private theorem mem_supportAnsAt_query_inr_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (q0 : W.Domain)
    (k : W.Range q0 → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q0) >>= k) ↔
      ∃ ans : W.Range q0, ShortAnsAt W ansW q0 ans ∧
        x ∈ supportAnsAt (spec := W) ansW (k ans) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inr q0)) =
      _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) := by
    simp [OracleSpec.query]
  rw [hQ]
  constructor
  · rintro ⟨ans, hMem, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image] at hMem
    rcases hMem with ⟨⟨a, ha⟩, _, rfl⟩
    exact ⟨a, ha, hk⟩
  · rintro ⟨ans, hSh, hk⟩
    refine ⟨ans, ?_, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨ans, hSh⟩, by simp, rfl⟩

/-- Deterministic pure execution of `k` non-query/non-rand/non-macro/non-halt instructions of `p`
within time `T`, touched-cell cap `S`, and region predicate `memOK`. -/
inductive PureExec {r : ℕ} (w T S : ℕ) (memOK : Finset ℕ → Prop) (p : RAMProgram r) :
    ℕ → RAMCfg r → RAMCfg r → Prop
  | refl (c : RAMCfg r) : PureExec w T S memOK p 0 c c
  | step {k : ℕ} {c c₁ c₂ : RAMCfg r}
      (hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
      (ht : c.time ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched)
      (hQEq : c₁.queries = c.queries)
      (hDet : ∀ {ι : Type} {W : OracleSpec ι}
        [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)],
        ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c₁))
      (hRest : PureExec w T S memOK p k c₁ c₂) :
      PureExec w T S memOK p (k + 1) c c₂

theorem PureExec.trans {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {k₁ k₂ : ℕ} {c₀ c₁ c₂ : RAMCfg r}
    (h₁ : PureExec w T S memOK p k₁ c₀ c₁) (h₂ : PureExec w T S memOK p k₂ c₁ c₂) :
    PureExec w T S memOK p (k₁ + k₂) c₀ c₂ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      exact PureExec.step hNQ ht hs hm hQ hD (ih h₂)

theorem PureExec.queries_eq {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {k : ℕ} {c₀ c₁ : RAMCfg r} (h : PureExec w T S memOK p k c₀ c₁) :
    c₁.queries = c₀.queries := by
  induction h with
  | refl _ => rfl
  | step _ _ _ _ hQ _ _ ih => exact ih.trans hQ

theorem PureExec.ramRunHaltsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {post : List Bool → RAMSnapshot r → Prop}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) (hq : c₀.queries ≤ Q)
    (hRest : ramRunHaltsAt W w p T Q S ansW memOK post fuel c₁) :
    ramRunHaltsAt W w p T Q S ansW memOK post (k + fuel) c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨ht, hq, hs, hm, ?_, fun st hst => ?_⟩
      · unfold _root_.MainSecurity.ramQueryPreOK
        cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNQ ptr len o ol hpc)
            | _ => trivial
      · rw [hD, mem_supportAnsAt_pure] at hst; subst hst
        exact ih (hQ.symm ▸ hq) hRest

theorem PureExec.ramCanonQueriesWhere {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁)
    (hRest : ramCanonQueriesWhere W w qBufOK p T ansW fuel c₁) :
    ramCanonQueriesWhere W w qBufOK p T ansW (k + fuel) c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ _ _ _ _ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNQ ptr len o ol hpc)
            | _ => trivial
      · rw [hD, mem_supportAnsAt_pure] at hst; subst hst
        exact ih hRest

theorem PureExec.ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) :
    ramRunWithin (spec := W) w RAMMacros.none p T (k + fuel) c₀ =
      ramRunWithin (spec := W) w RAMMacros.none p T fuel c₁ := by
  induction h with
  | refl _ => simp
  | step _ _ _ _ _ hD _ ih =>
      rw [Nat.succ_add, _root_.MainSecurity.ramRunWithin.eq_def]
      dsimp only; rw [hD, pure_bind]; exact ih

/-! ### Reusable single-step & straight-line `PureExec` combinators (`runPureSeq`) -/

theorem pureExec_const {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d : Fin r} {v : ℕ}
    (hpc : p[c.pc]? = some (.const d v)) (hf : Fits w v)
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [hf, ht]

theorem pureExec_copy {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d s : Fin r}
    (hpc : p[c.pc]? = some (.copy d s))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [ht]

theorem pureExec_bin {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {f : RAMBinOp} {d i j : Fin r}
    (hpc : p[c.pc]? = some (.bin f d i j))
    (hf : Fits w (f.eval (c.data.regs i) (c.data.regs j)))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := c.pc + 1, data := c.data.set d (f.eval (c.data.regs i) (c.data.regs j)),
               time := c.time + 1 } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [hf, ht]

theorem pureExec_load {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d a : Fin r}
    (hpc : p[c.pc]? = some (.load d a))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := c.pc + 1, data := c.data.set d (c.data.mem (c.data.regs a)),
               time := c.time + 1, touched := insert (c.data.regs a) c.touched } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [ht]

theorem pureExec_store {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {a s : Fin r}
    (hpc : p[c.pc]? = some (.store a s))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := c.pc + 1,
               data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
               time := c.time + 1, touched := insert (c.data.regs a) c.touched } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [ht]

theorem pureExec_jump {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {t : ℕ}
    (hpc : p[c.pc]? = some (.jump t))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := t, time := c.time + 1 } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [ht]

theorem pureExec_branch_eq {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {i j : Fin r} {t : ℕ}
    (hpc : p[c.pc]? = some (.branch (.eq i j) t))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := if c.data.regs i = c.data.regs j then t else c.pc + 1, time := c.time + 1 } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [ht]

theorem pureExec_branch_lt {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {i j : Fin r} {t : ℕ}
    (hpc : p[c.pc]? = some (.branch (.lt i j) t))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := if c.data.regs i < c.data.regs j then t else c.pc + 1, time := c.time + 1 } := by
  refine PureExec.step (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm ?_ ?_ (PureExec.refl _)
  · rfl
  · intro ι W _ _; unfold ramStepWithin ramInstrPreCost ramStep; rw [hpc]; simp [ht]

/-- Single straight-line pure instruction transition (`const`, `copy`, `bin`, `load`, `store`). -/
@[expose] def pureSeqStep {r : ℕ} (ins : RAMInstr r) (c : RAMCfg r) : RAMCfg r :=
  match ins with
  | .const d v => { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 }
  | .copy d s => { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 }
  | .bin f d i j =>
      { c with pc := c.pc + 1, data := c.data.set d (f.eval (c.data.regs i) (c.data.regs j)),
               time := c.time + 1 }
  | .load d a =>
      { c with pc := c.pc + 1, data := c.data.set d (c.data.mem (c.data.regs a)),
               time := c.time + 1, touched := insert (c.data.regs a) c.touched }
  | .store a s =>
      { c with pc := c.pc + 1,
               data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
               time := c.time + 1, touched := insert (c.data.regs a) c.touched }
  | _ => c

/-- Execute a straight-line list of pure instructions starting at `c`. -/
@[expose] def runPureSeq {r : ℕ} : List (RAMInstr r) → RAMCfg r → RAMCfg r
  | [], c => c
  | ins :: rest, c => runPureSeq rest (pureSeqStep ins c)

/-- Side condition (`Fits` and `touchedBase` membership) for one straight-line pure instruction. -/
@[expose] def pureSeqStepOK {r : ℕ} (w : ℕ) (touchedBase : Finset ℕ)
    (ins : RAMInstr r) (c : RAMCfg r) : Prop :=
  match ins with
  | .const _ v => Fits w v
  | .copy _ _ => True
  | .bin f _ i j => Fits w (f.eval (c.data.regs i) (c.data.regs j))
  | .load _ a => c.data.regs a ∈ touchedBase
  | .store a _ => c.data.regs a ∈ touchedBase
  | _ => False

/-- Side condition for a straight-line list of pure instructions under a `touchedBase` envelope. -/
@[expose] def pureSeqOK {r : ℕ} (w : ℕ) (touchedBase : Finset ℕ) :
    List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | ins :: rest, c =>
      pureSeqStepOK w touchedBase ins c ∧ pureSeqOK w touchedBase rest (pureSeqStep ins c)

private theorem mem_card_of_subset_bound {S : ℕ}
    {s base : Finset ℕ} (hsub : s ⊆ base) (hcard : base.card ≤ S) :
    s.card ≤ S := le_trans (Finset.card_le_card hsub) hcard

theorem pureSeqStep_pc {r w : ℕ} {tb : Finset ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (h : pureSeqStepOK w tb ins c) : (pureSeqStep ins c).pc = c.pc + 1 := by
  cases ins <;> simp [pureSeqStepOK, pureSeqStep] at h ⊢

theorem pureSeqStep_time {r w : ℕ} {tb : Finset ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (h : pureSeqStepOK w tb ins c) : (pureSeqStep ins c).time = c.time + 1 := by
  cases ins <;> simp [pureSeqStepOK, pureSeqStep] at h ⊢

theorem pureSeqStep_queries {r : ℕ} (ins : RAMInstr r) (c : RAMCfg r) :
    (pureSeqStep ins c).queries = c.queries := by
  cases ins <;> rfl

theorem pureSeqStep_touched_subset {r w : ℕ} {tb : Finset ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (h : pureSeqStepOK w tb ins c) (ht : c.touched ⊆ tb) :
    (pureSeqStep ins c).touched ⊆ tb := by
  cases ins <;> simp [pureSeqStepOK, pureSeqStep] at h ⊢
  all_goals first | exact ht | exact Finset.insert_subset_iff.mpr ⟨h, ht⟩

theorem pureSeqStep_touched_eq {r w : ℕ} {tb : Finset ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (h : pureSeqStepOK w tb ins c) (ht : c.touched = tb) :
    (pureSeqStep ins c).touched = tb := by
  cases ins <;> simp [pureSeqStepOK, pureSeqStep] at h ⊢
  all_goals first | exact ht | exact (by rw [ht]; exact Finset.insert_eq_of_mem h)

theorem runPureSeq_pc {r w : ℕ} {tb : Finset ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hOK : pureSeqOK w tb code c) : (runPureSeq code c).pc = c.pc + code.length := by
  induction code generalizing c with
  | nil => simp [runPureSeq]
  | cons ins rest ih =>
      simp only [runPureSeq, List.length_cons]
      rw [ih _ hOK.2, pureSeqStep_pc hOK.1]; omega

theorem runPureSeq_time {r w : ℕ} {tb : Finset ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hOK : pureSeqOK w tb code c) : (runPureSeq code c).time = c.time + code.length := by
  induction code generalizing c with
  | nil => simp [runPureSeq]
  | cons ins rest ih =>
      simp only [runPureSeq, List.length_cons]
      rw [ih _ hOK.2, pureSeqStep_time hOK.1]; omega

theorem runPureSeq_queries {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r) :
    (runPureSeq code c).queries = c.queries := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih => exact (ih _).trans (pureSeqStep_queries ins c)

theorem runPureSeq_touched_subset {r w : ℕ} {tb : Finset ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hOK : pureSeqOK w tb code c) (ht : c.touched ⊆ tb) :
    (runPureSeq code c).touched ⊆ tb := by
  induction code generalizing c with
  | nil => exact ht
  | cons ins rest ih => exact ih _ hOK.2 (pureSeqStep_touched_subset hOK.1 ht)

theorem runPureSeq_touched_eq {r w : ℕ} {tb : Finset ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hOK : pureSeqOK w tb code c) (ht : c.touched = tb) :
    (runPureSeq code c).touched = tb := by
  induction code generalizing c with
  | nil => exact ht
  | cons ins rest ih => exact ih _ hOK.2 (pureSeqStep_touched_eq hOK.1 ht)

theorem runPureSeq_mem_eq {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r)
    (hNoStore : ∀ ins ∈ code, match ins with | .store _ _ => False | _ => True) :
    (runPureSeq code c).data.mem = c.data.mem := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      have h1 := hNoStore ins (List.mem_cons_self ..)
      have hStep : (pureSeqStep ins c).data.mem = c.data.mem := by
        cases ins <;> simp [pureSeqStep, RAMData.set] at h1 ⊢
      exact (ih _ fun x hx => hNoStore x (List.mem_cons_of_mem _ hx)).trans hStep

theorem runPureSeq_regs_eq {r : ℕ} (code : List (RAMInstr r)) (c : RAMCfg r) (reg : Fin r)
    (hNoDst : ∀ ins ∈ code, match ins with
      | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => d ≠ reg
      | _ => True) :
    (runPureSeq code c).data.regs reg = c.data.regs reg := by
  induction code generalizing c with
  | nil => rfl
  | cons ins rest ih =>
      have h1 := hNoDst ins (List.mem_cons_self ..)
      have hStep : (pureSeqStep ins c).data.regs reg = c.data.regs reg := by
        cases ins <;> simp [pureSeqStep, RAMData.set] at h1 ⊢
        all_goals exact Function.update_of_ne (Ne.symm h1) _ _
      exact (ih _ fun x hx => hNoDst x (List.mem_cons_of_mem _ hx)).trans hStep

private theorem pureExec_pureSeqStep {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {tb : Finset ℕ} {ins : RAMInstr r} {c : RAMCfg r}
    (hpc : p[c.pc]? = some ins) (hOK : pureSeqStepOK w tb ins c)
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c (pureSeqStep ins c) := by
  cases ins with
  | const d v => exact pureExec_const hpc hOK ht hs hm
  | copy d s => exact pureExec_copy hpc ht hs hm
  | bin f d i j => exact pureExec_bin hpc hOK ht hs hm
  | load d a => exact pureExec_load hpc ht hs hm
  | store a s => exact pureExec_store hpc ht hs hm
  | _ => exact False.elim hOK

/-- Execute a straight-line pure block `code` under a monotone `memOK` and `touchedBase` envelope. -/
theorem pureExec_runPureSeq {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {tb : Finset ℕ} (hBaseCard : tb.card ≤ S) (hBaseMem : memOK tb)
    (code : List (RAMInstr r)) (c : RAMCfg r)
    (hFetch : ∀ j < code.length, p[c.pc + j]? = code[j]?)
    (htch : c.touched ⊆ tb) (htime : c.time + code.length ≤ T)
    (hOK : pureSeqOK w tb code c) :
    PureExec w T S memOK p code.length c (runPureSeq code c) := by
  induction code generalizing c with
  | nil => exact PureExec.refl c
  | cons ins rest ih =>
      have h0 : p[c.pc]? = some ins := by simpa using hFetch 0 (Nat.zero_lt_succ _)
      have e1 := pureExec_pureSeqStep (T := T) (S := S) (memOK := memOK) h0 hOK.1 (by simp at htime; omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      have eRest := ih (pureSeqStep ins c)
        (fun j hj => by
          rw [pureSeqStep_pc hOK.1, show c.pc + 1 + j = c.pc + (j + 1) by omega]
          simpa using hFetch (j + 1) (Nat.succ_lt_succ hj))
        (pureSeqStep_touched_subset hOK.1 htch)
        (by rw [pureSeqStep_time hOK.1]; simp at htime; omega) hOK.2
      rw [show (ins :: rest).length = 1 + rest.length by simp; omega]
      exact e1.trans eRest

/-- Execute a straight-line pure block `code` when `c.touched = tb` stays invariant (no `hMemMono`). -/
theorem pureExec_runPureSeq_eq {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {tb : Finset ℕ} (hBaseCard : tb.card ≤ S) (hBaseMem : memOK tb)
    (code : List (RAMInstr r)) (c : RAMCfg r)
    (hFetch : ∀ j < code.length, p[c.pc + j]? = code[j]?)
    (htch : c.touched = tb) (htime : c.time + code.length ≤ T)
    (hOK : pureSeqOK w tb code c) :
    PureExec w T S memOK p code.length c (runPureSeq code c) := by
  induction code generalizing c with
  | nil => exact PureExec.refl c
  | cons ins rest ih =>
      have h0 : p[c.pc]? = some ins := by simpa using hFetch 0 (Nat.zero_lt_succ _)
      have e1 := pureExec_pureSeqStep (T := T) (S := S) (memOK := memOK) h0 hOK.1 (by simp at htime; omega)
        (htch ▸ hBaseCard) (htch ▸ hBaseMem)
      have eRest := ih (pureSeqStep ins c)
        (fun j hj => by
          rw [pureSeqStep_pc hOK.1, show c.pc + 1 + j = c.pc + (j + 1) by omega]
          simpa using hFetch (j + 1) (Nat.succ_lt_succ hj))
        (pureSeqStep_touched_eq hOK.1 htch)
        (by rw [pureSeqStep_time hOK.1]; simp at htime; omega) hOK.2
      rw [show (ins :: rest).length = 1 + rest.length by simp; omega]
      exact e1.trans eRest

/-- Slice fetch helper: derive `p[pc + j]? = code[j]?` from `hSlice` for any contiguous sub-block. -/
theorem fetch_of_slice {r : ℕ} {p gadget : RAMProgram r} {basePC a len N : ℕ}
    (hSlice : ∀ j < N, p[basePC + j]? = gadget[j]?)
    (hN : a + len ≤ N) (_hG : a + len ≤ gadget.length) {pc : ℕ} (hpc : pc = basePC + a) :
    ∀ j < ((gadget.drop a).take len).length, p[pc + j]? = ((gadget.drop a).take len)[j]? := by
  intro j hj
  rw [List.length_take, List.length_drop] at hj
  have hj' : j < len := lt_of_lt_of_le hj (Nat.min_le_left _ _)
  rw [hpc, Nat.add_assoc, hSlice (a + j) (by omega), List.getElem?_take_of_lt hj',
    List.getElem?_drop]

end PureExecSec

@[local simp] private theorem s0_val {r : ℕ} : (s0 (r := r)).val = r := rfl
@[local simp] private theorem s1_val {r : ℕ} : (s1 (r := r)).val = r + 1 := rfl
@[local simp] private theorem s2_val {r : ℕ} : (s2 (r := r)).val = r + 2 := rfl
@[local simp] private theorem s3_val {r : ℕ} : (s3 (r := r)).val = r + 3 := rfl
@[local simp] private theorem s4_val {r : ℕ} : (s4 (r := r)).val = r + 4 := rfl
@[local simp] private theorem s5_val {r : ℕ} : (s5 (r := r)).val = r + 5 := rfl
@[local simp] private theorem s6_val {r : ℕ} : (s6 (r := r)).val = r + 6 := rfl
@[local simp] private theorem s7_val {r : ℕ} : (s7 (r := r)).val = r + 7 := rfl
@[local simp] private theorem emb8_val {r : ℕ} (j : Fin r) : (emb8 j).val = j.val := rfl
@[local simp] private theorem emb8_val_ne_add {r : ℕ} (j : Fin r) (k : ℕ) : (j.val = r + k) = False := eq_false (by omega)
@[local simp] private theorem add_ne_emb8_val {r : ℕ} (j : Fin r) (k : ℕ) : (r + k = j.val) = False := eq_false (by omega)
@[local simp] private theorem emb8_val_ne_r {r : ℕ} (j : Fin r) : (j.val = r) = False := eq_false (by omega)
@[local simp] private theorem r_ne_emb8_val {r : ℕ} (j : Fin r) : (r = j.val) = False := eq_false (by omega)
@[local simp] private theorem fin_eq_iff_val {r : ℕ} {a b : Fin (r + 8)} :
    (a = b) ↔ a.val = b.val := Fin.ext_iff

private theorem and_one_eq_testBit0 (n : ℕ) : (n &&& 1) = if n.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  cases Nat.mod_two_eq_zero_or_one n with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem div_lt_wordsFor {w pos len : ℕ} (hw0 : 0 < w) (hPos : pos < len) :
    pos / w < wordsFor w len := by
  unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
  apply Nat.div_lt_of_lt_mul
  have h1 := Nat.div_add_mod (len + w - 1) w
  have h2 := Nat.mod_lt (len + w - 1) hw0
  omega

/-! ## §2. Shared `readBitAt_exec` & `skipNatLoop_exec` Helpers -/

section SharedScanHelpers

private theorem readBitAt_exec {r w T S : ℕ} {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8)) (pc0 : ℕ)
    (h0 : p[pc0]? = some (.bin .div s4 s0 s1))
    (h1 : p[pc0 + 1]? = some (.bin .add s4 s4 s2))
    (h2 : p[pc0 + 2]? = some (.load s5 s4))
    (h3 : p[pc0 + 3]? = some (.bin .mod s6 s0 s1))
    (h4 : p[pc0 + 4]? = some (.bin .shiftRight s5 s5 s6))
    (h5 : p[pc0 + 5]? = some (.bin .and s5 s5 s2))
    (hw0 : 0 < w) (bs : List Bool) (pos : ℕ) (hPos : pos < bs.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c : RAMCfg (r + 8)) (hpc : c.pc = pc0)
    (hs0 : c.data.regs s0 = pos) (hs1 : c.data.regs s1 = w) (hs2 : c.data.regs s2 = 1)
    (hCard : c.touched.card ≤ S) (hMemOK : memOK c.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c.touched)
    (hMem : ∀ j < wordsFor w bs.length, c.data.mem (1 + j) = (packBits w bs).getD j 0)
    (hTime : c.time + 6 ≤ T) :
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p 6 c c' ∧
      c'.pc = pc0 + 6 ∧
      c'.data.regs s0 = pos ∧ c'.data.regs s1 = w ∧ c'.data.regs s2 = 1 ∧
      c'.data.regs s3 = c.data.regs s3 ∧
      c'.data.regs s5 = (if bs.getD pos false then 1 else 0) ∧
      c'.data.regs s7 = c.data.regs s7 ∧
      c'.data.mem = c.data.mem ∧ c'.touched = c.touched ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + 6 ∧ c'.queries = c.queries := by
  have hDivLt := div_lt_wordsFor hw0 hPos
  have hFitDiv : Fits w (pos / w) := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPos hFitLen)
  have hFitAddr : Fits w (pos / w + 1) :=
    lt_of_le_of_lt (by have := Nat.div_le_self pos w; omega) hFitLen
  have hFitMod : Fits w (pos % w) := lt_trans (Nat.mod_lt _ hw0) hFitW
  have hFit1 : Fits w 1 := lt_of_le_of_lt hw0 hFitW
  have hFitShr : Fits w (((packBits w bs).getD (pos / w) 0) >>> (pos % w)) := by
    rw [Fits, Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (packBits_getD_lt_two_pow hw0 bs _)
  have hBitEq : ((((packBits w bs).getD (pos / w) 0) >>> (pos % w)) &&& 1) =
      if bs.getD pos false then 1 else 0 := by
    rw [and_one_eq_testBit0, Nat.testBit_shiftRight, Nat.add_zero, testBit_packBits_getD hw0 bs pos]
  have hMemW : c.data.mem (pos / w + 1) = (packBits w bs).getD (pos / w) 0 := by
    rw [Nat.add_comm (pos / w) 1]; exact hMem _ hDivLt
  let blk : List (RAMInstr (r + 8)) :=
    [.bin .div s4 s0 s1, .bin .add s4 s4 s2, .load s5 s4,
     .bin .mod s6 s0 s1, .bin .shiftRight s5 s5 s6, .bin .and s5 s5 s2]
  have hOK : pureSeqOK w c.touched blk c := by
    simp [blk, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval,
      -Nat.and_one_is_mod, -List.getD_eq_getElem?_getD, hs0, hs1, hs2, hMemW, hBitEq]
    refine ⟨hFitDiv, hFitAddr, hInTch (Finset.mem_range.mpr (by omega)), hFitMod, hFitShr, ?_⟩
    split_ifs <;> [exact hFit1; exact Nat.two_pow_pos w]
  have eBlk := pureExec_runPureSeq_eq (T := T) hCard hMemOK blk c
    (fun j hj => by
      have hj' : j < 6 := hj
      rw [hpc]; interval_cases j <;> simpa [blk] using ‹_›)
    rfl hTime hOK
  refine ⟨runPureSeq blk c, eBlk,
    by rw [runPureSeq_pc blk c hOK, hpc]; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_,
    runPureSeq_mem_eq blk c (by simp [blk]),
    runPureSeq_touched_eq blk c hOK rfl,
    fun j => runPureSeq_regs_eq blk c (emb8 j) (by simp [blk]),
    runPureSeq_time blk c hOK, runPureSeq_queries blk c⟩
  all_goals simp [blk, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval,
    -Nat.and_one_is_mod, -List.getD_eq_getElem?_getD, hs0, hs1, hs2, hMemW, hBitEq]

/-- Shared unary-pair skip loop (`readBitAt; add s0 s0 s3; branch (.eq s5 s2) loopPC`),
reused by BOTH `scanSmCorrCode_exec` (`loopPC = basePC + 4`) and `scanSmGuardCode_exec`
(`loopPC = basePC + 30`). -/
private theorem skipNatLoop_exec {r w loopPC T S : ℕ} {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (h0 : p[loopPC]? = some (.bin .div s4 s0 s1))
    (h1 : p[loopPC + 1]? = some (.bin .add s4 s4 s2))
    (h2 : p[loopPC + 2]? = some (.load s5 s4))
    (h3 : p[loopPC + 3]? = some (.bin .mod s6 s0 s1))
    (h4 : p[loopPC + 4]? = some (.bin .shiftRight s5 s5 s6))
    (h5 : p[loopPC + 5]? = some (.bin .and s5 s5 s2))
    (h6 : p[loopPC + 6]? = some (.bin .add s0 s0 s3))
    (h7 : p[loopPC + 7]? = some (.branch (.eq s5 s2) loopPC))
    (hw0 : 0 < w) (i : ℕ) (tail bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c0 : RAMCfg (r + 8)) (hCard : c0.touched.card ≤ S) (hMemOK : memOK c0.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c0.touched)
    (hMem : ∀ j < wordsFor w bs.length, c0.data.mem (1 + j) = (packBits w bs).getD j 0) :
    ∀ (d k : ℕ) (c : RAMCfg (r + 8)),
      k + d = (natToBits i).length →
      c.pc = loopPC →
      c.data.regs s0 = 1 + 2 * k →
      c.data.regs s1 = w → c.data.regs s2 = 1 → c.data.regs s3 = 2 →
      c.data.mem = c0.data.mem → c.touched = c0.touched →
      c.time + 8 * (d + 1) ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (8 * (d + 1)) c c' ∧
        c'.pc = loopPC + 8 ∧
        c'.data.regs s0 = 3 + 2 * (natToBits i).length ∧
        c'.data.regs s1 = w ∧ c'.data.regs s2 = 1 ∧ c'.data.regs s3 = 2 ∧
        c'.data.regs s7 = c.data.regs s7 ∧
        c'.data.mem = c0.data.mem ∧ c'.touched = c0.touched ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + 8 * (d + 1) ∧ c'.queries = c.queries := by
  obtain ⟨hPair1, hPair0, hILen⟩ := natEncode_pair_bit i tail
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  intro d
  induction d with
  | zero =>
      intro k c hkd hpc hs0 hs1 hs2 hs3 hmem htch htime
      have hkEq : k = (natToBits i).length := by omega
      subst hkEq
      have hPos : 1 + 2 * (natToBits i).length < bs.length := by omega
      have hPosNext : 3 + 2 * (natToBits i).length < bs.length := by omega
      obtain ⟨c6, eRead, hpc6, hs0_6, hs1_6, hs2_6, hs3_6, hs5_6, hs7_6, hmem6, htch6, hemb6, htime6, hq6⟩ :=
        readBitAt_exec (T := T) p loopPC h0 h1 h2 h3 h4 h5 hw0 bs _ hPos hFitLen hFitW c hpc hs0 hs1 hs2
          (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch) (fun j hj => (congrFun hmem _).trans (hMem j hj))
          (by omega)
      have hBitF : bs.getD (1 + 2 * (natToBits i).length) false = false := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]; exact hPair0
      rw [hBitF] at hs5_6; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_6
      have e6 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (hpc := by rw [hpc6]; exact h6)
        (by dsimp [RAMBinOp.eval]; rw [hs0_6, hs3_6, hs3]; exact lt_of_le_of_lt (by omega) (lt_trans hPosNext hFitLen))
        (by omega) (htch6 ▸ htch ▸ hCard) (htch6 ▸ htch ▸ hMemOK)
      set c7 := { c6 with pc := c6.pc + 1, data := c6.data.set s0 (RAMBinOp.add.eval (c6.data.regs s0) (c6.data.regs s3)), time := c6.time + 1 }
      have e7 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c7)
        (by rw [show c7.pc = loopPC + 7 by dsimp [c7]; omega]; exact h7)
        (by dsimp [c7]; omega) (htch6 ▸ htch ▸ hCard) (htch6 ▸ htch ▸ hMemOK)
      have hNe : c7.data.regs s5 ≠ c7.data.regs s2 := by
        simp [c7, RAMData.set, hs5_6, hs2_6]
      simp only [hNe, ↓reduceIte] at e7
      refine ⟨_, (eRead.trans e6).trans e7, by dsimp [c7]; omega,
        by simp [c7, RAMData.set, RAMBinOp.eval, hs0_6, hs3_6, hs3]; omega,
        by simp [c7, RAMData.set, hs1_6],
        by simp [c7, RAMData.set, hs2_6],
        by simp [c7, RAMData.set, hs3_6, hs3],
        by simp [c7, RAMData.set, hs7_6],
        hmem6.trans hmem, htch6.trans htch,
        fun j => by simp [c7, RAMData.set, hemb6 j],
        by dsimp [c7]; omega, hq6⟩
  | succ d ih =>
      intro k c hkd hpc hs0 hs1 hs2 hs3 hmem htch htime
      have hkL : k < (natToBits i).length := by omega
      have hPos : 1 + 2 * k < bs.length := by omega
      have hPosNext : 3 + 2 * k < bs.length := by omega
      obtain ⟨c6, eRead, hpc6, hs0_6, hs1_6, hs2_6, hs3_6, hs5_6, hs7_6, hmem6, htch6, hemb6, htime6, hq6⟩ :=
        readBitAt_exec (T := T) p loopPC h0 h1 h2 h3 h4 h5 hw0 bs _ hPos hFitLen hFitW c hpc hs0 hs1 hs2
          (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch) (fun j hj => (congrFun hmem _).trans (hMem j hj))
          (by omega)
      have hBitT : bs.getD (1 + 2 * k) false = true := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]; exact hPair1 k hkL
      rw [hBitT] at hs5_6; simp only [↓reduceIte] at hs5_6
      have e6 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (hpc := by rw [hpc6]; exact h6)
        (by dsimp [RAMBinOp.eval]; rw [hs0_6, hs3_6, hs3]; exact lt_of_le_of_lt (by omega) (lt_trans hPosNext hFitLen))
        (by omega) (htch6 ▸ htch ▸ hCard) (htch6 ▸ htch ▸ hMemOK)
      set c7 := { c6 with pc := c6.pc + 1, data := c6.data.set s0 (RAMBinOp.add.eval (c6.data.regs s0) (c6.data.regs s3)), time := c6.time + 1 }
      have e7 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c7)
        (by rw [show c7.pc = loopPC + 7 by dsimp [c7]; omega]; exact h7)
        (by dsimp [c7]; omega) (htch6 ▸ htch ▸ hCard) (htch6 ▸ htch ▸ hMemOK)
      have hEq : c7.data.regs s5 = c7.data.regs s2 := by
        simp [c7, RAMData.set, hs5_6, hs2_6]
      simp only [hEq, ↓reduceIte] at e7
      set cNext := { c7 with pc := loopPC, time := c7.time + 1 }
      obtain ⟨cEnd, eRest, hpcE, hs0E, hs1E, hs2E, hs3E, hs7E, hmemE, htchE, hembE, htimeE, hqE⟩ :=
        ih (k + 1) cNext (by omega) rfl
          (by simp [cNext, c7, RAMData.set, RAMBinOp.eval, hs0_6, hs3_6, hs3]; omega)
          (by simp [cNext, c7, RAMData.set, hs1_6])
          (by simp [cNext, c7, RAMData.set, hs2_6])
          (by simp [cNext, c7, RAMData.set, hs3_6, hs3])
          (hmem6.trans hmem) (htch6.trans htch) (by dsimp [cNext, c7]; omega)
      have hAdd : 8 + 8 * (d + 1) = 8 * (d + 1 + 1) := by omega
      refine ⟨cEnd, hAdd ▸ ((eRead.trans e6).trans e7).trans eRest, hpcE, hs0E, hs1E, hs2E, hs3E,
        hs7E.trans (by simp [cNext, c7, RAMData.set, hs7_6]),
        hmemE, htchE,
        fun j => (hembE j).trans (by simp [cNext, c7, RAMData.set, hemb6 j]),
        by dsimp [cNext, c7] at htimeE; omega, hqE.trans hq6⟩

end SharedScanHelpers

/-! ## §3. `shiftPrefixCode` Execution Proof -/

section ShiftPrefixExec

private theorem shiftPrefixLoop_exec {r w k basePC T S : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 28, p[basePC + j]? = (shiftPrefixCode (r := r) w k basePC)[j]?)
    (hk : 0 < k) (hkw : k < w)
    (outPtr totalLen m : ℕ) (mem₀ : ℕ → ℕ) (touchedBase : Finset ℕ)
    (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hIcoSub : Finset.Ico outPtr (outPtr + m) ⊆ touchedBase)
    (hFitK : Fits w (2 ^ k - 1)) (hFitW : Fits w w) (hFitOutM : Fits w (outPtr + m))
    (hCurLt : ∀ j < m, mem₀ (outPtr + j) < 2 ^ w) :
    ∀ (d i : ℕ) (c : RAMCfg (r + 8)),
      i + d = m → c.pc = basePC + 7 →
      c.data.regs s0 = outPtr → c.data.regs s1 = totalLen - k →
      c.data.regs s2 = m → c.data.regs s3 = i →
      c.touched ⊆ touchedBase → c.time + 20 * d + 2 ≤ T →
      (∀ j < i, c.data.mem (outPtr + j) = shiftedWord w k m mem₀ outPtr j) →
      (∀ a, a < outPtr ∨ outPtr + i ≤ a → c.data.mem a = mem₀ a) →
      ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
        steps ≤ 20 * d + 2 ∧ PureExec w T S memOK p steps c c' ∧
        c'.pc = basePC + 28 ∧ c'.data.regs s0 = outPtr ∧ c'.data.regs s1 = totalLen - k ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + steps ∧ c'.queries = c.queries ∧ c'.touched ⊆ touchedBase ∧
        (∀ j < m, c'.data.mem (outPtr + j) = shiftedWord w k m mem₀ outPtr j) ∧
        (∀ a, a < outPtr ∨ outPtr + m ≤ a → c'.data.mem a = mem₀ a) := by
  intro d
  induction d with
  | zero =>
      intro i c him hpc hs0 hs1 hs2 hs3 htch htime hDone hRest
      have him' : i = m := by omega
      subst him'
      have e7 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK)
        (by rw [hpc]; exact hSlice 7 (by decide)) (by omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      have hNotLt : ¬ c.data.regs s3 < c.data.regs s2 := by rw [hs3, hs2]; omega
      simp only [hNotLt, ↓reduceIte, hpc] at e7
      have e8 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK)
        (c := { c with pc := basePC + 8, time := c.time + 1 }) (hSlice 8 (by decide)) (by omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      exact ⟨2, _, le_rfl, e7.trans e8, rfl, hs0, hs1, fun _ => rfl, rfl, rfl, htch, hDone, hRest⟩
  | succ d ih =>
      intro i c him hpc hs0 hs1 hs2 hs3 htch htime hDone hRest
      have hiLt : i < m := by omega
      have hFitI1 : Fits w (i + 1) := lt_of_le_of_lt (by omega) hFitOutM
      have hFitOI : Fits w (outPtr + i) := lt_of_le_of_lt (by omega) hFitOutM
      have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
      have hFitk : Fits w k := lt_trans hkw hFitW
      have hFitWK : Fits w (w - k) := lt_of_le_of_lt (by omega) hFitW
      have hFitLo : Fits w (mem₀ (outPtr + i) >>> k) := by
        rw [Fits, Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (hCurLt i hiLt)
      have hMemI : c.data.mem (outPtr + i) = mem₀ (outPtr + i) := hRest _ (Or.inr le_rfl)
      have e7 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK)
        (by rw [hpc]; exact hSlice 7 (by decide)) (by omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      have hLt7 : c.data.regs s3 < c.data.regs s2 := by rw [hs3, hs2]; exact hiLt
      simp only [hLt7, ↓reduceIte] at e7
      set c9 := { c with pc := basePC + 9, time := c.time + 1 }
      let blk9 := ((shiftPrefixCode (r := r) w k basePC).drop 9).take 6
      have hOK9 : pureSeqOK w touchedBase blk9 c9 := by
        simp [blk9, shiftPrefixCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, c9, hs0, hs3, hMemI]
        exact ⟨hFitOI, hIcoSub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), hFitk, hFitLo, hFit1, hFitI1⟩
      have hBlk9 : blk9.length = 6 := rfl
      have e9 := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk9 c9
        (fetch_of_slice hSlice (by decide) (by simp) rfl) htch (by rw [hBlk9]; dsimp [c9]; omega) hOK9
      set c15 := runPureSeq blk9 c9
      have hpc15 : c15.pc = basePC + 15 := by rw [runPureSeq_pc blk9 c9 hOK9, hBlk9]
      have ht15 : c15.time = c.time + 7 := by rw [runPureSeq_time blk9 c9 hOK9, hBlk9]
      have htch15 : c15.touched ⊆ touchedBase := runPureSeq_touched_subset blk9 c9 hOK9 htch
      have hmem15 : c15.data.mem = c.data.mem := runPureSeq_mem_eq blk9 c9 (by simp [blk9, shiftPrefixCode])
      have hEmb15 : ∀ j : Fin r, c15.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
        runPureSeq_regs_eq blk9 c9 (emb8 j) (by simp [blk9, shiftPrefixCode])
      have hs0_15 : c15.data.regs s0 = outPtr := by
        simpa [c9, hs0] using runPureSeq_regs_eq blk9 c9 s0 (by simp [blk9, shiftPrefixCode])
      have hs1_15 : c15.data.regs s1 = totalLen - k := by
        simpa [c9, hs1] using runPureSeq_regs_eq blk9 c9 s1 (by simp [blk9, shiftPrefixCode])
      have hs2_15 : c15.data.regs s2 = m := by
        simpa [c9, hs2] using runPureSeq_regs_eq blk9 c9 s2 (by simp [blk9, shiftPrefixCode])
      have hs3_15 : c15.data.regs s3 = i := by
        simpa [c9, hs3] using runPureSeq_regs_eq blk9 c9 s3 (by simp [blk9, shiftPrefixCode])
      have hs4_15 : c15.data.regs s4 = outPtr + i := by
        simp [c15, blk9, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c9, hs0, hs3]
      have hs5_15 : c15.data.regs s5 = mem₀ (outPtr + i) >>> k := by
        simp [c15, blk9, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c9, hs0, hs3, hMemI]
      have hs6_15 : c15.data.regs s6 = i + 1 := by
        simp [c15, blk9, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c9, hs3]
      have e15 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) (c := c15)
        (by rw [hpc15]; exact hSlice 15 (by decide)) (by omega)
        (mem_card_of_subset_bound htch15 hBaseCard) (hMemMono _ _ htch15 hBaseMem)
      have ePre := (e7.trans e9).trans e15
      -- Merge branches (`i + 1 < m` vs `i + 1 = m`) at `pc = basePC + 24`
      have hTo24 : ∃ (k24 : ℕ) (c24 : RAMCfg (r + 8)),
          k24 ≤ 16 ∧ PureExec w T S memOK p k24 c c24 ∧ c24.pc = basePC + 24 ∧
          c24.data.regs s0 = outPtr ∧ c24.data.regs s1 = totalLen - k ∧ c24.data.regs s2 = m ∧
          c24.data.regs s3 = i ∧ c24.data.regs s4 = outPtr + i ∧
          c24.data.regs s5 = shiftedWord w k m mem₀ outPtr i ∧ c24.data.mem = c.data.mem ∧
          (∀ j : Fin r, c24.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
          c24.time = c.time + k24 ∧ c24.queries = c.queries ∧ c24.touched ⊆ touchedBase := by
        by_cases hNextLt : i + 1 < m
        · have hCond : c15.data.regs s6 < c15.data.regs s2 := by rw [hs6_15, hs2_15]; exact hNextLt
          simp only [hCond, ↓reduceIte] at ePre
          set c17 := { c15 with pc := basePC + 17, time := c15.time + 1 }
          have hMemI1 : c15.data.mem (outPtr + (i + 1)) = mem₀ (outPtr + i + 1) := by
            rw [hmem15, hRest _ (Or.inr (by omega)), Nat.add_assoc]
          have hAndLt : mem₀ (outPtr + i + 1) &&& (2 ^ k - 1) < 2 ^ k :=
            Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
          have hFitAnd : Fits w (mem₀ (outPtr + i + 1) &&& (2 ^ k - 1)) :=
            lt_of_lt_of_le hAndLt (Nat.pow_le_pow_right (by decide) hkw.le)
          have hFitShl : Fits w ((mem₀ (outPtr + i + 1) &&& (2 ^ k - 1)) <<< (w - k)) := by
            rw [Fits, Nat.shiftLeft_eq]
            have hm := Nat.mul_lt_mul_of_pos_right hAndLt (Nat.two_pow_pos (w - k))
            rwa [← Nat.pow_add, Nat.add_sub_cancel' hkw.le] at hm
          let blk17 := ((shiftPrefixCode (r := r) w k basePC).drop 17).take 7
          have hBlk17 : blk17.length = 7 := rfl
          have hOK17 : pureSeqOK w touchedBase blk17 c17 := by
            simp [blk17, shiftPrefixCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep,
              RAMData.set, RAMBinOp.eval, -Nat.and_two_pow_sub_one_eq_mod, c17, hs0_15, hs5_15, hs6_15, hMemI1]
            exact ⟨lt_of_le_of_lt (by omega) hFitOutM,
              hIcoSub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              hFitK, hFitAnd, hFitWK, hFitShl, Nat.or_lt_two_pow hFitLo hFitShl⟩
          have e17 := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk17 c17
            (fetch_of_slice hSlice (by decide) (by simp) rfl) htch15
            (by rw [hBlk17]; dsimp [c17]; omega) hOK17
          set c24 := runPureSeq blk17 c17
          refine ⟨15, c24, by decide, ePre.trans e17,
            by rw [runPureSeq_pc blk17 c17 hOK17, hBlk17],
            by simpa [c17, hs0_15] using runPureSeq_regs_eq blk17 c17 s0 (by simp [blk17, shiftPrefixCode]),
            by simpa [c17, hs1_15] using runPureSeq_regs_eq blk17 c17 s1 (by simp [blk17, shiftPrefixCode]),
            by simpa [c17, hs2_15] using runPureSeq_regs_eq blk17 c17 s2 (by simp [blk17, shiftPrefixCode]),
            by simpa [c17, hs3_15] using runPureSeq_regs_eq blk17 c17 s3 (by simp [blk17, shiftPrefixCode]),
            by simpa [c17, hs4_15] using runPureSeq_regs_eq blk17 c17 s4 (by simp [blk17, shiftPrefixCode]),
            ?_, (runPureSeq_mem_eq blk17 c17 (by simp [blk17, shiftPrefixCode])).trans hmem15,
            fun j => (runPureSeq_regs_eq blk17 c17 (emb8 j) (by simp [blk17, shiftPrefixCode])).trans (hEmb15 j),
            by rw [runPureSeq_time blk17 c17 hOK17, hBlk17]; dsimp [c17]; omega,
            (runPureSeq_queries blk17 c17).trans (runPureSeq_queries blk9 c9),
            runPureSeq_touched_subset blk17 c17 hOK17 htch15⟩
          simp [c24, blk17, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval,
            -Nat.and_two_pow_sub_one_eq_mod, c17, hs0_15, hs5_15, hs6_15, hMemI1, shiftedWord, hNextLt]
        · have hCond : ¬ c15.data.regs s6 < c15.data.regs s2 := by rw [hs6_15, hs2_15]; exact hNextLt
          simp only [hCond, ↓reduceIte] at ePre
          set c16 := { c15 with pc := c15.pc + 1, time := c15.time + 1 }
          have e16 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c16)
            (by rw [show c16.pc = basePC + 16 by dsimp [c16]; omega]; exact hSlice 16 (by decide))
            (by dsimp [c16]; omega)
            (mem_card_of_subset_bound htch15 hBaseCard) (hMemMono _ _ htch15 hBaseMem)
          exact ⟨9, _, by decide, ePre.trans e16, rfl, hs0_15, hs1_15, hs2_15, hs3_15, hs4_15,
            by simp [c16, shiftedWord, hNextLt, hs5_15], hmem15, hEmb15,
            by dsimp [c16]; omega, runPureSeq_queries blk9 c9, htch15⟩
      obtain ⟨k24, c24, hk24, e24, hpc24, hs0_24, hs1_24, hs2_24, hs3_24, hs4_24, hs5_24,
        hmem24, hemb24, htime24, hq24, htch24⟩ := hTo24
      let blk24 := ((shiftPrefixCode (r := r) w k basePC).drop 24).take 3
      have hBlk24 : blk24.length = 3 := rfl
      have hOK24 : pureSeqOK w touchedBase blk24 c24 := by
        simp [blk24, shiftPrefixCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, hs3_24, hs4_24]
        exact ⟨hIcoSub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), hFit1, hFitI1⟩
      have e24_3 := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk24 c24
        (fetch_of_slice hSlice (by decide) (by simp) hpc24) htch24
        (by rw [hBlk24]; omega) hOK24
      set c27 := runPureSeq blk24 c24
      have htch27 : c27.touched ⊆ touchedBase := runPureSeq_touched_subset blk24 c24 hOK24 htch24
      have e27 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c27)
        (by rw [runPureSeq_pc blk24 c24 hOK24, hBlk24, hpc24]; exact hSlice 27 (by decide))
        (by rw [runPureSeq_time blk24 c24 hOK24, hBlk24]; omega)
        (mem_card_of_subset_bound htch27 hBaseCard) (hMemMono _ _ htch27 hBaseMem)
      set cNext := { c27 with pc := basePC + 7, time := c27.time + 1 }
      have hMemNext : cNext.data.mem = Function.update c.data.mem (outPtr + i) (shiftedWord w k m mem₀ outPtr i) := by
        simp [cNext, c27, blk24, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, hs4_24, hs5_24, hmem24]
      obtain ⟨stepsRest, cEnd, hStepsRest, eRest, hpcE, hs0E, hs1E, hembE, htimeE, hqE, htchE,
        hDoneE, hRestE⟩ :=
        ih (i + 1) cNext (by omega) rfl
          (by simpa [hs0_24] using runPureSeq_regs_eq blk24 c24 s0 (by simp [blk24, shiftPrefixCode]))
          (by simpa [hs1_24] using runPureSeq_regs_eq blk24 c24 s1 (by simp [blk24, shiftPrefixCode]))
          (by simpa [hs2_24] using runPureSeq_regs_eq blk24 c24 s2 (by simp [blk24, shiftPrefixCode]))
          (by simp [cNext, c27, blk24, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs3_24])
          htch27 (by dsimp [cNext]; rw [runPureSeq_time blk24 c24 hOK24, hBlk24]; omega)
          (fun j hj => by
            rw [hMemNext]; by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne (by omega)]; exact hDone j (by omega))
          (fun a ha => by
            rw [hMemNext, Function.update_of_ne (by omega)]; exact hRest a (by omega))
      have hIter : PureExec w T S memOK p (k24 + 4) c cNext := by
        rw [hBlk24] at e24_3; simpa [Nat.add_assoc] using (e24.trans e24_3).trans e27
      refine ⟨(k24 + 4) + stepsRest, cEnd, by omega, hIter.trans eRest, hpcE, hs0E, hs1E,
        fun j => (hembE j).trans ((runPureSeq_regs_eq blk24 c24 (emb8 j)
          (by simp [blk24, shiftPrefixCode])).trans (hemb24 j)),
        by dsimp [cNext] at htimeE; rw [runPureSeq_time blk24 c24 hOK24, hBlk24] at htimeE; omega,
        hqE.trans ((runPureSeq_queries blk24 c24).trans hq24), htchE, hDoneE, hRestE⟩

/-- Complete `PureExec` specification of `shiftPrefixCode w k basePC` (`≤ 20 * m + 9` steps). -/
theorem shiftPrefixCode_exec {r w k basePC T S : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 28, p[basePC + j]? = (shiftPrefixCode (r := r) w k basePC)[j]?)
    (hk : 0 < k) (hkw : k < w)
    (outPtr : ℕ) (bs : List Bool) (hkl : k ≤ bs.length)
    (c : RAMCfg (r + 8)) (touchedBase : Finset ℕ)
    (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hIcoSub : Finset.Ico outPtr (outPtr + wordsFor w bs.length) ⊆ touchedBase)
    (htch : c.touched ⊆ touchedBase)
    (hpc : c.pc = basePC) (hs0 : c.data.regs s0 = outPtr) (hs1 : c.data.regs s1 = bs.length)
    (hMem : ∀ i < wordsFor w bs.length, c.data.mem (outPtr + i) = (packBits w bs).getD i 0)
    (hFitK : Fits w (2 ^ k - 1)) (hFitW : Fits w w)
    (hFitLen : Fits w (bs.length + w - 1)) (hFitOutM : Fits w (outPtr + wordsFor w bs.length))
    (hTime : c.time + 20 * wordsFor w bs.length + 9 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 20 * wordsFor w bs.length + 9 ∧ PureExec w T S memOK p steps c c' ∧
      c'.pc = basePC + 28 ∧ c'.data.regs s0 = outPtr ∧ c'.data.regs s1 = bs.length - k ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧ c'.queries = c.queries ∧ c'.touched ⊆ touchedBase ∧
      unpackWords w c'.data.mem outPtr (bs.length - k) = bs.drop k ∧
      (∀ a, a < outPtr ∨ outPtr + wordsFor w bs.length ≤ a → c'.data.mem a = c.data.mem a) := by
  have hw0 : 0 < w := by omega
  have hDivEq : (bs.length + (w - 1)) / w = wordsFor w bs.length := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; congr 1; omega
  let blk0 := ((shiftPrefixCode (r := r) w k basePC).drop 0).take 7
  have hBlk0 : blk0.length = 7 := rfl
  have hOK0 : pureSeqOK w touchedBase blk0 c := by
    simp [blk0, shiftPrefixCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, hs1, hDivEq]
    exact ⟨lt_of_le_of_lt (by omega) hFitW, by simpa [Nat.add_sub_assoc hw0] using hFitLen,
      hFitW, lt_of_le_of_lt (by omega) hFitOutM, lt_trans hkw hFitW,
      lt_of_le_of_lt (by omega) hFitLen, Nat.two_pow_pos w⟩
  have ePre := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk0 c
    (fetch_of_slice hSlice (by decide) (by simp) (by simpa using hpc)) htch
    (by rw [hBlk0]; omega) hOK0
  rw [hBlk0] at ePre
  set c7 := runPureSeq blk0 c
  obtain ⟨stepsL, c', hStepsL, eLoop, hpc', hs0', hs1', hemb', htime', hq', htch', hDone, hRest⟩ :=
    shiftPrefixLoop_exec (T := T) hMemMono p hSlice hk hkw outPtr bs.length (wordsFor w bs.length)
      c.data.mem touchedBase hBaseCard hBaseMem hIcoSub hFitK hFitW hFitOutM
      (fun j hj => by rw [hMem j hj]; exact packBits_getD_lt_two_pow hw0 bs j)
      (wordsFor w bs.length) 0 c7 (Nat.zero_add _)
      (by rw [runPureSeq_pc blk0 c hOK0, hpc]; rfl)
      (by simpa [hs0] using runPureSeq_regs_eq blk0 c s0 (by simp [blk0, shiftPrefixCode]))
      (by simp [c7, blk0, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs1])
      (by simp [c7, blk0, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs1, hDivEq])
      (by simp [c7, blk0, shiftPrefixCode, runPureSeq, pureSeqStep, RAMData.set])
      (runPureSeq_touched_subset blk0 c hOK0 htch)
      (by rw [runPureSeq_time blk0 c hOK0, hBlk0]; omega)
      (fun _ h => by omega) (fun a _ => congrFun (runPureSeq_mem_eq blk0 c (by simp [blk0, shiftPrefixCode])) a)
  refine ⟨7 + stepsL, c', by omega, ePre.trans eLoop, hpc', hs0', hs1',
    fun j => (hemb' j).trans (runPureSeq_regs_eq blk0 c (emb8 j) (by simp [blk0, shiftPrefixCode])),
    by rw [runPureSeq_time blk0 c hOK0, hBlk0] at htime'; omega,
    hq'.trans (runPureSeq_queries blk0 c), htch',
    unpackWords_shifted hk hkw c.data.mem c'.data.mem outPtr bs hkl hMem hDone, hRest⟩

end ShiftPrefixExec

/-! ## §4. `scanSmCorrCode`, `corrHandlerCode`, & `revDhHandlerCode` Execution Proofs -/

section ScanAndHandlerExec

/-- Complete `PureExec` specification of `scanSmCorrCode`: reads `mem[1..]` without any writes or
new touched cells and jumps to `corrPC` iff `tail.headD false = true`, else `fallPC`, in
`≤ 4 * bs.length + 20` steps. -/
theorem scanSmCorrCode_exec {r w basePC corrPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 20, p[basePC + j]? = (scanSmCorrCode (r := r) w basePC corrPC fallPC)[j]?)
    (hw64 : 64 ≤ w) (i : ℕ) (tail : List Bool) (bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (hCard : c.touched.card ≤ S) (hMemOK : memOK c.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c.touched)
    (hMem : ∀ j < wordsFor w bs.length, c.data.mem (1 + j) = (packBits w bs).getD j 0)
    (hTime : c.time + 4 * bs.length + 20 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 4 * bs.length + 20 ∧ PureExec w T S memOK p steps c c' ∧
      c'.pc = (if tail.headD false then corrPC else fallPC) ∧
      c'.data.mem = c.data.mem ∧ c'.touched = c.touched ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧ c'.queries = c.queries := by
  have hw0 : 0 < w := by omega
  have hILen := (natEncode_pair_bit i tail).2.2
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  let blk0 := ((scanSmCorrCode (r := r) w basePC corrPC fallPC).drop 0).take 4
  have hBlk0 : blk0.length = 4 := rfl
  have hOK0 : pureSeqOK w c.touched blk0 c := by
    simp only [blk0, scanSmCorrCode, List.drop, List.take, pureSeqOK, pureSeqStepOK]
    exact ⟨lt_of_le_of_lt (by omega) hFitW, hFitW, lt_of_le_of_lt (by omega) hFitW,
      lt_of_le_of_lt (by omega) hFitW, trivial⟩
  have ePre := pureExec_runPureSeq_eq (T := T) hCard hMemOK blk0 c
    (fetch_of_slice hSlice (by decide) (by simp) (by simpa using hpc)) rfl
    (by rw [hBlk0]; omega) hOK0
  rw [hBlk0] at ePre
  set c4 := runPureSeq blk0 c
  obtain ⟨c12, eLoop, hpc12, hs0_12, hs1_12, hs2_12, _, _, hmem12, htch12, hemb12, htime12, hq12⟩ :=
    skipNatLoop_exec (T := T) (loopPC := basePC + 4) p
      (hSlice 4 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 5 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 6 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 7 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 8 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 9 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 10 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 11 (by decide))
      hw0 i tail bs hbs htail hFitLen hFitW c hCard hMemOK hInTch hMem (natToBits i).length 0 c4 (Nat.zero_add _)
      (by rw [runPureSeq_pc blk0 c hOK0, hpc]; rfl)
      (by simp [c4, blk0, scanSmCorrCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c4, blk0, scanSmCorrCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c4, blk0, scanSmCorrCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c4, blk0, scanSmCorrCode, runPureSeq, pureSeqStep, RAMData.set])
      (runPureSeq_mem_eq blk0 c (by simp [blk0, scanSmCorrCode]))
      (runPureSeq_touched_eq blk0 c hOK0 rfl)
      (by rw [runPureSeq_time blk0 c hOK0, hBlk0]; omega)
  have hPos : 3 + 2 * (natToBits i).length < bs.length := by omega
  obtain ⟨c18, eRead, hpc18, _, _, hs2_18, _, hs5_18, _, hmem18, htch18, hemb18, htime18, hq18⟩ :=
    readBitAt_exec (T := T) p (basePC + 12)
      (hSlice 12 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 13 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 14 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 15 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 16 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 17 (by decide))
      hw0 bs _ hPos hFitLen hFitW c12 (by omega) hs0_12 hs1_12 hs2_12
      (htch12 ▸ hCard) (htch12 ▸ hMemOK) (htch12 ▸ hInTch) (fun j hj => (congrFun hmem12 _).trans (hMem j hj))
      (by rw [runPureSeq_time blk0 c hOK0, hBlk0] at htime12; omega)
  have hTailBit : bs.getD (3 + 2 * (natToBits i).length) false = tail.headD false := by
    rw [hbs, show 3 + 2 * (natToBits i).length = (BitCodec.encode i).length + 1 by omega]
    cases tail with | nil => simp at htail | cons b rest => simp [List.getD_eq_getElem?_getD]
  rw [hTailBit] at hs5_18
  have htch18' : c18.touched = c.touched := htch18.trans htch12
  have hmem18' : c18.data.mem = c.data.mem := hmem18.trans hmem12
  have hemb18' : ∀ j : Fin r, c18.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
    (hemb18 j).trans ((hemb12 j).trans (runPureSeq_regs_eq blk0 c (emb8 j) (by simp [blk0, scanSmCorrCode])))
  have ht18 : c18.time = c.time + (4 + 8 * ((natToBits i).length + 1) + 6) := by
    rw [runPureSeq_time blk0 c hOK0, hBlk0] at htime12; omega
  have hq18' : c18.queries = c.queries := hq18.trans (hq12.trans (runPureSeq_queries blk0 c))
  have e18 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c18)
    (by rw [hpc18]; exact hSlice 18 (by decide)) (by omega) (htch18' ▸ hCard) (htch18' ▸ hMemOK)
  have eAll := ((ePre.trans eLoop).trans eRead).trans e18
  cases hHead : tail.headD false
  · have hNe : c18.data.regs s5 ≠ c18.data.regs s2 := by rw [hs5_18, hs2_18, hHead]; decide
    simp only [hNe, ↓reduceIte] at eAll
    set c19 := { c18 with pc := c18.pc + 1, time := c18.time + 1 }
    have e19 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c19)
      (by rw [show c19.pc = basePC + 19 by dsimp [c19]; omega]; exact hSlice 19 (by decide))
      (by dsimp [c19]; omega) (htch18' ▸ hCard) (htch18' ▸ hMemOK)
    exact ⟨_, _, by omega, eAll.trans e19, rfl, hmem18', htch18', hemb18', by dsimp [c19]; omega, hq18'⟩
  · have hEq : c18.data.regs s5 = c18.data.regs s2 := by rw [hs5_18, hs2_18, hHead]; rfl
    simp only [hEq, ↓reduceIte] at eAll
    exact ⟨_, _, by omega, eAll, rfl, hmem18', htch18', hemb18', by dsimp; omega, hq18'⟩

/-- Complete execution of `corrHandlerCode`: 4 pure steps + 1 `.halt`, returning `[false]` (`none`)
with 0 oracle queries, touching only `mem[0]` (`0 ∈ c.touched`). -/
theorem corrHandlerCode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w basePC T Q S fuel : ℕ} {memOK : Finset ℕ → Prop} {ansW : W.Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop} {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 5, p[basePC + j]? = (corrHandlerCode (r := r))[j]?)
    (hw0 : 0 < w) (hFit1 : Fits w 1)
    {c : RAMCfg (r + 8)} (h0Tch : 0 ∈ c.touched) (hpc : c.pc = basePC)
    (hTime : c.time + 6 ≤ T) (hFuel : 5 ≤ fuel) (hq : c.queries ≤ Q)
    (hCard : c.touched.card ≤ S) (hMemOK : memOK c.touched)
    (hPost : ∀ c' : RAMCfg (r + 8),
      c'.data.mem = Function.update c.data.mem 0 0 →
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) →
      c'.touched = c.touched → c'.queries = c.queries → c'.time = c.time + 6 →
      post [false] ⟨c'.data, c'.touched⟩) :
    ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ c' : RAMCfg (r + 8),
      c'.data.mem = Function.update c.data.mem 0 0 ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.touched = c.touched ∧
      ramRunWithin (spec := W) w RAMMacros.none p T fuel c = pure (some ([false], c')) := by
  let blk := ((corrHandlerCode (r := r)).drop 0).take 4
  have hBlk : blk.length = 4 := rfl
  have hOK : pureSeqOK w c.touched blk c := by
    simp [blk, corrHandlerCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set]
    exact ⟨Nat.two_pow_pos w, h0Tch, hFit1⟩
  have ePre := pureExec_runPureSeq_eq (T := T) hCard hMemOK blk c
    (fetch_of_slice hSlice (by decide) (by simp) (by simpa using hpc)) rfl
    (by rw [hBlk]; omega) hOK
  rw [hBlk] at ePre
  set c4 := runPureSeq blk c
  have htch4 : c4.touched = c.touched := runPureSeq_touched_eq blk c hOK rfl
  have htime4 : c4.time = c.time + 4 := runPureSeq_time blk c hOK
  have hs0_4 : c4.data.regs s0 = 0 := by
    simp [c4, blk, corrHandlerCode, runPureSeq, pureSeqStep, RAMData.set]
  have hs1_4 : c4.data.regs s1 = 1 := by
    simp [c4, blk, corrHandlerCode, runPureSeq, pureSeqStep, RAMData.set]
  have hmem4 : c4.data.mem = Function.update c.data.mem 0 0 := by
    simp [c4, blk, corrHandlerCode, runPureSeq, pureSeqStep, RAMData.set]
  have hwf1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
  have h4 : p[c4.pc]? = some (.halt s0 s1) := by
    rw [runPureSeq_pc blk c hOK, hpc]; exact hSlice 4 (by decide)
  have hOut : unpackWords w c4.data.mem 0 1 = [false] := by
    unfold unpackWords; rw [hwf1]
    simp only [List.range_one, List.flatMap_singleton, add_zero, hmem4, Function.update_self,
      _root_.MainSecurity.wordBits]
    cases w with | zero => omega | succ w' => simp [List.ofFn_succ]
  set cEnd := { c4 with time := c4.time + 2, touched := c4.touched ∪ Finset.Ico 0 1 }
  have hStep4 : ramStepWithin (spec := W) w RAMMacros.none T p c4 = pure (.halt [false] cEnd) := by
    unfold ramStepWithin ramInstrPreCost ramStep; rw [h4]; dsimp only
    simp only [hs0_4, hs1_4, hwf1, Nat.zero_add]
    simp [show c4.time + (1 + 1) ≤ T by omega, hFit1, hOut, cEnd, Nat.add_assoc]
  have htchEnd : cEnd.touched = c.touched := by
    dsimp [cEnd]; rw [htch4, show Finset.Ico 0 1 = {0} by ext x; simp]
    ext x; simp; intro hx; subst hx; exact h0Tch
  have hembEnd : ∀ j : Fin r, cEnd.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
    runPureSeq_regs_eq blk c (emb8 j) (by simp [blk, corrHandlerCode])
  have hq4 : c4.queries = c.queries := runPureSeq_queries blk c
  obtain ⟨f', rfl⟩ : ∃ f', fuel = 4 + (f' + 1) := ⟨fuel - 5, by omega⟩
  refine ⟨ePre.ramRunHaltsAt hq ?_, ePre.ramCanonQueriesWhere ?_, cEnd, hmem4, hembEnd, htchEnd, ?_⟩
  · refine ⟨by omega, hq4 ▸ hq, htch4 ▸ hCard, htch4 ▸ hMemOK,
      by unfold _root_.MainSecurity.ramQueryPreOK; rw [h4]; trivial, fun st hst => ?_⟩
    rw [hStep4, mem_supportAnsAt_pure] at hst; subst hst
    exact ⟨by dsimp [cEnd]; omega, hq4 ▸ hq, htchEnd ▸ hCard, htchEnd ▸ hMemOK,
      hPost cEnd hmem4 hembEnd htchEnd hq4 (by dsimp [cEnd]; omega)⟩
  · refine ⟨by rw [h4]; trivial, fun st hst => ?_⟩
    rw [hStep4, mem_supportAnsAt_pure] at hst; subst hst; trivial
  · rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStep4, pure_bind]

/-- Complete execution of `revDhHandlerCode w qConst qLen basePC`:
writes `qConst` (`qLen` bits) at `mem[0]`, issues 1 canonical `.query` for `q0 : W.Domain`,
shifts out the `qLen`-bit prefix in place via `shiftPrefixCode`, and halts with
`BitCodec.encode ans` (`= (BitCodec.encode ⟨q0, ans⟩).drop qLen`), touching only
`[0, wordsFor w (qLen + ansW q0))` and leaving registers `0..r-1` and memory `≥ wordsFor w (qLen + ansW q0)`
completely untouched. -/
theorem revDhHandlerCode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w qConst qLen basePC T Q S fuel : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 34, p[basePC + j]? = (revDhHandlerCode (r := r) w qConst qLen basePC)[j]?)
    (hqLen0 : 0 < qLen) (hqLenW : qLen < w)
    (q0 : W.Domain) [BitCodec (W.Range q0)]
    (hQEncLen : (BitCodec.encode q0).length = qLen)
    (hQEncNat : bitsToNat (BitCodec.encode q0) = qConst)
    (hQDec : BitCodec.decode (α := W.Domain) (BitCodec.encode q0) = some (q0, []))
    (hQBuf : qBufOK qLen (BitCodec.encode q0))
    (hPairEnc : ∀ ans : W.Range q0,
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).drop qLen =
        BitCodec.encode (α := W.Range q0) ans ∧
      qLen ≤ (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (mMax : ℕ) (hmMax : max 1 (wordsFor w (qLen + ansW q0)) ≤ mMax)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range mMax ⊆ touchedBase) (htch : c.touched ⊆ touchedBase)
    (hFitK : Fits w (2 ^ qLen - 1)) (hFitW : Fits w w)
    (hFitAns : Fits w (qLen + ansW q0 + w - 1)) (hFitM : Fits w mMax)
    (hq1 : c.queries + 1 ≤ Q) (hTime : c.time + 22 * mMax + 20 ≤ T) (hFuel : 20 * mMax + 15 ≤ fuel)
    (hPost : ∀ (ans : W.Range q0) (c' : RAMCfg (r + 8)),
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 →
      (∀ a ≥ mMax, c'.data.mem a = c.data.mem a) →
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) →
      c'.touched ⊆ touchedBase → c'.queries = c.queries + 1 →
      post (BitCodec.encode (α := W.Range q0) ans) ⟨c'.data, c'.touched⟩) :
    ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ snapOf : W.Range q0 → RAMSnapshot (r + 8),
      (∀ ans, ShortAnsAt W ansW q0 ans → post (BitCodec.encode (α := W.Range q0) ans) (snapOf ans)) ∧
      _root_.MainSecurity.eqOnAnsAt (spec := W) ansW
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T fuel c)
        (do let ans ← (query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))
            pure (some (BitCodec.encode (α := W.Range q0) ans, snapOf ans))) := by
  have hw0 : 0 < w := by omega
  have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
  have hBitsLt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length := fun bs => by
    induction bs with
    | nil => simp [bitsToNat]
    | cons b bs ih => simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega
  have hFitQConst : Fits w qConst := by
    rw [← hQEncNat, Fits]
    exact lt_of_lt_of_le (hBitsLt _) (Nat.pow_le_pow_right (by decide) (by rw [hQEncLen]; omega))
  have hwfQ : wordsFor w qLen = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm1 : 1 ≤ mMax := le_trans (le_max_left _ _) hmMax
  have h0Mem : 0 ∈ touchedBase := hRangeSub (Finset.mem_range.mpr (by omega))
  let blk := ((revDhHandlerCode (r := r) w qConst qLen basePC).drop 0).take 4
  have hBlk : blk.length = 4 := rfl
  have hOK : pureSeqOK w touchedBase blk c := by
    simp [blk, revDhHandlerCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set]
    exact ⟨Nat.two_pow_pos w, hFitQConst, h0Mem, lt_trans hqLenW hFitW⟩
  have ePre := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk c
    (fetch_of_slice hSlice (by decide) (by simp) (by simpa using hpc)) htch
    (by rw [hBlk]; omega) hOK
  rw [hBlk] at ePre
  set c4 := runPureSeq blk c
  have hpc4 : c4.pc = basePC + 4 := by rw [runPureSeq_pc blk c hOK, hpc]; rfl
  have htime4 : c4.time = c.time + 4 := runPureSeq_time blk c hOK
  have htch4 : c4.touched ⊆ touchedBase := runPureSeq_touched_subset blk c hOK htch
  have hq4 : c4.queries = c.queries := runPureSeq_queries blk c
  have hs0_4 : c4.data.regs s0 = 0 := by
    simp [c4, blk, revDhHandlerCode, runPureSeq, pureSeqStep, RAMData.set]
  have hs2_4 : c4.data.regs s2 = qLen := by
    simp [c4, blk, revDhHandlerCode, runPureSeq, pureSeqStep, RAMData.set]
  have hmem4 : c4.data.mem = Function.update c.data.mem 0 qConst := by
    simp [c4, blk, revDhHandlerCode, runPureSeq, pureSeqStep, RAMData.set]
  have hUnpackQ : unpackWords w c4.data.mem 0 qLen = BitCodec.encode q0 := by
    have hpack : packBits w (BitCodec.encode q0) = [qConst] := by
      unfold packBits; rw [hQEncLen, hwfQ, ← hQEncNat]
      cases hq : BitCodec.encode q0 with
      | nil => rw [hq] at hQEncLen; simp at hQEncLen; omega
      | cons b bs =>
          have htake : (b :: bs).take w = b :: bs := List.take_of_length_le (by rw [← hq, hQEncLen]; omega)
          simp [_root_.MainSecurity.packBitsAux, htake]
    have hww : writeWords c4.data.mem 0 (packBits w (BitCodec.encode q0)) = c4.data.mem := by
      funext a; rw [hpack]; simp only [writeWords, List.length_singleton]
      split_ifs with h
      · have ha0 : a = 0 := by omega
        subst ha0; simp [hmem4]
      · rfl
    have := unpackWords_writeWords_packBits hw0 c4.data.mem 0 (BitCodec.encode q0)
    rw [hQEncLen, hww] at this; exact this
  have h4 : p[c4.pc]? = some (.query s0 s2 s0 s1) := by rw [hpc4]; exact hSlice 4 (by decide)
  let mkC5 (ans : W.Range q0) : RAMCfg (r + 8) :=
    let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    { pc := basePC + 5
      data := ⟨Function.update c4.data.regs s1 bits.length, writeWords c4.data.mem 0 ws⟩
      time := c4.time + 1 + 1 + ws.length
      queries := c4.queries + 1
      touched := c4.touched ∪ Finset.Ico 0 1 ∪ Finset.Ico 0 ws.length }
  have hStep4 :
      ramStepWithin (spec := W) w RAMMacros.none T p c4 =
        (do let ans ← (query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))
            let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
            let ws := packBits w bits
            if Fits w bits.length ∧ Fits w (0 + ws.length) then
              if c4.time + 1 + 1 + ws.length ≤ T then pure (.next (mkC5 ans)) else pure .fault
            else pure .fault) := by
    unfold ramStepWithin ramInstrPreCost ramStep; rw [h4]; dsimp only
    simp only [hs0_4, hs2_4, hwfQ, Nat.zero_add, show c4.time + (1 + 1) ≤ T by omega, ↓reduceIte,
      hFit1, hUnpackQ, hQDec, bind_assoc]
    congr 1; funext ans
    split_ifs <;> simp [mkC5, hpc4, Nat.add_assoc] <;> omega
  have hAnsBounds : ∀ ans : W.Range q0, ShortAnsAt W ansW q0 ans →
      let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
      bits.length ≤ qLen + ansW q0 ∧ (packBits w bits).length ≤ mMax ∧
      Fits w bits.length ∧ Fits w (0 + (packBits w bits).length) ∧
      c4.time + 1 + 1 + (packBits w bits).length ≤ T := fun ans hSh => by
    have hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
      rw [← hQEncLen]; exact hSh
    have hwsLe : (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ mMax := by
      rw [packBits_length hw0]
      exact le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w hSh')
        (le_trans (le_max_right _ _) hmMax)
    exact ⟨hSh', hwsLe, lt_of_le_of_lt (by omega) hFitAns, lt_of_le_of_lt (by omega) hFitM, by omega⟩
  have hCont : ∀ (ans : W.Range q0),
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 →
      let c5 := mkC5 ans
      ramRunHaltsAt W w p T Q S ansW memOK post (fuel - 5) c5 ∧
      ramCanonQueriesWhere W w qBufOK p T ansW (fuel - 5) c5 ∧
      ∃ cEnd, post (BitCodec.encode ans) ⟨cEnd.data, cEnd.touched⟩ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T (fuel - 5) c5 =
          pure (some (BitCodec.encode ans, cEnd)) := by
    intro ans hSh
    let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    have hwsLen : ws.length = wordsFor w bits.length := packBits_length hw0 bits
    have hmLe : wordsFor w bits.length ≤ mMax :=
      le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w hSh)
        (le_trans (le_max_right _ _) hmMax)
    let c5 := mkC5 ans
    have htch5 : c5.touched ⊆ touchedBase := Finset.union_subset (Finset.union_subset htch4
      (fun x hx => by rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))))
      (fun x hx => by rw [Finset.mem_Ico, hwsLen] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega)))
    have hShiftSlice : ∀ j < 28, p[(basePC + 5) + j]? = (shiftPrefixCode (r := r) w qLen (basePC + 5))[j]? := by
      intro j hj
      rw [show (basePC + 5) + j = basePC + (5 + j) by omega, hSlice (5 + j) (by omega)]
      dsimp only [revDhHandlerCode]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]; simp
    have hMem5 : ∀ j < wordsFor w bits.length, c5.data.mem (0 + j) = (packBits w bits).getD j 0 := by
      intro j hj; dsimp only [c5, mkC5, writeWords]
      have hj' : j < (packBits w bits).length := hwsLen.symm ▸ hj
      dsimp only [bits] at hj' ⊢
      simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero, hj', ↓reduceIte]
    obtain ⟨hDrop, hQLenLe⟩ := hPairEnc ans
    obtain ⟨stepsS, cSh, hStepsS, eShift, hpcSh, hs0Sh, hs1Sh, hembSh, htimeSh, hqSh, htchSh,
      hUnpackSh, hMemOutSh⟩ :=
      shiftPrefixCode_exec (T := T) hMemMono p hShiftSlice hqLen0 hqLenW 0 bits hQLenLe c5 touchedBase
        hBaseCard hBaseMem
        (fun x hx => by rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega)))
        htch5 rfl
        (by simp [c5, mkC5, hs0_4])
        (by dsimp [c5, mkC5]; exact Function.update_self _ _ _) hMem5 hFitK hFitW
        (lt_of_le_of_lt (by dsimp only [bits]; omega) hFitAns) (lt_of_le_of_lt (by omega) hFitM)
        (by dsimp [c5, mkC5]; rw [hwsLen]; omega)
    have hHaltPC : p[cSh.pc]? = some (.halt s0 s1) := by
      rw [show cSh.pc = basePC + 33 by omega, hSlice 33 (by decide)]; rfl
    have hNwLe : wordsFor w (bits.length - qLen) ≤ mMax :=
      le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w (Nat.sub_le _ _)) hmLe
    set cEnd := { cSh with time := cSh.time + 1 + wordsFor w (bits.length - qLen),
                           touched := cSh.touched ∪ Finset.Ico 0 (0 + wordsFor w (bits.length - qLen)) }
    have hStepHalt : ramStepWithin (spec := W) w RAMMacros.none T p cSh =
        pure (.halt (BitCodec.encode (α := W.Range q0) ans) cEnd) := by
      unfold ramStepWithin ramInstrPreCost ramStep; rw [hHaltPC]; dsimp only
      have hT1 : cSh.time + (1 + wordsFor w (bits.length - qLen)) ≤ T := by
        dsimp [c5, mkC5] at htimeSh; rw [hwsLen] at htimeSh; omega
      have hT2 : cSh.time + 1 + wordsFor w (bits.length - qLen) ≤ T := by omega
      have hF : Fits w (wordsFor w (bits.length - qLen)) := lt_of_le_of_lt (by omega) hFitM
      simp only [hs0Sh, hs1Sh, Nat.zero_add, hT1, hT2, hF, ↓reduceIte, pure_bind, hUnpackSh, cEnd]
      dsimp only [bits]; rw [hDrop]
    have htchEnd : cEnd.touched ⊆ touchedBase := Finset.union_subset htchSh fun x hx => by
      rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
    have hMemEnd : ∀ a ≥ mMax, cEnd.data.mem a = c.data.mem a := fun a ha => by
      refine (hMemOutSh a (Or.inr (by omega))).trans ?_
      have h2 : c5.data.mem a = c4.data.mem a := by
        dsimp only [c5, mkC5, writeWords]; rw [ite_eq_right_iff]; intro h; rw [hwsLen] at h; omega
      exact h2.trans (by rw [hmem4, Function.update_of_ne (by omega)])
    have hembEnd : ∀ j : Fin r, cEnd.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
      (hembSh j).trans ((by simp [c5, mkC5] : c5.data.regs (emb8 j) = c4.data.regs (emb8 j)).trans
        (runPureSeq_regs_eq blk c (emb8 j) (by simp [blk, revDhHandlerCode])))
    have hqSh' : cSh.queries = c.queries + 1 := hqSh.trans (by dsimp [c5, mkC5]; omega)
    obtain ⟨fRem, hfRem⟩ : ∃ fRem, fuel - 5 = stepsS + (fRem + 1) := ⟨fuel - 5 - stepsS - 1, by omega⟩
    rw [hfRem]
    refine ⟨eShift.ramRunHaltsAt (by dsimp [c5, mkC5]; omega) ?_, eShift.ramCanonQueriesWhere ?_, cEnd,
      hPost ans cEnd hSh hMemEnd hembEnd htchEnd hqSh', ?_⟩
    · refine ⟨by dsimp [c5, mkC5] at htimeSh; rw [hwsLen] at htimeSh; omega, hqSh' ▸ hq1,
        mem_card_of_subset_bound htchSh hBaseCard, hMemMono _ _ htchSh hBaseMem,
        by unfold _root_.MainSecurity.ramQueryPreOK; rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepHalt, mem_supportAnsAt_pure] at hst; subst hst
      exact ⟨by dsimp [cEnd, c5, mkC5] at htimeSh ⊢; rw [hwsLen] at htimeSh; omega, hqSh' ▸ hq1,
        mem_card_of_subset_bound htchEnd hBaseCard, hMemMono _ _ htchEnd hBaseMem,
        hPost ans cEnd hSh hMemEnd hembEnd htchEnd hqSh'⟩
    · refine ⟨by rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepHalt, mem_supportAnsAt_pure] at hst; subst hst; trivial
    · rw [eShift.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStepHalt, pure_bind]
  obtain ⟨f4, hf4⟩ : ∃ f4, fuel = 4 + (f4 + 1) := ⟨fuel - 5, by omega⟩
  have hf4Eq : f4 = fuel - 5 := by omega
  rw [hf4]
  refine ⟨ePre.ramRunHaltsAt (by omega) ?_, ePre.ramCanonQueriesWhere ?_, ?_⟩
  · refine ⟨by omega, by omega, mem_card_of_subset_bound htch4 hBaseCard, hMemMono _ _ htch4 hBaseMem,
      ?_, fun st hst => ?_⟩
    · unfold _root_.MainSecurity.ramQueryPreOK; rw [h4]; dsimp only
      simp only [hs0_4, hs2_4, hwfQ, Nat.zero_add]
      have hSub : c4.touched ∪ Finset.Ico 0 1 ⊆ touchedBase := Finset.union_subset htch4 fun x hx => by
        rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
      exact ⟨hq4 ▸ hq1, mem_card_of_subset_bound hSub hBaseCard, hMemMono _ _ hSub hBaseMem⟩
    · rw [hStep4, mem_supportAnsAt_query_inr_bind] at hst
      obtain ⟨ans, hSh, hst⟩ := hst
      obtain ⟨hSh', -, hF1, hF2, hTLe⟩ := hAnsBounds ans hSh
      simp only [hF1, hF2, and_self, ↓reduceIte, hTLe, mem_supportAnsAt_pure] at hst
      subst hst; rw [hf4Eq]; exact (hCont ans hSh').1
  · refine ⟨by rw [h4]; intro _; rw [hs0_4, hs2_4, hUnpackQ]; exact hQBuf, fun st hst => ?_⟩
    rw [hStep4, mem_supportAnsAt_query_inr_bind] at hst
    obtain ⟨ans, hSh, hst⟩ := hst
    obtain ⟨hSh', -, hF1, hF2, hTLe⟩ := hAnsBounds ans hSh
    simp only [hF1, hF2, and_self, ↓reduceIte, hTLe, mem_supportAnsAt_pure] at hst
    subst hst; rw [hf4Eq]; exact (hCont ans hSh').2.1
  · classical
    let snapOf : W.Range q0 → RAMSnapshot (r + 8) := fun ans =>
      if h : ShortAnsAt W ansW q0 ans then
        let cEnd := (hCont ans (hAnsBounds ans h).1).2.2.choose
        ⟨cEnd.data, cEnd.touched⟩
      else RAMSnapshot.empty (r + 8)
    refine ⟨snapOf, fun ans hSh => by
      simp only [snapOf, hSh, ↓reduceDIte]
      exact (hCont ans (hAnsBounds ans hSh).1).2.2.choose_spec.1, ?_⟩
    unfold _root_.MainSecurity.eqOnAnsAt
    rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStep4]
    have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
        (query (spec := unifSpec + W) (.inr q0)) =
        _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) := by simp [OracleSpec.query]
    simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp, simulateQ_bind, hQ,
      _root_.MainSecurity.restrictAnsAt, pure_bind]
    congr 1; funext ⟨ans, hSh⟩
    obtain ⟨hSh', -, hF1, hF2, hTLe⟩ := hAnsBounds ans hSh
    simp only [hF1, hF2, and_self, ↓reduceIte, hTLe, simulateQ_pure, pure_bind]
    rw [hf4Eq, (hCont ans hSh').2.2.choose_spec.2]
    simp [snapOf, hSh]

end ScanAndHandlerExec

/-! ## §5. `shiftLift8` Honest-Oracle Transfer & `Q ≤ 1` Answer-Budget Congruence -/

section ShiftLiftAndOneQuery

/-- Restore the upper 8 scratch registers `hiRegs[r..r+7]` onto a `RAMData r`. -/
@[expose] def unproj8Data {r : ℕ} (hiRegs : Fin (r + 8) → ℕ) (d : RAMData r) : RAMData (r + 8) :=
  ⟨fun j => if h : j.val < r then d.regs ⟨j.val, h⟩ else hiRegs j, d.mem⟩

/-- Restore the upper 8 scratch registers `hiRegs[r..r+7]` onto a `RAMSnapshot r`. -/
@[expose] def unproj8 {r : ℕ} (hiRegs : Fin (r + 8) → ℕ) (s : RAMSnapshot r) : RAMSnapshot (r + 8) :=
  ⟨unproj8Data hiRegs s.data, s.touched⟩

theorem proj8_unproj8 {r : ℕ} (hiRegs : Fin (r + 8) → ℕ) (s : RAMSnapshot r) :
    proj8 (unproj8 hiRegs s) = s := by
  cases s with
  | mk d t =>
      cases d with
      | mk regs mem =>
          simp only [proj8, proj8Data, unproj8, unproj8Data, emb8]
          congr 1; congr 1; funext j; simp [j.isLt]

private theorem support_restrictHonest_subset_supportAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a) {α : Type}
    (oa : OracleComp (unifSpec + W) α) (x : α)
    (hx : x ∈ support (simulateQ (restrictHonest (spec := W) P) oa)) :
    x ∈ supportAnsAt (spec := W) ansW oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa [supportAnsAt] using hx
  | query_bind q mx ihq =>
      rcases q with u | q'
      · simp only [simulateQ_query_bind, restrictHonest, mem_support_bind_iff] at hx
        obtain ⟨a, _, hx⟩ := hx
        change x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= mx)
        rw [mem_supportAnsAt_query_inl_bind]; exact ⟨a, ihq a hx⟩
      · simp only [simulateQ_query_bind, restrictHonest, mem_support_bind_iff] at hx
        obtain ⟨a, haMem, hx⟩ := hx; simp at haMem
        change x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q') >>= mx)
        rw [mem_supportAnsAt_query_inr_bind]; exact ⟨a, hP q' a haMem, ihq a hx⟩

private theorem none_not_mem_support_ramRunWithin_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₀ Q S : ℕ} {p₀ : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) {c' : RAMCfg r},
      ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel c' →
      none ∉ support (simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c'))
  | 0, _, hH => False.elim hH
  | fuel + 1, c', hH => by
      have hNext := hH.2.2.2.2.2
      rw [_root_.MainSecurity.ramRunWithin.eq_def, simulateQ_bind, mem_support_bind_iff]
      rintro ⟨st, hst, hnone⟩
      have hInSupp := support_restrictHonest_subset_supportAnsAt hP _ st hst
      cases st with
      | fault => exact hNext .fault hInSupp
      | halt _ _ => simp at hnone
      | next c'' => exact none_not_mem_support_ramRunWithin_of_halts hP fuel (hNext (.next c'') hInSupp) hnone

private theorem evalRAMPhase_of_ramRunWithin_restrictHonest_gen {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₀ T Q S steps : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {memOK₀ : Finset ℕ → Prop} {post₀ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot (r + 8)} {snap₀ : RAMSnapshot r} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c₀)
    (hLoad₁ : _root_.MainSecurity.ramLoad w snap₀ bs = some c₁)
    (hStepsLe : steps ≤ T) (hProl : PureExec w T S memOK p steps c₀ c)
    (hHalt : ramRunHaltsAt W w p₀ T₀ Q S ansW memOK₀ post₀ T₀ c₁)
    (snapFn : List Bool → RAMSnapshot r → RAMSnapshot (r + 8))
    (hRunEq :
      ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
        simulateQ (restrictHonest (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c)) =
      ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁))) :
    simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun (out, s₀) => (out, snapFn out s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ snap₀ bs) := by
  have hLHS : simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun o => match o with | some p' => p' | none => ([], RAMSnapshot.empty (r + 8))) <$>
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c)) := by
    unfold _root_.MainSecurity.evalRAMPhase _root_.MainSecurity.ramRunPhase
    rw [hLoad]; dsimp only
    have hR := hProl.ramRunWithin (W := W) (fuel := T - steps)
    rw [Nat.add_sub_cancel' hStepsLe] at hR; rw [hR]
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    exact bind_congr fun o => by cases o <;> simp
  have hRHS : (fun (out, s₀) => (out, snapFn out s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ snap₀ bs) =
      (fun o => match o with | some p' => p' | none => ([], snapFn [] (RAMSnapshot.empty r))) <$>
        ((fun o => o.map fun (out, c') => (out, snapFn out ⟨c'.data, c'.touched⟩)) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁)) := by
    unfold _root_.MainSecurity.evalRAMPhase _root_.MainSecurity.ramRunPhase
    rw [hLoad₁]; dsimp only
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    exact bind_congr fun o => by cases o <;> simp
  rw [hLHS, hRHS, hRunEq, Functor.map_map, Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => exact absurd ho (none_not_mem_support_ramRunWithin_of_halts hP T₀ hHalt)
  | some p' => rfl

/-- Transfer `eqOnAnsAt ansW` to `simulateQ (restrictHonest P)` whenever `P` refines
`ShortAnsAt W ansW`. -/
theorem eqOnAnsAt_to_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a) {α : Type}
    {x y : OracleComp (unifSpec + W) α}
    (hEq : _root_.MainSecurity.eqOnAnsAt (spec := W) ansW x y) :
    simulateQ (restrictHonest (spec := W) P) x = simulateQ (restrictHonest (spec := W) P) y := by
  let dropImpl : QueryImpl (unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ansW)
      (OracleComp (unifSpec + specHonest (spec := W) P)) := fun q =>
    match q with
    | .inl u => liftM ((unifSpec + specHonest (spec := W) P).query (.inl u))
    | .inr q' => (fun ⟨a, ha⟩ => ⟨a, hP q' a ha⟩) <$>
        liftM ((unifSpec + specHonest (spec := W) P).query (.inr q'))
  have hComp : ∀ z : OracleComp (unifSpec + W) α,
      simulateQ dropImpl (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW) z) =
        simulateQ (restrictHonest (spec := W) P) z := fun z => by
    induction z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | q'
        · simp only [_root_.MainSecurity.restrictAnsAt, restrictHonest, simulateQ_bind,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, dropImpl]
          exact bind_congr ih
        · simp only [_root_.MainSecurity.restrictAnsAt, restrictHonest, map_eq_bind_pure_comp,
            Function.comp, bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, dropImpl]
          exact bind_congr fun (x : Subtype _) => ih x.1
  rw [← hComp x, ← hComp y, hEq]

/-- Shared non-query single-step support congruence & query-count preservation. -/
private theorem ramStepWithin_noQuery_congr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ} {c : RAMCfg r}
    (hNotQ : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen)) :
    supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none T p c) =
      supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) ∧
    (∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁
        (ramStepWithin (spec := W) w RAMMacros.none T p c) → c'.queries = c.queries) ∧
    ((∀ d hi, p[c.pc]? ≠ some (.rand d hi)) →
      RAMStep.fault ∉ supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) →
      (∃ c', ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') ∧ c'.queries = c.queries) ∨
      (∃ out c', ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.halt out c'))) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none =>
      refine ⟨rfl, fun c' h => by simp [mem_supportAnsAt_pure] at h,
        fun _ hNF => absurd (by simp [supportAnsAt]) hNF⟩
  | some ins =>
      dsimp only; split_ifs with hPreT
      · cases ins with
        | query ptr len o ol => exact absurd hp (hNotQ ptr len o ol)
        | rand d hi =>
            refine ⟨?_, ?_, fun hNR _ => absurd rfl (hNR d hi)⟩
            · ext st; simp only [ramStep, hp, bind_assoc, pure_bind, mem_supportAnsAt_query_inl_bind]
              constructor <;> (rintro ⟨v, hv⟩; refine ⟨v, ?_⟩; split_ifs at hv ⊢ <;>
                (try simp only [mem_supportAnsAt_pure] at hv ⊢) <;>
                (try split_ifs at hv ⊢ <;> simp only [mem_supportAnsAt_pure] at hv ⊢) <;> exact hv)
            · intro c' hmem
              simp only [ramStep, hp, bind_assoc, pure_bind, mem_supportAnsAt_query_inl_bind] at hmem
              obtain ⟨_, hv⟩ := hmem
              split_ifs at hv <;> simp only [mem_supportAnsAt_pure] at hv
              · split_ifs at hv <;> simp only [mem_supportAnsAt_pure] at hv <;> (cases hv; try rfl)
              · cases hv
        | «macro» _ _ _ _ _ =>
            refine ⟨by ext st; simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure],
              fun _ h => by simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure] at h,
              fun _ hNF => absurd (by simp [ramStep, hp, RAMMacros.none, supportAnsAt]) hNF⟩
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
            refine ⟨?_, ?_, fun _ hNF => Or.inl ?_⟩
            · ext st; simp only [ramStep, hp]; (try split_ifs) <;>
                simp only [pure_bind, mem_supportAnsAt_pure] <;>
                (try split_ifs <;> simp only [mem_supportAnsAt_pure])
            · intro c' hmem; simp only [ramStep, hp] at hmem
              (try split_ifs at hmem) <;> simp only [pure_bind, mem_supportAnsAt_pure] at hmem <;>
                (try split_ifs at hmem <;> simp only [mem_supportAnsAt_pure] at hmem) <;>
                (try cases hmem) <;> rfl
            · simp only [ramStep, hp] at hNF ⊢
              (try split_ifs at hNF ⊢) <;> simp only [pure_bind] at hNF ⊢ <;>
                (try split_ifs at hNF ⊢) <;>
                first | exact ⟨_, rfl, rfl⟩ | exact absurd (by simp [mem_supportAnsAt_pure]) hNF
        | halt _ _ =>
            refine ⟨?_, ?_, fun _ hNF => Or.inr ?_⟩
            · ext st; simp only [ramStep, hp]
              split_ifs
              · simp only [pure_bind]
                split_ifs <;> simp only [mem_supportAnsAt_pure]
              · simp only [pure_bind, mem_supportAnsAt_pure]
            · intro c' hmem; simp only [ramStep, hp] at hmem
              split_ifs at hmem <;> simp only [pure_bind, mem_supportAnsAt_pure] at hmem
              · split_ifs at hmem <;> simp only [mem_supportAnsAt_pure] at hmem <;> cases hmem
              · cases hmem
            · simp only [ramStep, hp] at hNF ⊢
              split_ifs at hNF ⊢ <;> simp only [pure_bind] at hNF ⊢ <;>
                (try split_ifs at hNF ⊢) <;>
                first | exact ⟨_, _, rfl⟩ | exact absurd (by simp [mem_supportAnsAt_pure]) hNF
      · refine ⟨rfl, fun _ h => by simp [mem_supportAnsAt_pure] at h,
          fun _ hNF => absurd (by simp [supportAnsAt]) hNF⟩

/-- Auxiliary lemma: once `c.queries = Q`, `ramRunHaltsAt` forbids any further `.query`
instructions, so `ramRunHaltsAt` and `ramCanonQueriesWhere` transfer to any `ans₂` and any
`qBufOK'`. -/
theorem ramRunHaltsAt_zeroRemQueries_congr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK' : ℕ → List Bool → Prop} :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      c.queries = Q →
      ramRunHaltsAt W w p T Q S ans₁ memOK post fuel c →
      ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c ∧
      ramCanonQueriesWhere W w qBufOK' p T ans₂ fuel c
  | 0, _, _, hH => False.elim hH
  | fuel + 1, c, hqEq, ⟨ht, hq, hs, hm, hPre, hNext⟩ => by
      have hNotQ : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen) := fun _ _ _ _ hp => by
        unfold _root_.MainSecurity.ramQueryPreOK at hPre; rw [hp] at hPre; omega
      obtain ⟨hStepEq, hQPres, _⟩ := ramStepWithin_noQuery_congr (ans₁ := ans₁) (ans₂ := ans₂) hNotQ
      have hRec : ∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₂
          (ramStepWithin (spec := W) w RAMMacros.none T p c) →
          ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c' ∧
          ramCanonQueriesWhere W w qBufOK' p T ans₂ fuel c' := fun c' hst => by
        rw [hStepEq] at hst
        exact ramRunHaltsAt_zeroRemQueries_congr fuel (by rw [hQPres c' hst, hqEq]) (hNext _ hst)
      refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, ?_, fun st hst => ?_⟩
      · cases st with
        | fault | halt _ _ => rw [hStepEq] at hst; exact hNext _ hst
        | next c' => exact (hRec c' hst).1
      · cases hp : p[c.pc]? with
        | none => trivial
        | some ins => cases ins with | query ptr len o ol => exact absurd hp (hNotQ ptr len o ol) | _ => trivial
      · cases st with
        | fault => rw [hStepEq] at hst; exact False.elim (hNext .fault hst)
        | halt _ _ => trivial
        | next c' => exact (hRec c' hst).2

@[expose] def isBadSum {ι : Type} {W : OracleSpec ι} (bad : W.Domain → Prop) :
    (unifSpec + W).Domain → Prop
  | .inl _ => False
  | .inr q => bad q

instance instDecidablePredIsBadSum {ι : Type} {W : OracleSpec ι}
    (bad : W.Domain → Prop) [DecidablePred bad] :
    DecidablePred (isBadSum (W := W) bad) := fun t =>
  match t with
  | .inl _ => isFalse id
  | .inr q => inferInstanceAs (Decidable (bad q))

/-- **Single-query (`Q = 1`) answer-budget congruence & canonical-query strengthening:**
if `p` halts in `≤ 1` query under `ans₁` (starting with `c.queries = 0`) and NEVER issues a `bad`
query along `simulateQ (restrictHonest P)` (where `¬ bad q → ans₁ q = ans₂ q`), then `p` ALSO halts
under `ans₂` with the same postcondition AND every canonical query buffer satisfies `¬ bad q`! -/
theorem ramRunHaltsAt_congr_ansBudget_oneQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLaw : LawfulBitCodec W.Domain)
    {r w T S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hAnsEq : ∀ q, ¬ bad q → ans₁ q = ans₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hCanQ : ∀ rawLen bs, qBufOK rawLen bs → ∃ q : W.Domain, bs = BitCodec.encode q) :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      c.queries = 0 →
      ramRunHaltsAt W w p T 1 S ans₁ memOK post fuel c →
      ramCanonQueriesWhere W w qBufOK p T ans₁ fuel c →
      OracleComp.IsQueryBoundP
        (simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel c))
        (isBadSum (W := W) bad) 0 →
      ramRunHaltsAt W w p T 1 S ans₂ memOK post fuel c ∧
      ramCanonQueriesWhere W w
        (fun rawLen bs => qBufOK rawLen bs ∧ ∀ q, BitCodec.decode bs = some (q, []) → ¬ bad q)
        p T ans₂ fuel c
  | 0, _, _, hH, _, _ => False.elim hH
  | fuel + 1, c, hq0, hH, hC, hNoBad => by
      obtain ⟨ht, hq, hs, hm, hPre, hNext⟩ := hH
      obtain ⟨hCan, hCanN⟩ := hC
      have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := W) ans₁
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hNext .fault hf
      let qBuf' := fun rawLen bs => qBufOK rawLen bs ∧ ∀ q, BitCodec.decode bs = some (q, []) → ¬ bad q
      by_cases hIsQ : ∃ ptr len o ol, p[c.pc]? = some (.query ptr len o ol)
      · obtain ⟨ptr, len, out, outLen, hp⟩ := hIsQ
        have hPreT : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c.data.regs ≤ T := by
          by_contra hOver; exact hNotFault (by simp [ramStepWithin, hp, hOver, supportAnsAt])
        have hBud : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by dsimp only [ramInstrPreCost] at hPreT; omega
        have hQBuf : qBufOK (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) := by
          rw [hp] at hCan; exact hCan hBud
        obtain ⟨q0, hBs⟩ := hCanQ _ _ hQBuf
        have hDec : BitCodec.decode (α := W.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, []) := by
          rw [hBs]; simpa using hLaw q0 []
        have hfA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
          by_contra hnf; exact hNotFault (by simp [ramStepWithin, hp, hPreT, ramStep, hnf, supportAnsAt])
        have hNotBad0 : ¬ bad q0 := by
          rw [_root_.MainSecurity.ramRunWithin.eq_def] at hNoBad; dsimp only at hNoBad
          have hQ : simulateQ (restrictHonest (spec := W) P) (query (spec := unifSpec + W) (.inr q0)) =
              restrictHonest (spec := W) P (.inr q0) := by simp [OracleSpec.query]
          simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
            simulateQ_bind, hQ, restrictHonest, map_eq_bind_pure_comp, Function.comp, pure_bind] at hNoBad
          rw [OracleComp.isQueryBoundP_query_bind_iff] at hNoBad
          exact hNoBad.1.resolve_right (by omega)
        have hAEq := hAnsEq q0 hNotBad0
        have hSuppEq : supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none T p c) =
            supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
          ext st; simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, hfA, hDec, bind_assoc, mem_supportAnsAt_query_inr_bind]
          constructor
          all_goals
            rintro ⟨ans, hSh, hst⟩; refine ⟨ans, by unfold ShortAnsAt at hSh ⊢; omega, ?_⟩
            split_ifs at hst ⊢ <;> simp only [pure_bind, mem_supportAnsAt_pure] at hst ⊢ <;>
              (try split_ifs at hst ⊢ <;> simp only [mem_supportAnsAt_pure] at hst ⊢) <;> exact hst
        have hNextQ : ∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁
            (ramStepWithin (spec := W) w RAMMacros.none T p c) → c'.queries = 1 := fun c' hmem => by
          simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, hfA, hDec, bind_assoc, mem_supportAnsAt_query_inr_bind] at hmem
          obtain ⟨_, _, hmem⟩ := hmem
          split_ifs at hmem <;> simp only [pure_bind, mem_supportAnsAt_pure] at hmem
          · split_ifs at hmem <;> simp only [mem_supportAnsAt_pure] at hmem <;> (cases hmem; try (dsimp; omega))
          · cases hmem
        have hRec : ∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₂
            (ramStepWithin (spec := W) w RAMMacros.none T p c) →
            ramRunHaltsAt W w p T 1 S ans₂ memOK post fuel c' ∧
            ramCanonQueriesWhere W w qBuf' p T ans₂ fuel c' := fun c' hst => by
          rw [hSuppEq] at hst
          exact ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ans₁) (ans₂ := ans₂) fuel (hNextQ c' hst) (hNext _ hst)
        refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, ?_, fun st hst => ?_⟩
        · cases st with
          | fault | halt _ _ => rw [hSuppEq] at hst; exact hNext _ hst
          | next c' => exact (hRec c' hst).1
        · rw [hp]; intro _; exact ⟨hQBuf, fun q hqD => by rw [hDec] at hqD; cases hqD; exact hNotBad0⟩
        · cases st with
          | fault => rw [hSuppEq] at hst; exact False.elim (hNext .fault hst)
          | halt _ _ => trivial
          | next c' => exact (hRec c' hst).2
      · have hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol) := fun ptr len o ol hp => hIsQ ⟨ptr, len, o, ol, hp⟩
        obtain ⟨hSuppEq, _, hDet⟩ := ramStepWithin_noQuery_congr (ans₁ := ans₁) (ans₂ := ans₂) hNotQ
        have hCanHere : match p[c.pc]? with
            | some (.query ptr len _ _) => c.time + 1 + wordsFor w (c.data.regs len) ≤ T →
                qBuf' (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
            | _ => True := by
          cases hp : p[c.pc]? with
          | none => trivial
          | some ins => cases ins with | query ptr len o ol => exact absurd hp (hNotQ ptr len o ol) | _ => trivial
        by_cases hIsR : ∃ dst hi, p[c.pc]? = some (.rand dst hi)
        · obtain ⟨dst, hi, hp⟩ := hIsR
          have hPreT : c.time + ramInstrPreCost w RAMMacros.none (.rand dst hi) c.data.regs ≤ T := by
            by_contra hOver; exact hNotFault (by simp [ramStepWithin, hp, hOver, supportAnsAt])
          have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
          rw [_root_.MainSecurity.ramRunWithin.eq_def] at hNoBad; dsimp only at hNoBad
          have hQ : simulateQ (restrictHonest (spec := W) P) (query (spec := unifSpec + W) (.inl (c.data.regs hi))) =
              restrictHonest (spec := W) P (.inl (c.data.regs hi)) := by simp [OracleSpec.query]
          simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc, pure_bind,
            simulateQ_bind, hQ, restrictHonest] at hNoBad
          rw [OracleComp.isQueryBoundP_query_bind_iff] at hNoBad
          have hRandStep : ∀ st, st ∈ supportAnsAt (spec := W) ans₂
              (ramStepWithin (spec := W) w RAMMacros.none T p c) →
              ∃ c' : RAMCfg r, st = .next c' ∧
                ramRunHaltsAt W w p T 1 S ans₂ memOK post fuel c' ∧
                ramCanonQueriesWhere W w qBuf' p T ans₂ fuel c' := fun st hst => by
            rw [hSuppEq] at hst; have hN := hNext st hst; have hCN := hCanN st hst
            simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc, pure_bind,
              mem_supportAnsAt_query_inl_bind] at hst
            obtain ⟨x, hx⟩ := hst
            have hfX : Fits w x.val := by
              by_contra hnf; simp [hnf, mem_supportAnsAt_pure] at hx; subst hx; exact hN
            simp only [hfX, ↓reduceIte, ht1, mem_supportAnsAt_pure] at hx; subst hx
            have hNBx := hNoBad.2 x
            simp only [isBadSum, ↓reduceIte, hfX, ht1, simulateQ_pure, pure_bind] at hNBx
            exact ⟨_, rfl, ramRunHaltsAt_congr_ansBudget_oneQuery hLaw hAnsEq hCanQ fuel (by dsimp; exact hq0) hN hCN hNBx⟩
          refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => (hRandStep st hst).choose_spec.2.1 |>
              fun h => by obtain ⟨c', rfl, h1, _⟩ := hRandStep st hst; exact h1⟩,
            hCanHere, fun st hst => by obtain ⟨c', rfl, _, h2⟩ := hRandStep st hst; exact h2⟩
        · have hNotR : ∀ dst hi, p[c.pc]? ≠ some (.rand dst hi) := fun d hi hp => hIsR ⟨d, hi, hp⟩
          rcases hDet hNotR hNotFault with ⟨c', hStep, hq'⟩ | ⟨out, c', hStep⟩
          · rw [_root_.MainSecurity.ramRunWithin.eq_def] at hNoBad; dsimp only at hNoBad
            rw [hStep, pure_bind] at hNoBad
            have hMem : RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁
                (ramStepWithin (spec := W) w RAMMacros.none T p c) := by rw [hStep, mem_supportAnsAt_pure]
            have hRec := ramRunHaltsAt_congr_ansBudget_oneQuery hLaw hAnsEq hCanQ fuel (hq'.trans hq0)
              (hNext _ hMem) (hCanN _ hMem) hNoBad
            exact ⟨⟨ht, hq, hs, hm, hPre, fun st hst => by rw [hStep, mem_supportAnsAt_pure] at hst; subst hst; exact hRec.1⟩,
              hCanHere, fun st hst => by rw [hStep, mem_supportAnsAt_pure] at hst; subst hst; exact hRec.2⟩
          · exact ⟨⟨ht, hq, hs, hm, hPre, fun st hst => by rw [hSuppEq] at hst; rw [hStep, mem_supportAnsAt_pure] at hst; subst hst; exact hNext _ (by rw [hStep, mem_supportAnsAt_pure])⟩,
              hCanHere, fun st hst => by rw [hStep, mem_supportAnsAt_pure] at hst; subst hst; trivial⟩

end ShiftLiftAndOneQuery

/-! ## §6. Forward-Secrecy Guard (`scanSmGuardCode`, `corrEpilogueCode`, `CfgLiftLtRel`) -/

section FsGuardExec

private theorem scanSmGuardDecodeLoop_exec {r w qStart corrBase basePC refPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 59, p[basePC + j]? = (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)[j]?)
    (hw4 : 4 ≤ w) (i : ℕ) (tail bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w) (hFit2W : Fits w (2 * w - 1))
    (c0 : RAMCfg (r + 8)) (hCard : c0.touched.card ≤ S) (hMemOK : memOK c0.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c0.touched)
    (hMem : ∀ j < wordsFor w bs.length, c0.data.mem (1 + j) = (packBits w bs).getD j 0) :
    ∀ (d k : ℕ) (c : RAMCfg (r + 8)),
      k + d = min (natToBits i).length (w - 1) → k < w - 1 → c.pc = basePC + 5 →
      c.data.regs s0 = 1 + 2 * k → c.data.regs s1 = w → c.data.regs s2 = 1 →
      c.data.regs s3 = 2 ^ k → c.data.regs s7 = bitsToNat ((natToBits i).take k) →
      c.data.mem = c0.data.mem → c.touched = c0.touched → c.time + 23 * d + 8 ≤ T →
      ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
        steps ≤ 23 * d + 8 ∧ PureExec w T S memOK p steps c c' ∧
        (if (natToBits i).length < w - 1 then
          c'.pc = basePC + 39 ∧ c'.data.regs s0 = 1 + 2 * (natToBits i).length ∧ c'.data.regs s7 = i
        else c'.pc = basePC + 28 ∧ c'.data.regs s0 = 2 * w - 1) ∧
        c'.data.regs s1 = w ∧ c'.data.regs s2 = 1 ∧ c'.data.mem = c0.data.mem ∧
        c'.touched = c0.touched ∧ (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + steps ∧ c'.queries = c.queries := by
  have hw0 : 0 < w := by omega
  obtain ⟨hPair1, hPair0, hILen⟩ := natEncode_pair_bit i tail
  have hData := natEncode_data_bit i tail
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by rw [hbs]; simp [hILen]; omega
  intro d
  induction d with
  | zero =>
      intro k c hkd hkLt hpc hs0 hs1 hs2 hs3 hs7 hmem htch htime
      have hLtW : (natToBits i).length < w - 1 := by omega
      have hkEq : k = (natToBits i).length := by omega
      subst hkEq
      obtain ⟨c11, eRead, hpc11, hs0_11, hs1_11, hs2_11, _, hs5_11, hs7_11, hmem11, htch11, hemb11, htime11, hq11⟩ :=
        readBitAt_exec (T := T) p (basePC + 5) (hSlice 5 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 6 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 7 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 8 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 9 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 10 (by decide)) hw0 bs (1 + 2 * (natToBits i).length) (by omega)
          hFitLen hFitW c hpc hs0 hs1 hs2 (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch)
          (fun j hj => (congrFun hmem _).trans (hMem j hj)) (by omega)
      have hBitF : bs.getD (1 + 2 * (natToBits i).length) false = false := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]; exact hPair0
      rw [hBitF] at hs5_11; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_11
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c11)
        (by rw [hpc11]; exact hSlice 11 (by decide)) (by omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      have hNe : c11.data.regs s5 ≠ c11.data.regs s2 := by rw [hs5_11, hs2_11]; decide
      simp only [hNe, ↓reduceIte] at e11
      set c12 := { c11 with pc := c11.pc + 1, time := c11.time + 1 }
      have e12 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c12)
        (by rw [show c12.pc = basePC + 12 by dsimp [c12]; omega]; exact hSlice 12 (by decide))
        (by dsimp [c12]; omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      refine ⟨8, _, le_rfl, (eRead.trans e11).trans e12, ?_, hs1_11, hs2_11,
        hmem11.trans hmem, htch11.trans htch, hemb11, by dsimp [c12]; omega, hq11⟩
      simp only [hLtW, ↓reduceIte]
      exact ⟨trivial, hs0_11, by change c11.data.regs s7 = i; rw [hs7_11, hs7, List.take_length, bitsToNat_natToBits]⟩
  | succ d ih =>
      intro k c hkd hkLt hpc hs0 hs1 hs2 hs3 hs7 hmem htch htime
      have hkL : k < (natToBits i).length := by omega
      have hPos2 : 2 + 2 * k < bs.length := by omega
      have hPos3 : 3 + 2 * k < bs.length := by omega
      obtain ⟨c11, eRead1, hpc11, hs0_11, hs1_11, hs2_11, hs3_11, hs5_11, hs7_11, hmem11, htch11, hemb11, htime11, hq11⟩ :=
        readBitAt_exec (T := T) p (basePC + 5) (hSlice 5 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 6 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 7 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 8 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 9 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 10 (by decide)) hw0 bs (1 + 2 * k) (by omega)
          hFitLen hFitW c hpc hs0 hs1 hs2 (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch)
          (fun j hj => (congrFun hmem _).trans (hMem j hj)) (by omega)
      have hBitT : bs.getD (1 + 2 * k) false = true := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]; exact hPair1 k hkL
      rw [hBitT] at hs5_11; simp only [↓reduceIte] at hs5_11
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c11)
        (by rw [hpc11]; exact hSlice 11 (by decide)) (by omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      have hEq11 : c11.data.regs s5 = c11.data.regs s2 := by rw [hs5_11, hs2_11]
      simp only [hEq11, ↓reduceIte] at e11
      set c13 := { c11 with pc := basePC + 13, time := c11.time + 1 }
      have e13 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c13) (hSlice 13 (by decide))
        (by dsimp [c13, RAMBinOp.eval]; rw [hs0_11, hs2_11]; exact lt_of_le_of_lt (by omega) (lt_trans hPos2 hFitLen))
        (by dsimp [c13]; omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      set c14 := { c13 with pc := c13.pc + 1, data := c13.data.set s0 (RAMBinOp.add.eval (c13.data.regs s0) (c13.data.regs s2)), time := c13.time + 1 }
      have hs0_14 : c14.data.regs s0 = 2 + 2 * k := by simp [c14, c13, RAMData.set, RAMBinOp.eval, hs0_11, hs2_11]; omega
      have hs1_14 : c14.data.regs s1 = w := by simp [c14, c13, RAMData.set, hs1_11]
      have hs2_14 : c14.data.regs s2 = 1 := by simp [c14, c13, RAMData.set, hs2_11]
      have hs3_14 : c14.data.regs s3 = 2 ^ k := by simp [c14, c13, RAMData.set, hs3_11, hs3]
      have hs7_14 : c14.data.regs s7 = bitsToNat ((natToBits i).take k) := by
        simp [c14, c13, RAMData.set, hs7_11, hs7]
      have htch14 : c14.touched = c0.touched := htch11.trans htch
      have hmem14 : c14.data.mem = c0.data.mem := hmem11.trans hmem
      obtain ⟨c20, eRead2, hpc20, hs0_20, hs1_20, hs2_20, hs3_20, hs5_20, hs7_20, hmem20, htch20, hemb20, htime20, hq20⟩ :=
        readBitAt_exec (T := T) p (basePC + 14) (hSlice 14 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 15 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 16 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 17 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 18 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 19 (by decide)) hw0 bs (2 + 2 * k) hPos2 hFitLen hFitW c14 rfl
          hs0_14 hs1_14 hs2_14 (htch14 ▸ hCard) (htch14 ▸ hMemOK) (htch14 ▸ hInTch)
          (fun j hj => (congrFun hmem14 _).trans (hMem j hj)) (by dsimp [c14, c13]; omega)
      have hDataBit : bs.getD (2 + 2 * k) false = (natToBits i).getD k false := by
        rw [hbs, show 2 + 2 * k = (2 * k + 1) + 1 by omega]; simpa using hData k hkL
      rw [hDataBit] at hs5_20
      have htch20' : c20.touched = c0.touched := htch20.trans htch14
      have hmem20' : c20.data.mem = c0.data.mem := hmem20.trans hmem14
      have hemb20' : ∀ j : Fin r, c20.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
        (hemb20 j).trans (by simp [c14, c13, RAMData.set, hemb11 j])
      -- Steps 20..22: conditionally add `s3 = 2^k` to `s7`, arrive at `basePC + 23` in 2 steps
      have hTo23 : ∃ c23 : RAMCfg (r + 8),
          PureExec w T S memOK p 2 c20 c23 ∧ c23.pc = basePC + 23 ∧
          c23.data.regs s0 = 2 + 2 * k ∧ c23.data.regs s1 = w ∧ c23.data.regs s2 = 1 ∧
          c23.data.regs s3 = 2 ^ k ∧ c23.data.regs s7 = bitsToNat ((natToBits i).take (k + 1)) ∧
          c23.data.mem = c0.data.mem ∧ c23.touched = c0.touched ∧
          (∀ j : Fin r, c23.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
          c23.time = c20.time + 2 ∧ c23.queries = c.queries := by
        have e20 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c20)
          (by rw [hpc20]; exact hSlice 20 (by decide)) (by dsimp [c14, c13] at htime20; omega)
          (htch20' ▸ hCard) (htch20' ▸ hMemOK)
        cases hdk : (natToBits i).getD k false with
        | false =>
            have hNe : c20.data.regs s5 ≠ c20.data.regs s2 := by rw [hs5_20, hdk, hs2_20]; decide
            simp only [hNe, ↓reduceIte] at e20
            set c21 := { c20 with pc := c20.pc + 1, time := c20.time + 1 }
            have e21 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c21)
              (by rw [show c21.pc = basePC + 21 by dsimp [c21]; omega]; exact hSlice 21 (by decide))
              (by dsimp [c21, c14, c13] at htime20 ⊢; omega) (htch20' ▸ hCard) (htch20' ▸ hMemOK)
            refine ⟨_, e20.trans e21, rfl, hs0_20, hs1_20, hs2_20, hs3_20.trans hs3_14, ?_,
              hmem20', htch20', hemb20', rfl, hq20.trans hq11⟩
            rw [bitsToNat_take_succ (natToBits i) hkL, hdk, hs7_20, hs7_14]; simp
        | true =>
            have hEq : c20.data.regs s5 = c20.data.regs s2 := by rw [hs5_20, hdk, hs2_20]; rfl
            simp only [hEq, ↓reduceIte] at e20
            set c22 := { c20 with pc := basePC + 22, time := c20.time + 1 }
            have hSumEq : RAMBinOp.add.eval (c22.data.regs s7) (c22.data.regs s3) =
                bitsToNat ((natToBits i).take (k + 1)) := by
              dsimp [c22, RAMBinOp.eval]; rw [hs7_20, hs7_14, hs3_20, hs3_14, bitsToNat_take_succ (natToBits i) hkL, hdk]; rfl
            have e22 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c22) (hSlice 22 (by decide))
              (by rw [hSumEq]; exact lt_of_lt_of_le (bitsToNat_take_lt_pow _ _) (Nat.pow_le_pow_right (by decide) (by omega)))
              (by dsimp [c22, c14, c13] at htime20 ⊢; omega) (htch20' ▸ hCard) (htch20' ▸ hMemOK)
            exact ⟨_, e20.trans e22, rfl,
              by simp [c22, RAMData.set, hs0_20],
              by simp [c22, RAMData.set, hs1_20],
              by simp [c22, RAMData.set, hs2_20],
              by simp [c22, RAMData.set, hs3_20, hs3_14],
              by simp [RAMData.set, hSumEq], hmem20', htch20',
              fun j => by simp [c22, RAMData.set, hemb20' j],
              by dsimp [c22], hq20.trans hq11⟩
      obtain ⟨c23, e20_22, hpc23, hs0_23, hs1_23, hs2_23, hs3_23, hs7_23, hmem23, htch23, hemb23, htime23, hq23⟩ := hTo23
      let blk23 := ((scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC).drop 23).take 2
      have hBlk23 : blk23.length = 2 := rfl
      have hOK23 : pureSeqOK w c0.touched blk23 c23 := by
        simp only [blk23, scanSmGuardCode, List.drop, List.take, pureSeqOK, pureSeqStepOK,
          RAMBinOp.eval, hs0_23, hs2_23]
        exact ⟨lt_of_le_of_lt (by omega) (lt_trans hPos3 hFitLen), hFit2W, trivial⟩
      have e23 := pureExec_runPureSeq_eq (T := T) hCard hMemOK blk23 c23
        (fetch_of_slice hSlice (by decide) (by simp) hpc23) htch23
        (by rw [hBlk23]; dsimp [c14, c13] at htime20 htime23 ⊢; omega) hOK23
      rw [hBlk23] at e23
      set c25 := runPureSeq blk23 c23
      have htch25 : c25.touched = c0.touched := runPureSeq_touched_eq blk23 c23 hOK23 htch23
      have hmem25 : c25.data.mem = c0.data.mem := (runPureSeq_mem_eq blk23 c23 (by simp [blk23, scanSmGuardCode])).trans hmem23
      have ht25 : c25.time = c.time + 18 := by
        rw [runPureSeq_time blk23 c23 hOK23, hBlk23]; dsimp [c14, c13] at htime20 htime23 ⊢; omega
      have hs0_25 : c25.data.regs s0 = 1 + 2 * (k + 1) := by
        simp [c25, blk23, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs0_23, hs2_23]; omega
      have hs6_25 : c25.data.regs s6 = 2 * w - 1 := by
        simp [c25, blk23, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set]
      have hs1_25 : c25.data.regs s1 = w := by
        simpa [hs1_23] using runPureSeq_regs_eq blk23 c23 s1 (by simp [blk23, scanSmGuardCode])
      have hs2_25 : c25.data.regs s2 = 1 := by
        simpa [hs2_23] using runPureSeq_regs_eq blk23 c23 s2 (by simp [blk23, scanSmGuardCode])
      have hs3_25 : c25.data.regs s3 = 2 ^ k := by
        simpa [hs3_23] using runPureSeq_regs_eq blk23 c23 s3 (by simp [blk23, scanSmGuardCode])
      have hs7_25 : c25.data.regs s7 = bitsToNat ((natToBits i).take (k + 1)) := by
        simpa [hs7_23] using runPureSeq_regs_eq blk23 c23 s7 (by simp [blk23, scanSmGuardCode])
      have hemb25 : ∀ j : Fin r, c25.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
        (runPureSeq_regs_eq blk23 c23 (emb8 j) (by simp [blk23, scanSmGuardCode])).trans (hemb23 j)
      have e25 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c25)
        (by rw [runPureSeq_pc blk23 c23 hOK23, hpc23]; exact hSlice 25 (by decide))
        (by omega) (htch25 ▸ hCard) (htch25 ▸ hMemOK)
      have eIterPre : PureExec w T S memOK p 19 c _ :=
        (((((eRead1.trans e11).trans e13).trans eRead2).trans e20_22).trans e23).trans e25
      by_cases hCap : k + 1 = w - 1
      · have hEq25 : c25.data.regs s0 = c25.data.regs s6 := by rw [hs0_25, hs6_25]; omega
        simp only [hEq25, ↓reduceIte] at eIterPre
        refine ⟨19, _, by omega, eIterPre, ?_, hs1_25, hs2_25, hmem25, htch25, hemb25,
          by dsimp; omega, (runPureSeq_queries blk23 c23).trans hq23⟩
        simp only [show ¬ (natToBits i).length < w - 1 by omega, ↓reduceIte]
        exact ⟨trivial, by rw [hs0_25]; omega⟩
      · have hNe25 : c25.data.regs s0 ≠ c25.data.regs s6 := by rw [hs0_25, hs6_25]; omega
        simp only [hNe25, ↓reduceIte] at eIterPre
        set c26 := { c25 with pc := c25.pc + 1, time := c25.time + 1 }
        have e26 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c26)
          (by rw [show c26.pc = basePC + 26 by dsimp [c26]; rw [runPureSeq_pc blk23 c23 hOK23, hpc23]; rfl]; exact hSlice 26 (by decide))
          (by dsimp [c26, RAMBinOp.eval]; rw [hs3_25, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]
              exact Nat.pow_lt_pow_right (by decide) (by omega))
          (by dsimp [c26]; omega) (htch25 ▸ hCard) (htch25 ▸ hMemOK)
        set c27 := { c26 with pc := c26.pc + 1, data := c26.data.set s3 (RAMBinOp.add.eval (c26.data.regs s3) (c26.data.regs s3)), time := c26.time + 1 }
        have e27 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c27)
          (by rw [show c27.pc = basePC + 27 by dsimp [c27, c26]; rw [runPureSeq_pc blk23 c23 hOK23, hpc23]; rfl]; exact hSlice 27 (by decide))
          (by dsimp [c27, c26]; omega) (htch25 ▸ hCard) (htch25 ▸ hMemOK)
        set cNext := { c27 with pc := basePC + 5, time := c27.time + 1 }
        obtain ⟨stepsR, cEnd, hStepsR, eRest, hCondE, hs1E, hs2E, hmemE, htchE, hembE, htimeE, hqE⟩ :=
          ih (k + 1) cNext (by omega) (by omega) rfl
            (by simp [cNext, c27, c26, RAMData.set, hs0_25])
            (by simp [cNext, c27, c26, RAMData.set, hs1_25])
            (by simp [cNext, c27, c26, RAMData.set, hs2_25])
            (by simp [cNext, c27, c26, RAMData.set, RAMBinOp.eval, hs3_25, Nat.pow_succ]; omega)
            (by simp [cNext, c27, c26, RAMData.set, hs7_25])
            hmem25 htch25 (by dsimp [cNext, c27, c26]; omega)
        refine ⟨21 + stepsR, cEnd, by omega, ((eIterPre.trans e26).trans e27).trans eRest,
          hCondE, hs1E, hs2E, hmemE, htchE,
          fun j => (hembE j).trans (by simp [cNext, c27, c26, RAMData.set, hemb25 j]),
          by dsimp [cNext, c27, c26] at htimeE; omega, hqE.trans ((runPureSeq_queries blk23 c23).trans hq23)⟩

/-- Complete `PureExec` specification of `scanSmGuardCode`:
decodes `i` (up to `qStart < 2 ^ (w - 2)`) into `s7`, reads bit 0 of `tail` (`SM.corr` vs non-`corr`),
checks `mem[corrBase + i]` on non-`corr` queries with `i < qStart`, and dispatches to `refPC` or
`fallPC` in `≤ 4 * bs.length + 4500` read-only steps! -/
theorem scanSmGuardCode_exec {r w qStart corrBase basePC refPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 59, p[basePC + j]? = (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)[j]?)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hQStartPow : qStart ≤ 2 ^ (w - 2))
    (hFitCorrEnd : Fits w (corrBase + qStart))
    (i : ℕ) (tail bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hSub : c.touched ⊆ touchedBase)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c.touched)
    (hCorrTch : i < qStart → corrBase + i ∈ touchedBase)
    (hMem : ∀ j < wordsFor w bs.length, c.data.mem (1 + j) = (packBits w bs).getD j 0)
    (hTime : c.time + 4 * bs.length + 4500 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 4 * bs.length + 4500 ∧ PureExec w T S memOK p steps c c' ∧
      c'.data.mem = c.data.mem ∧ c'.touched ⊆ touchedBase ∧
      (∀ a < corrBase, a ∈ c'.touched ↔ a ∈ c.touched) ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧ c'.queries = c.queries ∧
      (if tail.headD false then
        c'.pc = fallPC ∧ (i < qStart → c'.data.regs s7 = i) ∧ (qStart ≤ i → qStart ≤ c'.data.regs s7)
      else if i < qStart ∧ c.data.mem (corrBase + i) ≠ 0 then c'.pc = refPC
      else c'.pc = fallPC ∧ qStart ≤ c'.data.regs s7) := by
  have hw0 : 0 < w := by omega
  have hILen := (natEncode_pair_bit i tail).2.2
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by rw [hbs]; simp [hILen]; omega
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
  have hFit2 : Fits w 2 := lt_of_le_of_lt (by omega) hFitW
  have hFit2W : Fits w (2 * w - 1) :=
    lt_of_lt_of_le (show 2 * w - 1 < 2 ^ 10 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hFitQStart : Fits w qStart := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hFitCorrBase : Fits w corrBase := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hCard0 : c.touched.card ≤ S := mem_card_of_subset_bound hSub hBaseCard
  have hMemOK0 : memOK c.touched := hMemMono _ _ hSub hBaseMem
  let blk0 := ((scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC).drop 0).take 5
  have hBlk0 : blk0.length = 5 := rfl
  have hOK0 : pureSeqOK w c.touched blk0 c := by
    simp only [blk0, scanSmGuardCode, List.drop, List.take, pureSeqOK, pureSeqStepOK]
    exact ⟨hFit1, hFitW, hFit1, hFit1, hFit0, trivial⟩
  have eInit := pureExec_runPureSeq_eq (T := T) hCard0 hMemOK0 blk0 c
    (fetch_of_slice hSlice (by decide) (by simp) (by simpa using hpc)) rfl
    (by rw [hBlk0]; omega) hOK0
  rw [hBlk0] at eInit
  set c5 := runPureSeq blk0 c
  obtain ⟨stepsD, cD, hStepsD, eDec, hCondD, hs1D, hs2D, hmemD, htchD, hembD, htimeD, hqD⟩ :=
    scanSmGuardDecodeLoop_exec (T := T) p hSlice (by omega) i tail bs hbs htail hFitLen hFitW hFit2W
      c hCard0 hMemOK0 hInTch hMem (min (natToBits i).length (w - 1)) 0 c5 (by omega) (by omega)
      (by rw [runPureSeq_pc blk0 c hOK0, hpc]; rfl)
      (by simp [c5, blk0, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c5, blk0, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c5, blk0, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c5, blk0, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set])
      (by simp [c5, blk0, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set, bitsToNat])
      (runPureSeq_mem_eq blk0 c (by simp [blk0, scanSmGuardCode]))
      (runPureSeq_touched_eq blk0 c hOK0 rfl)
      (by rw [runPureSeq_time blk0 c hOK0, hBlk0]; omega)
  have htD : cD.time = c.time + (5 + stepsD) := by
    rw [runPureSeq_time blk0 c hOK0, hBlk0] at htimeD; omega
  have hembD' : ∀ j : Fin r, cD.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
    (hembD j).trans (runPureSeq_regs_eq blk0 c (emb8 j) (by simp [blk0, scanSmGuardCode]))
  have hqD' : cD.queries = c.queries := hqD.trans (runPureSeq_queries blk0 c)
  have hTo41 : ∃ (steps41 : ℕ) (c41 : RAMCfg (r + 8)),
      steps41 ≤ 4 * bs.length + 4450 ∧ PureExec w T S memOK p steps41 c c41 ∧ c41.pc = basePC + 41 ∧
      c41.data.regs s0 = 3 + 2 * (natToBits i).length ∧ c41.data.regs s1 = w ∧ c41.data.regs s2 = 1 ∧
      (i < qStart → c41.data.regs s7 = i) ∧ (qStart ≤ i → qStart ≤ c41.data.regs s7) ∧
      c41.data.mem = c.data.mem ∧ c41.touched = c.touched ∧
      (∀ j : Fin r, c41.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c41.time = c.time + steps41 ∧ c41.queries = c.queries := by
    by_cases hLtW : (natToBits i).length < w - 1
    · simp only [hLtW, ↓reduceIte] at hCondD; obtain ⟨hpcD, hs0D, hs7D⟩ := hCondD
      let blk39 := ((scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC).drop 39).take 2
      have hBlk39 : blk39.length = 2 := rfl
      have hOK39 : pureSeqOK w c.touched blk39 cD := by
        simp [blk39, scanSmGuardCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, hs0D]
        exact ⟨hFit2, lt_of_le_of_lt (by omega) hFitLen⟩
      have e39 := pureExec_runPureSeq_eq (T := T) hCard0 hMemOK0 blk39 cD
        (fetch_of_slice hSlice (by decide) (by simp) hpcD) htchD (by rw [hBlk39]; omega) hOK39
      rw [hBlk39] at e39
      refine ⟨5 + stepsD + 2, runPureSeq blk39 cD, by omega, (eInit.trans eDec).trans e39,
        by rw [runPureSeq_pc blk39 cD hOK39, hpcD]; rfl,
        by simp [blk39, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs0D]; omega,
        by simpa [hs1D] using runPureSeq_regs_eq blk39 cD s1 (by simp [blk39, scanSmGuardCode]),
        by simpa [hs2D] using runPureSeq_regs_eq blk39 cD s2 (by simp [blk39, scanSmGuardCode]),
        fun _ => by simpa [hs7D] using runPureSeq_regs_eq blk39 cD s7 (by simp [blk39, scanSmGuardCode]),
        fun h => by rw [runPureSeq_regs_eq blk39 cD s7 (by simp [blk39, scanSmGuardCode]), hs7D]; exact h,
        (runPureSeq_mem_eq blk39 cD (by simp [blk39, scanSmGuardCode])).trans hmemD,
        runPureSeq_touched_eq blk39 cD hOK39 htchD,
        fun j => (runPureSeq_regs_eq blk39 cD (emb8 j) (by simp [blk39, scanSmGuardCode])).trans (hembD' j),
        by rw [runPureSeq_time blk39 cD hOK39, hBlk39]; omega,
        (runPureSeq_queries blk39 cD).trans hqD'⟩
    · simp only [hLtW, ↓reduceIte] at hCondD; obtain ⟨hpcD, hs0D⟩ := hCondD
      have hIGeQ : qStart ≤ i := by
        have hPow := two_pow_pred_le_of_natToBits_len i (by omega)
        have hMono : 2 ^ (w - 2) ≤ 2 ^ ((natToBits i).length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let blk28 := ((scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC).drop 28).take 2
      have hBlk28 : blk28.length = 2 := rfl
      have hOK28 : pureSeqOK w c.touched blk28 cD := by
        simp only [blk28, scanSmGuardCode, List.drop, List.take, pureSeqOK, pureSeqStepOK]
        exact ⟨hFitQStart, hFit2, trivial⟩
      have e28 := pureExec_runPureSeq_eq (T := T) hCard0 hMemOK0 blk28 cD
        (fetch_of_slice hSlice (by decide) (by simp) hpcD) htchD (by rw [hBlk28]; omega) hOK28
      rw [hBlk28] at e28
      set c30 := runPureSeq blk28 cD
      obtain ⟨c38, eSkip, hpc38, hs0_38, hs1_38, hs2_38, _, hs7_38, hmem38, htch38, hemb38, htime38, hq38⟩ :=
        skipNatLoop_exec (T := T) (loopPC := basePC + 30) p
          (hSlice 30 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 31 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 32 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 33 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 34 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 35 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 36 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 37 (by decide))
          hw0 i tail bs hbs htail hFitLen hFitW c hCard0 hMemOK0 hInTch hMem
          ((natToBits i).length - (w - 1)) (w - 1) c30 (by omega)
          (by rw [runPureSeq_pc blk28 cD hOK28, hpcD]; rfl)
          (by have := runPureSeq_regs_eq blk28 cD s0 (by simp [blk28, scanSmGuardCode]); rw [this, hs0D]; omega)
          (by simpa [hs1D] using runPureSeq_regs_eq blk28 cD s1 (by simp [blk28, scanSmGuardCode]))
          (by simpa [hs2D] using runPureSeq_regs_eq blk28 cD s2 (by simp [blk28, scanSmGuardCode]))
          (by simp [c30, blk28, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set])
          ((runPureSeq_mem_eq blk28 cD (by simp [blk28, scanSmGuardCode])).trans hmemD)
          (runPureSeq_touched_eq blk28 cD hOK28 htchD)
          (by rw [runPureSeq_time blk28 cD hOK28, hBlk28]; omega)
      have e38 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c38)
        (by rw [hpc38]; exact hSlice 38 (by decide))
        (by rw [runPureSeq_time blk28 cD hOK28, hBlk28] at htime38; omega)
        (htch38 ▸ hCard0) (htch38 ▸ hMemOK0)
      have hs7Eq : c38.data.regs s7 = qStart := hs7_38.trans (by
        simp [c30, blk28, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set])
      refine ⟨5 + stepsD + 2 + 8 * ((natToBits i).length - (w - 1) + 1) + 1, _, by omega,
        (((eInit.trans eDec).trans e28).trans eSkip).trans e38, rfl, hs0_38, hs1_38, hs2_38,
        fun _ => by omega, fun _ => by dsimp; omega, hmem38, htch38,
        fun j => (hemb38 j).trans ((runPureSeq_regs_eq blk28 cD (emb8 j)
          (by simp [blk28, scanSmGuardCode])).trans (hembD' j)),
        by dsimp; rw [runPureSeq_time blk28 cD hOK28, hBlk28] at htime38; omega,
        hq38.trans ((runPureSeq_queries blk28 cD).trans hqD')⟩
  obtain ⟨steps41, c41, hSteps41, e41, hpc41, hs0_41, hs1_41, hs2_41, hs7Lt, hs7Ge, hmem41, htch41, hemb41, htime41, hq41⟩ := hTo41
  obtain ⟨c47, eReadT, hpc47, _, _, hs2_47, _, hs5_47, hs7_47, hmem47, htch47, hemb47, htime47, hq47⟩ :=
    readBitAt_exec (T := T) p (basePC + 41) (hSlice 41 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 42 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 43 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 44 (by decide)) (by rw [Nat.add_assoc]; exact hSlice 45 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 46 (by decide)) hw0 bs (3 + 2 * (natToBits i).length) (by omega)
      hFitLen hFitW c41 hpc41 hs0_41 hs1_41 hs2_41 (htch41 ▸ hCard0) (htch41 ▸ hMemOK0) (htch41 ▸ hInTch)
      (fun j hj => (congrFun hmem41 _).trans (hMem j hj)) (by omega)
  have hTailBit : bs.getD (3 + 2 * (natToBits i).length) false = tail.headD false := by
    rw [hbs, show 3 + 2 * (natToBits i).length = (BitCodec.encode i).length + 1 by omega]
    cases tail with | nil => simp at htail | cons b bs' => simp [List.getD_eq_getElem?_getD]
  rw [hTailBit] at hs5_47
  have htch47' : c47.touched = c.touched := htch47.trans htch41
  have hmem47' : c47.data.mem = c.data.mem := hmem47.trans hmem41
  have hemb47' : ∀ j : Fin r, c47.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => (hemb47 j).trans (hemb41 j)
  have e47 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c47)
    (by rw [hpc47]; exact hSlice 47 (by decide)) (by omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
  cases hHead : tail.headD false with
  | true =>
      have hEq47 : c47.data.regs s5 = c47.data.regs s2 := by rw [hs5_47, hHead, hs2_47]; rfl
      simp only [hEq47, ↓reduceIte] at e47
      refine ⟨steps41 + 6 + 1, _, by omega, (e41.trans eReadT).trans e47, hmem47', htch47' ▸ hSub,
        fun a _ => by rw [htch47'], hemb47', by dsimp; omega, hq47.trans hq41, ?_⟩
      simp only [↓reduceIte]
      exact ⟨trivial, fun h => hs7_47.trans (hs7Lt h), fun h => hs7_47.symm ▸ hs7Ge h⟩
  | false =>
      have hNe47 : c47.data.regs s5 ≠ c47.data.regs s2 := by rw [hs5_47, hHead, hs2_47]; decide
      simp only [hNe47, ↓reduceIte] at e47
      set c48 := { c47 with pc := c47.pc + 1, time := c47.time + 1 }
      have e48 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c48)
        (by rw [show c48.pc = basePC + 48 by dsimp [c48]; omega]; exact hSlice 48 (by decide))
        hFitQStart (by dsimp [c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
      set c49 := { c48 with pc := c48.pc + 1, data := c48.data.set s6 qStart, time := c48.time + 1 }
      have hs7_49 : c49.data.regs s7 = c41.data.regs s7 := by simp [c49, c48, RAMData.set, hs7_47]
      have hs6_49 : c49.data.regs s6 = qStart := by simp [c49, RAMData.set]
      have e49 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) (c := c49)
        (by rw [show c49.pc = basePC + 49 by dsimp [c49, c48]; omega]; exact hSlice 49 (by decide))
        (by dsimp [c49, c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
      by_cases hiLt : i < qStart
      · have hs7EqI : c49.data.regs s7 = i := hs7_49.trans (hs7Lt hiLt)
        have hLt49 : c49.data.regs s7 < c49.data.regs s6 := by rw [hs7EqI, hs6_49]; exact hiLt
        simp only [hLt49, ↓reduceIte] at e49
        set c51 := { c49 with pc := basePC + 51, time := c49.time + 1 }
        let blk51 := ((scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC).drop 51).take 4
        have hBlk51 : blk51.length = 4 := rfl
        have hOK51 : pureSeqOK w touchedBase blk51 c51 := by
          simp [blk51, scanSmGuardCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, c51, hs7EqI]
          exact ⟨hFitCorrBase, lt_of_le_of_lt (by omega) hFitCorrEnd, hCorrTch hiLt, hFit0⟩
        have e51 := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk51 c51
          (fetch_of_slice hSlice (by decide) (by simp) rfl) (htch47' ▸ hSub)
          (by rw [hBlk51]; dsimp [c51, c49, c48]; omega) hOK51
        rw [hBlk51] at e51
        set c55 := runPureSeq blk51 c51
        have htch55Sub : c55.touched ⊆ touchedBase := runPureSeq_touched_subset blk51 c51 hOK51 (htch47' ▸ hSub)
        have htch55Lt : ∀ a < corrBase, a ∈ c55.touched ↔ a ∈ c.touched := fun a ha => by
          have ht51 : c51.touched = c.touched := htch47'
          simp [c55, blk51, scanSmGuardCode, List.drop, List.take, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c51, hs7EqI, ht51]
          exact fun h => absurd h (by omega)
        have hmem55 : c55.data.mem = c.data.mem := (runPureSeq_mem_eq blk51 c51 (by simp [blk51, scanSmGuardCode])).trans hmem47'
        have hemb55 : ∀ j : Fin r, c55.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
          (runPureSeq_regs_eq blk51 c51 (emb8 j) (by simp [blk51, scanSmGuardCode])).trans
            (by simp [c51, c49, c48, RAMData.set, hemb47' j])
        have ht55 : c55.time = c.time + (steps41 + 13) := by
          rw [runPureSeq_time blk51 c51 hOK51, hBlk51]; dsimp [c51, c49, c48]; omega
        have hs5_55 : c55.data.regs s5 = c.data.mem (corrBase + i) := by
          have hm49 : c49.data.mem = c.data.mem := hmem47'
          simp [c55, blk51, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c51, hs7EqI, hm49]
        have hs6_55 : c55.data.regs s6 = 0 := by
          simp [c55, blk51, scanSmGuardCode, runPureSeq, pureSeqStep, RAMData.set]
        have hCard55 := mem_card_of_subset_bound htch55Sub hBaseCard
        have hMem55 := hMemMono _ _ htch55Sub hBaseMem
        have e55 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c55)
          (by rw [runPureSeq_pc blk51 c51 hOK51]; exact hSlice 55 (by decide)) (by omega) hCard55 hMem55
        have eTo55 := (((((e41.trans eReadT).trans e47).trans e48).trans e49).trans e51).trans e55
        by_cases hNZ : c.data.mem (corrBase + i) ≠ 0
        · have hNe55 : c55.data.regs s5 ≠ c55.data.regs s6 := by rw [hs5_55, hs6_55]; exact hNZ
          simp only [hNe55, ↓reduceIte] at eTo55
          set c56 := { c55 with pc := c55.pc + 1, time := c55.time + 1 }
          have e56 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c56)
            (by rw [show c56.pc = basePC + 56 by dsimp [c56]; rw [runPureSeq_pc blk51 c51 hOK51]; rfl]; exact hSlice 56 (by decide))
            (by dsimp [c56]; omega) hCard55 hMem55
          refine ⟨_, _, by omega, eTo55.trans e56, hmem55, htch55Sub, htch55Lt, hemb55,
            by dsimp [c56]; omega, (runPureSeq_queries blk51 c51).trans (hq47.trans hq41), ?_⟩
          simp [hiLt, hNZ]
        · rw [not_ne_iff] at hNZ
          have hEq55 : c55.data.regs s5 = c55.data.regs s6 := by rw [hs5_55, hs6_55, hNZ]
          simp only [hEq55, ↓reduceIte] at eTo55
          set c57 := { c55 with pc := basePC + 57, time := c55.time + 1 }
          have e57 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c57)
            (hSlice 57 (by decide)) hFitQStart (by dsimp [c57]; omega) hCard55 hMem55
          set c58 := { c57 with pc := c57.pc + 1, data := c57.data.set s7 qStart, time := c57.time + 1 }
          have e58 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c58)
            (hSlice 58 (by decide)) (by dsimp [c58, c57]; omega) hCard55 hMem55
          refine ⟨_, _, by omega, (eTo55.trans e57).trans e58, hmem55, htch55Sub, htch55Lt,
            fun j => by simp [c58, c57, RAMData.set, hemb55 j],
            by dsimp [c58, c57]; omega, (runPureSeq_queries blk51 c51).trans (hq47.trans hq41), ?_⟩
          simp [hNZ, c58, RAMData.set]
      · have hs7GeQ : qStart ≤ c49.data.regs s7 := hs7_49.symm ▸ hs7Ge (Nat.le_of_not_lt hiLt)
        have hNotLt : ¬ c49.data.regs s7 < c49.data.regs s6 := by rw [hs6_49]; omega
        simp only [hNotLt, ↓reduceIte] at e49
        set c50 := { c49 with pc := c49.pc + 1, time := c49.time + 1 }
        have e50 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c50)
          (by rw [show c50.pc = basePC + 50 by dsimp [c50, c49, c48]; omega]; exact hSlice 50 (by decide))
          (by dsimp [c50, c49, c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
        refine ⟨_, _, by omega, ((((e41.trans eReadT).trans e47).trans e48).trans e49).trans e50,
          hmem47', htch47' ▸ hSub, fun a _ => by rw [htch47'],
          fun j => by simp [c50, c49, c48, RAMData.set, hemb47' j],
          by dsimp [c50, c49, c48]; omega, hq47.trans hq41, ?_⟩
        simp [hiLt, c50, hs7GeQ]

/-- Deterministic post-epilogue register map (for `corrEpilogueCode`). -/
@[expose] def corrEpilogueRegs {r : ℕ} (B qStart s7Val : ℕ) (hiRegs : Fin (r + 8) → ℕ)
    (out : List Bool) (regs₀ : Fin r → ℕ) : Fin (r + 8) → ℕ :=
  fun j =>
    if h : j.val < r then regs₀ ⟨j.val, h⟩
    else if j = s0 then
      if s7Val < qStart then (if out.getD 0 false then B + s7Val else 0) else qStart
    else if j = s1 then
      if s7Val < qStart then 1 else hiRegs s1
    else hiRegs j

/-- Deterministic post-epilogue memory map (sets `mem[B + s7Val] := 1` iff `s7Val < qStart` and
`out.getD 0 false = true`). -/
@[expose] def corrEpilogueMem (B qStart s7Val : ℕ) (hiMem : ℕ → ℕ) (out : List Bool)
    (mem₀ : ℕ → ℕ) : ℕ → ℕ :=
  fun a =>
    if a < B then mem₀ a
    else if s7Val < qStart ∧ out.getD 0 false = true ∧ a = B + s7Val then 1
    else hiMem a

/-- Deterministic post-epilogue touched set (for `corrEpilogueCode`). -/
@[expose] def corrEpilogueTouched (B qStart s7Val : ℕ) (hiTch : Finset ℕ) (out : List Bool)
    (tch₀ : Finset ℕ) : Finset ℕ :=
  if s7Val < qStart ∧ out.getD 0 false = true then insert (B + s7Val) (tch₀ ∪ hiTch)
  else tch₀ ∪ hiTch

/-- Deterministic post-epilogue snapshot (for `corrEpilogueCode`). -/
@[expose] def corrEpilogueSnap {r : ℕ} (B qStart s7Val : ℕ) (hiRegs : Fin (r + 8) → ℕ)
    (hiMem : ℕ → ℕ) (hiTch : Finset ℕ) (out : List Bool) (s₀ : RAMSnapshot r) :
    RAMSnapshot (r + 8) :=
  ⟨⟨corrEpilogueRegs B qStart s7Val hiRegs out s₀.data.regs,
    corrEpilogueMem B qStart s7Val hiMem out s₀.data.mem⟩,
   corrEpilogueTouched B qStart s7Val hiTch out s₀.touched⟩

/-- Lift a `< B` inner snapshot back to `(r + 8)` registers preserving `hiRegs`, `hiMem`, `hiTch`. -/
@[expose] def unproj8Lt {r : ℕ} (B : ℕ) (hiRegs : Fin (r + 8) → ℕ) (hiMem : ℕ → ℕ)
    (hiTch : Finset ℕ) (s₀ : RAMSnapshot r) : RAMSnapshot (r + 8) :=
  ⟨⟨fun j => if h : j.val < r then s₀.data.regs ⟨j.val, h⟩ else hiRegs j,
    fun a => if a < B then s₀.data.mem a else hiMem a⟩,
   s₀.touched ∪ hiTch⟩

theorem proj8Lt_unproj8Lt {r : ℕ} {B : ℕ} (hiRegs : Fin (r + 8) → ℕ) (hiMem : ℕ → ℕ)
    (hiTch : Finset ℕ) (hHiTch : ∀ a ∈ hiTch, B ≤ a) (s₀ : RAMSnapshot r)
    (hMem0 : ∀ a, B ≤ a → s₀.data.mem a = 0) (hTch0 : ∀ a ∈ s₀.touched, a < B) :
    proj8Lt B (unproj8Lt B hiRegs hiMem hiTch s₀) = s₀ := by
  cases s₀ with
  | mk d tch =>
      cases d with
      | mk regs mem =>
          unfold proj8Lt proj8LtData unproj8Lt
          congr 1
          · congr 1
            · funext i; simp [emb8]
            · funext a; by_cases hlt : a < B
              · simp [hlt]
              · simp only [hlt, ↓reduceIte]; exact (hMem0 a (Nat.le_of_not_lt hlt)).symm
          · ext a; simp only [Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨h, hlt⟩ => h.resolve_right fun ha => absurd hlt (Nat.not_lt.mpr (hHiTch a ha)),
              fun ha => ⟨Or.inl ha, hTch0 a ha⟩⟩

theorem proj8Lt_corrEpilogueSnap {r : ℕ} {B qStart s7Val : ℕ} (hiRegs : Fin (r + 8) → ℕ)
    (hiMem : ℕ → ℕ) (hiTch : Finset ℕ) (hHiTch : ∀ a ∈ hiTch, B ≤ a) (out : List Bool)
    (s₀ : RAMSnapshot r) (hMem0 : ∀ a, B ≤ a → s₀.data.mem a = 0)
    (hTch0 : ∀ a ∈ s₀.touched, a < B) :
    proj8Lt B (corrEpilogueSnap B qStart s7Val hiRegs hiMem hiTch out s₀) = s₀ := by
  cases s₀ with
  | mk d tch =>
      cases d with
      | mk regs mem =>
          unfold proj8Lt proj8LtData corrEpilogueSnap corrEpilogueRegs corrEpilogueMem corrEpilogueTouched
          congr 1
          · congr 1
            · funext i; simp [emb8]
            · funext a; by_cases hlt : a < B
              · simp [hlt]
              · simp only [hlt, ↓reduceIte]; exact (hMem0 a (Nat.le_of_not_lt hlt)).symm
          · ext a; dsimp only; split_ifs
            · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
              exact ⟨fun ⟨h, hlt⟩ => by rcases h with rfl | ha | ha <;> [omega; exact ha; exact absurd hlt (Nat.not_lt.mpr (hHiTch a ha))],
                fun ha => ⟨Or.inr (Or.inl ha), hTch0 a ha⟩⟩
            · simp only [Finset.mem_filter, Finset.mem_union]
              exact ⟨fun ⟨h, hlt⟩ => h.resolve_right fun ha => absurd hlt (Nat.not_lt.mpr (hHiTch a ha)),
                fun ha => ⟨Or.inl ha, hTch0 a ha⟩⟩

private theorem corrEpilogueRegs_eq_of {r : ℕ} {B qStart s7Val : ℕ}
    {hiRegs regs : Fin (r + 8) → ℕ} {out : List Bool} {regs₀ : Fin r → ℕ}
    (hLo : ∀ j : Fin r, regs (emb8 j) = regs₀ j)
    (hs0 : regs s0 = if s7Val < qStart then (if out.getD 0 false then B + s7Val else 0) else qStart)
    (hs1 : regs s1 = if s7Val < qStart then 1 else hiRegs s1)
    (hOther : ∀ j : Fin (r + 8), r ≤ j.val → j ≠ s0 → j ≠ s1 → regs j = hiRegs j) :
    regs = corrEpilogueRegs B qStart s7Val hiRegs out regs₀ := by
  funext j; unfold corrEpilogueRegs
  by_cases hj : j.val < r
  · simp only [hj, ↓reduceDIte]
    exact (congrArg regs (Fin.ext rfl : j = emb8 ⟨j.val, hj⟩)).trans (hLo ⟨j.val, hj⟩)
  · simp only [hj, ↓reduceDIte]
    by_cases h0 : j = s0
    · subst h0; simp [hs0]
    · by_cases h1 : j = s1
      · subst h1; simp [h0, hs1]
      · simp [h0, h1, hOther j (Nat.le_of_not_lt hj) h0 h1]

/-- Execution of `corrEpilogueCode qStart corrBase epPC ptr len` starting at `c.pc = epPC`:
runs in `≤ 11` pure steps + `.halt`, returning the exact `unpackWords` output `out` and snapshot
`corrEpilogueSnap corrBase qStart (c.data.regs s7) ... out s₀`. -/
theorem corrEpilogueCode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w qStart corrBase epPC T Q S fuel : ℕ} {ptr len : Fin r}
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 12, p[epPC + j]? = (corrEpilogueCode qStart corrBase epPC ptr len)[j]?)
    (hw0 : 0 < w) (hFit1 : Fits w 1) (hFitCorrEnd : Fits w (corrBase + qStart)) (hS : corrBase + qStart ≤ S)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hHiTch : ∀ a ∈ hiTch, corrBase ≤ a ∧ a < corrBase + qStart)
    (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) (hpc : c.pc = epPC)
    (hRegsLo : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j)
    (hRegsHi : ∀ k : Fin (r + 8), r ≤ k.val → c.data.regs k = hiRegs k)
    (hMemLo : ∀ a < corrBase, c.data.mem a = c₀.data.mem a)
    (hMemHi : ∀ a, corrBase ≤ a → c.data.mem a = hiMem a)
    (hTch : c.touched = c₀.touched ∪ hiTch) (hTch0 : ∀ a ∈ c₀.touched, a < corrBase)
    (hq : c.queries ≤ Q)
    (hFitOut : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hOutLt : ∀ a ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), a < corrBase)
    (hNonEmpty : hiRegs s7 < qStart → 0 < c₀.data.regs len)
    (hTime : c.time + 12 + wordsFor w (c₀.data.regs len) ≤ T) (hFuel : 12 ≤ fuel)
    (hPost :
      let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let snap₀ : RAMSnapshot r :=
        ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩
      post out (corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀)) :
    let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
    let snap₀ : RAMSnapshot r :=
      ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩
    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < corrBase + qStart) post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ cEnd : RAMCfg (r + 8),
      (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
        corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀ ∧
      ramRunWithin (spec := W) w RAMMacros.none p T fuel c = pure (some (out, cEnd)) := by
  intro out snap₀
  let memOK : Finset ℕ → Prop := fun t => ∀ a ∈ t, a < corrBase + qStart
  let tbAll : Finset ℕ := Finset.range (corrBase + qStart)
  have hBaseCard : tbAll.card ≤ S := by simpa [tbAll] using hS
  have hBaseMem : memOK tbAll := fun a ha => Finset.mem_range.mp ha
  have hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁ := fun _ _ h h2 a ha => h2 a (h ha)
  have hMemC : memOK c.touched := fun a ha => by
    rw [hTch, Finset.mem_union] at ha
    rcases ha with ha | ha
    · have := hTch0 a ha; omega
    · exact (hHiTch a ha).2
  have hSubC : c.touched ⊆ tbAll := fun a ha => Finset.mem_range.mpr (hMemC a ha)
  have hCardC : c.touched.card ≤ S := mem_card_of_subset_bound hSubC hBaseCard
  have hFitQStart : Fits w qStart := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hFitCorrBase : Fits w corrBase := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hs7Eq : c.data.regs s7 = hiRegs s7 := hRegsHi s7 (by dsimp [s7]; omega)
  have hFinishHalt : ∀ (k : ℕ) (cH : RAMCfg (r + 8)),
      k ≤ 11 → PureExec w T S memOK p k c cH → cH.pc = epPC + 11 → cH.time = c.time + k →
      cH.queries = c.queries →
      cH.data.regs = corrEpilogueRegs corrBase qStart (hiRegs s7) hiRegs out c₀.data.regs →
      cH.data.mem = corrEpilogueMem corrBase qStart (hiRegs s7) hiMem out c₀.data.mem →
      cH.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) =
        corrEpilogueTouched corrBase qStart (hiRegs s7) hiTch out snap₀.touched →
      memOK cH.touched →
      ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
      ∃ cEnd : RAMCfg (r + 8),
        (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
          corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T fuel c = pure (some (out, cEnd)) := by
    intro k cH hk ePre hpcH htimeH hqH hRegsH hMemH hTchH hMemOKH
    have hHaltPC : p[cH.pc]? = some (.halt (emb8 ptr) (emb8 len)) := by rw [hpcH]; exact hSlice 11 (by decide)
    have hPtrH : cH.data.regs (emb8 ptr) = c₀.data.regs ptr := by rw [hRegsH]; simp [corrEpilogueRegs, emb8]
    have hLenH : cH.data.regs (emb8 len) = c₀.data.regs len := by rw [hRegsH]; simp [corrEpilogueRegs, emb8]
    set cEnd := { cH with time := cH.time + 1 + wordsFor w (c₀.data.regs len),
                          touched := cH.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }
    have hUnpH : unpackWords w cH.data.mem (c₀.data.regs ptr) (c₀.data.regs len) = out := by
      unfold out unpackWords; congr 1; apply List.flatMap_congr; intro j hj
      rw [List.mem_range] at hj
      have hjLt := hOutLt (c₀.data.regs ptr + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [hMemH]; simp [corrEpilogueMem, hjLt]
    have hStepH : ramStepWithin (spec := W) w RAMMacros.none T p cH = pure (.halt out cEnd) := by
      simp [ramStepWithin, ramInstrPreCost, hHaltPC, ramStep, hPtrH, hLenH,
        show cH.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T by omega,
        show cH.time + 1 + wordsFor w (c₀.data.regs len) ≤ T by omega, hFitOut, hUnpH, cEnd]
    have hSnapEq : (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
        corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀ := by
      unfold corrEpilogueSnap; refine congrArg₂ RAMSnapshot.mk ?_ hTchH
      cases hD : cH.data with | mk regs mem => exact congrArg₂ RAMData.mk (by rw [← hRegsH, hD]) (by rw [← hMemH, hD])
    have hMemEnd : memOK cEnd.touched := fun a ha => by
      dsimp [cEnd] at ha; rw [Finset.mem_union] at ha; rcases ha with ha | ha
      · exact hMemOKH a ha
      · have := hOutLt a ha; omega
    obtain ⟨fRem, rfl⟩ : ∃ fRem, fuel = k + (fRem + 1) := ⟨fuel - k - 1, by omega⟩
    refine ⟨ePre.ramRunHaltsAt hq ?_, ePre.ramCanonQueriesWhere ?_, cEnd, hSnapEq, ?_⟩
    · refine ⟨by omega, hqH.symm ▸ hq, mem_card_of_subset_bound (fun a ha => Finset.mem_range.mpr (hMemOKH a ha)) hBaseCard,
        hMemOKH, by unfold _root_.MainSecurity.ramQueryPreOK; rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepH, mem_supportAnsAt_pure] at hst; subst hst
      exact ⟨by dsimp [cEnd]; omega, hqH.symm ▸ hq,
        mem_card_of_subset_bound (fun a ha => Finset.mem_range.mpr (hMemEnd a ha)) hBaseCard, hMemEnd, hSnapEq ▸ hPost⟩
    · refine ⟨by rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepH, mem_supportAnsAt_pure] at hst; subst hst; trivial
    · rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStepH, pure_bind]
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c)
    (by rw [hpc]; exact hSlice 0 (by decide)) hFitQStart (by omega) hCardC hMemC
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 qStart, time := c.time + 1 }
  have e1 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
    (by rw [show c1.pc = epPC + 1 by dsimp [c1]; omega]; exact hSlice 1 (by decide))
    (by dsimp [c1]; omega) hCardC hMemC
  have hs0_1 : c1.data.regs s0 = qStart := by simp [c1, RAMData.set]
  have hs7_1 : c1.data.regs s7 = hiRegs s7 := by simp [c1, RAMData.set, hs7Eq]
  by_cases hLtQ : hiRegs s7 < qStart
  · have hCond1 : c1.data.regs s7 < c1.data.regs s0 := by rw [hs7_1, hs0_1]; exact hLtQ
    simp only [hCond1, ↓reduceIte] at e1
    set c3 := { c1 with pc := epPC + 3, time := c1.time + 1 }
    have hLenPos := hNonEmpty hLtQ
    have hWfPos : 0 < wordsFor w (c₀.data.regs len) := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
    have hPtrInIco : c₀.data.regs ptr ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hPtrLtB := hOutLt _ hPtrInIco
    have hPtr3 : c3.data.regs (emb8 ptr) = c₀.data.regs ptr := by
      simp [c3, c1, RAMData.set, hRegsLo]
    have hBit0 : (c₀.data.mem (c₀.data.regs ptr) &&& 1) = if out.getD 0 false then 1 else 0 := by
      have hG := RamGadgets.getD_unpackWords hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) 0 hLenPos
      simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hG
      rw [and_one_eq_testBit0, hG]
    let blk3 := ((corrEpilogueCode qStart corrBase epPC ptr len).drop 3).take 3
    have hBlk3 : blk3.length = 3 := rfl
    have hOK3 : pureSeqOK w tbAll blk3 c3 := by
      simp [blk3, corrEpilogueCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep,
        RAMData.set, RAMBinOp.eval, tbAll, -Nat.and_one_is_mod, -List.getD_eq_getElem?_getD, hPtr3,
        show c3.data.mem (c₀.data.regs ptr) = c₀.data.mem (c₀.data.regs ptr) from hMemLo _ hPtrLtB, hBit0]
      refine ⟨by omega, hFit1, ?_⟩
      split_ifs <;> [exact hFit1; exact Nat.two_pow_pos w]
    have e3 := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk3 c3
      (fetch_of_slice hSlice (by decide) (by simp) rfl) hSubC
      (by rw [hBlk3]; dsimp [c3, c1]; omega) hOK3
    rw [hBlk3] at e3
    set c6 := runPureSeq blk3 c3
    have hSub6 : c6.touched ⊆ tbAll := runPureSeq_touched_subset blk3 c3 hOK3 hSubC
    have hMem6 := hMemMono _ _ hSub6 hBaseMem
    have hCard6 := mem_card_of_subset_bound hSub6 hBaseCard
    have hs0_6 : c6.data.regs s0 = if out.getD 0 false then 1 else 0 := by
      simp [c6, blk3, corrEpilogueCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval,
        -Nat.and_one_is_mod, -List.getD_eq_getElem?_getD, hPtr3,
        show c3.data.mem (c₀.data.regs ptr) = c₀.data.mem (c₀.data.regs ptr) from hMemLo _ hPtrLtB, hBit0]
    have hs1_6 : c6.data.regs s1 = 1 := by
      simp [c6, blk3, corrEpilogueCode, runPureSeq, pureSeqStep, RAMData.set]
    have hTch6Union : c6.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) =
        snap₀.touched ∪ hiTch := by
      have hTch6 : c6.touched = insert (c₀.data.regs ptr) c.touched := by
        simp [c6, blk3, corrEpilogueCode, runPureSeq, pureSeqStep, c3, c1, RAMData.set, hRegsLo]
      rw [hTch6, hTch]; dsimp only [snap₀]
      ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | h | h) | h)
        · exact Or.inl (Or.inr hPtrInIco)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h) <;> tauto
    have e6 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c6)
      (by rw [runPureSeq_pc blk3 c3 hOK3]; exact hSlice 6 (by decide))
      (by rw [runPureSeq_time blk3 c3 hOK3, hBlk3]; dsimp [c3, c1]; omega) hCard6 hMem6
    cases hOutB : out.getD 0 false with
    | false =>
        have hNe6 : c6.data.regs s0 ≠ c6.data.regs s1 := by rw [hs0_6, hOutB, hs1_6]; decide
        simp only [hNe6, ↓reduceIte] at e6
        set c7 := { c6 with pc := c6.pc + 1, time := c6.time + 1 }
        have e7 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c7)
          (by rw [show c7.pc = epPC + 7 by dsimp [c7]; rw [runPureSeq_pc blk3 c3 hOK3]; rfl]; exact hSlice 7 (by decide))
          (by dsimp [c7]; rw [runPureSeq_time blk3 c3 hOK3, hBlk3]; dsimp [c3, c1]; omega) hCard6 hMem6
        refine hFinishHalt 7 _ (by decide) ((((e0.trans e1).trans e3).trans e6).trans e7) rfl
          (by dsimp [c7]; rw [runPureSeq_time blk3 c3 hOK3, hBlk3])
          (runPureSeq_queries blk3 c3) ?_ ?_ (by unfold corrEpilogueTouched; rw [hOutB]; simp [c7, hTch6Union]) hMem6
        · refine corrEpilogueRegs_eq_of
            (fun j => (runPureSeq_regs_eq blk3 c3 (emb8 j) (by simp [blk3, corrEpilogueCode])).trans
              (by simp [c3, c1, RAMData.set, hRegsLo]))
            (by dsimp [c7]; rw [hs0_6, hOutB]; simp [hLtQ]) (by simp [c7, hs1_6, hLtQ])
            (fun j hj h0 h1 => (runPureSeq_regs_eq blk3 c3 j
              (by simp [blk3, corrEpilogueCode, -fin_eq_iff_val, Ne.symm h0, Ne.symm h1])).trans
              (by simp [c3, c1, RAMData.set, -fin_eq_iff_val, h0, hRegsHi j hj]))
        · funext a; unfold corrEpilogueMem
          rw [show c7.data.mem = c.data.mem from runPureSeq_mem_eq blk3 c3 (by simp [blk3, corrEpilogueCode])]
          simp only [hOutB, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
          split_ifs with ha
          · exact hMemLo a ha
          · exact hMemHi a (Nat.le_of_not_lt ha)
    | true =>
        have hEq6 : c6.data.regs s0 = c6.data.regs s1 := by rw [hs0_6, hOutB, hs1_6]; rfl
        simp only [hEq6, ↓reduceIte] at e6
        set c8 := { c6 with pc := epPC + 8, time := c6.time + 1 }
        have hs7_8 : c8.data.regs s7 = hiRegs s7 :=
          (runPureSeq_regs_eq blk3 c3 s7 (by simp [blk3, corrEpilogueCode])).trans hs7_1
        let blk8 := ((corrEpilogueCode qStart corrBase epPC ptr len).drop 8).take 3
        have hBlk8 : blk8.length = 3 := rfl
        have hOK8 : pureSeqOK w tbAll blk8 c8 := by
          simp [blk8, corrEpilogueCode, List.drop, List.take, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, tbAll, hs7_8]
          exact ⟨hFitCorrBase, lt_of_le_of_lt (by omega) hFitCorrEnd, by omega⟩
        have e8 := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk8 c8
          (fetch_of_slice hSlice (by decide) (by simp) rfl) hSub6
          (by dsimp [c8]; rw [hBlk8, runPureSeq_time blk3 c3 hOK3, hBlk3]; dsimp [c3, c1]; omega) hOK8
        rw [hBlk8] at e8
        set c11 := runPureSeq blk8 c8
        have hSub11 := runPureSeq_touched_subset blk8 c8 hOK8 hSub6
        refine hFinishHalt 9 c11 (by decide) ((((e0.trans e1).trans e3).trans e6).trans e8)
          (by rw [runPureSeq_pc blk8 c8 hOK8]; rfl)
          (by rw [runPureSeq_time blk8 c8 hOK8, hBlk8]; dsimp [c8]; rw [runPureSeq_time blk3 c3 hOK3, hBlk3])
          ((runPureSeq_queries blk8 c8).trans (runPureSeq_queries blk3 c3)) ?_ ?_ ?_ (hMemMono _ _ hSub11 hBaseMem)
        · refine corrEpilogueRegs_eq_of
            (fun j => (runPureSeq_regs_eq blk8 c8 (emb8 j) (by simp [blk8, corrEpilogueCode])).trans
              ((runPureSeq_regs_eq blk3 c3 (emb8 j) (by simp [blk3, corrEpilogueCode])).trans
                (by simp [c3, c1, RAMData.set, hRegsLo])))
            (by rw [hOutB]; simp [c11, blk8, corrEpilogueCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs7_8, hLtQ])
            (by simpa [c8, hs1_6, hLtQ] using runPureSeq_regs_eq blk8 c8 s1 (by simp [blk8, corrEpilogueCode]))
            (fun j hj h0 h1 => (runPureSeq_regs_eq blk8 c8 j
              (by simp [blk8, corrEpilogueCode, -fin_eq_iff_val, Ne.symm h0])).trans
              ((runPureSeq_regs_eq blk3 c3 j
                (by simp [blk3, corrEpilogueCode, -fin_eq_iff_val, Ne.symm h0, Ne.symm h1])).trans
                (by simp [c3, c1, RAMData.set, -fin_eq_iff_val, h0, hRegsHi j hj])))
        · funext a; unfold corrEpilogueMem
          have hmem11 : c11.data.mem = Function.update c.data.mem (corrBase + hiRegs s7) 1 := by
            have hmem8 : c8.data.mem = c.data.mem := runPureSeq_mem_eq blk3 c3 (by simp [blk3, corrEpilogueCode])
            simp [c11, blk8, corrEpilogueCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs7_8, show c8.data.regs s1 = 1 from hs1_6, hmem8]
          rw [hmem11]; by_cases ha : a < corrBase
          · simp only [ha, ↓reduceIte]; rw [Function.update_of_ne (by omega)]; exact hMemLo a ha
          · simp only [ha, ↓reduceIte, hLtQ, hOutB, true_and]
            by_cases haEq : a = corrBase + hiRegs s7
            · subst haEq; simp
            · simp only [haEq, ↓reduceIte, Function.update_of_ne haEq]; exact hMemHi a (Nat.le_of_not_lt ha)
        · unfold corrEpilogueTouched; simp only [hLtQ, hOutB, and_self, ↓reduceIte]
          have ht11 : c11.touched = insert (corrBase + hiRegs s7) c6.touched := by
            have ht8 : c8.touched = c6.touched := rfl
            simp [c11, blk8, corrEpilogueCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs7_8, ht8]
          rw [ht11, Finset.insert_union, hTch6Union]
  · have hNotLt : ¬ c1.data.regs s7 < c1.data.regs s0 := by rw [hs7_1, hs0_1]; exact hLtQ
    simp only [hNotLt, ↓reduceIte] at e1
    set c2 := { c1 with pc := c1.pc + 1, time := c1.time + 1 }
    have e2 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c2)
      (by rw [show c2.pc = epPC + 2 by dsimp [c2, c1]; omega]; exact hSlice 2 (by decide))
      (by dsimp [c2, c1]; omega) hCardC hMemC
    refine hFinishHalt 3 _ (by decide) ((e0.trans e1).trans e2) rfl rfl rfl ?_ ?_ ?_ hMemC
    · exact corrEpilogueRegs_eq_of
        (fun j => by simp [c2, c1, RAMData.set, hRegsLo])
        (by simp [c2, hs0_1, hLtQ])
        (by simp [c2, c1, RAMData.set, hLtQ, hRegsHi s1 (by dsimp [s1]; omega)])
        (fun j hj h0 _ => by simp [c2, c1, RAMData.set, -fin_eq_iff_val, h0, hRegsHi j hj])
    · funext a; unfold corrEpilogueMem; simp only [hLtQ, false_and, ↓reduceIte]
      split_ifs with ha
      · exact hMemLo a ha
      · exact hMemHi a (Nat.le_of_not_lt ha)
    · unfold corrEpilogueTouched; simp only [hLtQ, false_and, ↓reduceIte]
      dsimp [c2, c1, snap₀]; rw [hTch]; ext x; simp only [Finset.mem_union]; tauto

private theorem unpackWords_congr_pred {w : ℕ} {lo : ℕ → Prop} {mem₁ mem₂ : ℕ → ℕ}
    {a n : ℕ} (hLo : ∀ x ∈ Finset.Ico a (a + wordsFor w n), lo x)
    (hEq : ∀ x, lo x → mem₁ x = mem₂ x) :
    unpackWords w mem₁ a n = unpackWords w mem₂ a n := by
  unfold unpackWords; congr 1; apply List.flatMap_congr; intro j hj
  rw [List.mem_range] at hj
  rw [hEq (a + j) (hLo (a + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))]

private theorem writeWords_congr_pred {lo : ℕ → Prop} {mem₁ mem₂ : ℕ → ℕ} {o : ℕ} {ws : List ℕ}
    (hLo : ∀ x ∈ Finset.Ico o (o + ws.length), lo x) (hEq : ∀ x, lo x → mem₁ x = mem₂ x) :
    (∀ x, lo x → writeWords mem₁ o ws x = writeWords mem₂ o ws x) ∧
    (∀ x, ¬ lo x → writeWords mem₁ o ws x = mem₁ x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold writeWords; split_ifs with h
    · rfl
    · exact hEq x hx
  · unfold writeWords; split_ifs with h
    · exact absurd (hLo x (Finset.mem_Ico.mpr ⟨h.1, by omega⟩)) hx
    · rfl

/-- Exact `ramLoad` correspondence under `proj8Lt B` when `1 + wordsFor w bs.length ≤ B`. -/
theorem ramLoad_proj8Lt {r : ℕ} {w B : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool)
    (hInB : 1 + wordsFor w bs.length ≤ B) (hw0 : 0 < w)
    {c : RAMCfg (r + 8)} (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c) :
    ∃ c₀ : RAMCfg r,
      _root_.MainSecurity.ramLoad w (proj8Lt B snap) bs = some c₀ ∧
      CfgLiftLtRel B 0 0 snap.data.regs snap.data.mem (snap.touched.filter (fun a => ¬ a < B)) c c₀ := by
  unfold _root_.MainSecurity.ramLoad at hLoad ⊢; dsimp only at hLoad ⊢
  split_ifs at hLoad with hFit; cases hLoad; simp only [hFit]
  have hwsLen := packBits_length hw0 bs
  refine ⟨_, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, rfl, rfl, ?_⟩
  · intro a ha; dsimp only [proj8Lt, proj8LtData, writeWords]; split_ifs <;> rfl
  · intro a ha; dsimp only [writeWords]; split_ifs with h
    · simp only [List.length_cons, hwsLen] at h; omega
    · rfl
  · dsimp only [proj8Lt]; ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases ha : a < B
    · simp [ha]
    · simp [ha, show ¬ a < (packBits w bs).length + 1 by omega]

private theorem supportAnsAt_ramRunWithin_next {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {c c' : RAMCfg r} {o : Option (List Bool × RAMCfg r)}
    (hStep : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c))
    (hRun : o ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T fuel c')) :
    o ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c) := by
  rw [_root_.MainSecurity.ramRunWithin.eq_def]; dsimp only
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hStep hRun ⊢
  exact ⟨.next c', hStep, hRun⟩

private theorem supportAnsAt_ramRunWithin_halt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {c c' : RAMCfg r} {out : List Bool}
    (hStep : RAMStep.halt out c' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    some (out, c') ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c) := by
  rw [_root_.MainSecurity.ramRunWithin.eq_def]; dsimp only
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hStep ⊢
  exact ⟨.halt out c', hStep, by simp⟩

private theorem ramRunHaltsAt_memOK {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt W w p T Q S ansW memOK post fuel c) : memOK c.touched := by
  cases fuel with | zero => exact False.elim h | succ _ => exact h.2.2.2.1

private def CfgLiftGenRel {r : ℕ} (lo : ℕ → Prop) (off Δt : ℕ)
    (hiRegs : Fin (r + 8) → ℕ) (hiMem : ℕ → ℕ) (hiTch : Finset ℕ)
    (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) : Prop :=
  c.pc = c₀.pc + off ∧
  (∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j) ∧
  (∀ k : Fin (r + 8), r ≤ k.val → c.data.regs k = hiRegs k) ∧
  (∀ a, lo a → c.data.mem a = c₀.data.mem a) ∧
  (∀ a, ¬ lo a → c.data.mem a = hiMem a) ∧
  c.time = c₀.time + Δt ∧ c.queries = c₀.queries ∧ c.touched = c₀.touched ∪ hiTch

private theorem cfgLiftGenRel_of_lt {r B off Δt : ℕ}
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (h : CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀) :
    CfgLiftGenRel (· < B) off Δt hiRegs hiMem hiTch c c₀ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => h.2.2.2.2.1 a (Nat.le_of_not_lt ha),
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem cfgLiftLtRel_of_gen {r B off Δt : ℕ}
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (h : CfgLiftGenRel (· < B) off Δt hiRegs hiMem hiTch c c₀) :
    CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => h.2.2.2.2.1 a (Nat.not_lt_of_ge ha),
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem cfgLiftGenRel_set_emb8 {r off Δt : ℕ} {lo : ℕ → Prop}
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hRel : CfgLiftGenRel lo off Δt hiRegs hiMem hiTch c c₀) (d : Fin r) (v : ℕ)
    {t' t₀' : Finset ℕ} (htch' : t' = t₀' ∪ hiTch) :
    CfgLiftGenRel lo off Δt hiRegs hiMem hiTch
      { c with pc := c.pc + 1, data := c.data.set (emb8 d) v, time := c.time + 1, touched := t' }
      { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1, touched := t₀' } :=
  ⟨by dsimp; have := hRel.1; omega,
   fun l => by
     by_cases hl : l = d
     · subst hl; simp [RAMData.set]
     · simp [RAMData.set, hl, RamGadgets.emb8_injective.ne hl, hRel.2.1],
   fun k hk => by simp [RAMData.set, show k ≠ emb8 d from fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega, hRel.2.2.1 k hk],
   hRel.2.2.2.1, hRel.2.2.2.2.1, by dsimp; have := hRel.2.2.2.2.2.1; omega, hRel.2.2.2.2.2.2.1, htch'⟩

private theorem ramCanonQueriesWhere_true {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} :
    ∀ (fuel : ℕ) (c : RAMCfg r), ramCanonQueriesWhere W w (fun _ _ => True) p T ansW fuel c
  | 0, _ => trivial
  | fuel + 1, c => ⟨by cases p[c.pc]? with | none => trivial | some ins => cases ins <;> (try intro _; trivial) <;> trivial,
      fun st _ => by cases st with | fault | halt _ _ => trivial | next c' => exact ramCanonQueriesWhere_true fuel c'⟩

/-- Unified halting, canonical-query, and exact `ramRunWithin` transfer across `shiftLift8`
under `CfgLiftGenRel lo`, parameterized by `lo`, `memOK₀`/`memOK₁`, and `hHaltCase` so ONE
instruction-level lockstep proof covers ALL THREE wrappers: full-memory `liftRegs8`
(`evalRAMPhase_shiftLift8_restrictHonest`), bounded-memory `liftRegs8` (`ramRun_shiftLift8_lt`),
and `shiftLift8 off p₀.dropLast ++ corrEpilogueCode` (`ramRun_dropLast_epilogue_lt`)! -/
private theorem ramRun_shiftLift8_gen {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S epFuel : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    {lo : ℕ → Prop} {memOK₀ memOK₁ : Finset ℕ → Prop}
    (hSlice : ∀ k ins, p₀[k]? = some ins → (∀ ptr len, ins ≠ .halt ptr len) →
      p[k + off]? = some (shiftLiftInstr8 off ins))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hMemLo : ∀ t₀, memOK₀ t₀ → ∀ a ∈ t₀, lo a)
    (hBS : ∀ t₀ : Finset ℕ, t₀.card ≤ S → memOK₀ t₀ → (t₀ ∪ hiTch).card ≤ S ∧ memOK₁ (t₀ ∪ hiTch))
    {post₀ : List Bool → RAMSnapshot r → Prop} {qBufOK : ℕ → List Bool → Prop} {haltPc : ℕ → Prop}
    (snapFn : List Bool → RAMSnapshot r → RAMSnapshot (r + 8))
    (hHaltCase : ∀ (fuel' : ℕ) (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) (ptr len : Fin r),
      epFuel + 1 ≤ fuel' → CfgLiftGenRel lo off Δt hiRegs hiMem hiTch c c₀ →
      p₀[c₀.pc]? = some (.halt ptr len) → haltPc c₀.pc → c₀.queries ≤ Q →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.touched.card ≤ S → memOK₀ c₀.touched →
      (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))).card ≤ S →
      memOK₀ (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) →
      post₀ (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len))
        ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩ →
      let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let snap₀ : RAMSnapshot r :=
        ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩
      ramRunHaltsAt W w p T Q S ansW memOK₁
        (fun out' snap' => ∃ s₀, post₀ out' s₀ ∧ memOK₀ s₀.touched ∧ snap' = snapFn out' s₀)
        fuel' c ∧
      ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
      ∃ cEnd : RAMCfg (r + 8),
        (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) = snapFn out snap₀ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T fuel' c = pure (some (out, cEnd))) :
    ∀ (fuel fuel' : ℕ), fuel + epFuel ≤ fuel' →
      ∀ {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
        CfgLiftGenRel lo off Δt hiRegs hiMem hiTch c c₀ →
        ramRunHaltsAt W w p₀ T₀ Q S ansW memOK₀ post₀ fuel c₀ →
        ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀ →
        (∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := W) ansW
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀) → haltPc c_end.pc) →
        ramRunHaltsAt W w p T Q S ansW memOK₁
          (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
            memOK₀ snap₀.touched ∧ snap = snapFn out snap₀) fuel' c ∧
        ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
        ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
          simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hH _ _; exact False.elim hH
  | succ fuel ih =>
      intro fuel' hle c c₀ hRel hH hCan hHaltAt
      obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
      have ⟨hpc, hRegsLo, hRegsHi, hMemLo', hMemHi, htime, hqEq, htchEq⟩ := hRel
      obtain ⟨ht₀, hq₀, hs₀, hm₀, hPre₀, hNext₀⟩ := hH
      obtain ⟨hCan₀, hCanNext₀⟩ := hCan
      have hNotFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNext₀ .fault hf
      have hBS_c := hBS c₀.touched hs₀ hm₀
      have hCardC : c.touched.card ≤ S := htchEq ▸ hBS_c.1
      have hMemC : memOK₁ c.touched := htchEq ▸ hBS_c.2
      cases hIns : p₀[c₀.pc]? with
      | none => exact absurd (by simp [ramStepWithin, hIns, supportAnsAt]) hNotFault₀
      | some ins =>
          have hPreT₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; exact hNotFault₀ (by simp [ramStepWithin, hIns, hOver, supportAnsAt])
          by_cases hIsHalt : ∃ ptr len, ins = .halt ptr len
          · obtain ⟨ptr, len, rfl⟩ := hIsHalt
            have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
              by_contra hnf; exact hNotFault₀ (by simp [ramStepWithin, hIns, hPreT₀, ramStep, hnf, supportAnsAt])
            have htH₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
              by_contra hOver; exact hNotFault₀ (by simp [ramStepWithin, hIns, hPreT₀, ramStep, hfA, hOver, supportAnsAt])
            set cH₀ : RAMCfg r :=
              { c₀ with time := c₀.time + 1 + wordsFor w (c₀.data.regs len),
                        touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }
            have hStep₀ : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
                pure (.halt (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) cH₀) := by
              simp [ramStepWithin, hIns, hPreT₀, ramStep, hfA, htH₀, cH₀]
            have hStepMem₀ : RAMStep.halt (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) cH₀ ∈
                supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
              rw [hStep₀, mem_supportAnsAt_pure]
            have hHalt₀ := hNext₀ _ hStepMem₀
            have hHaltPc₀ : haltPc c₀.pc := hHaltAt _ cH₀ (supportAnsAt_ramRunWithin_halt (fuel := fuel) hStepMem₀)
            obtain ⟨hRes1, hRes2, cEnd, hSnapEq, hRunEq⟩ := hHaltCase (f' + 1) c c₀ ptr len (by omega) hRel hIns
              hHaltPc₀ hq₀ hfA htH₀ hs₀ hm₀ hHalt₀.2.2.1 hHalt₀.2.2.2.1 hHalt₀.2.2.2.2
            refine ⟨hRes1, hRes2, ?_⟩
            rw [hRunEq, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only
            rw [hStep₀, pure_bind, simulateQ_pure, simulateQ_pure, map_pure, map_pure]
            exact congrArg (fun s => pure (some (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len), s))) hSnapEq
          ·   have hNH : ∀ ptr len, ins ≠ .halt ptr len := fun ptr len h => hIsHalt ⟨ptr, len, h⟩
              have hpc' : p[c.pc]? = some (shiftLiftInstr8 off ins) := by rw [hpc]; exact hSlice c₀.pc ins hIns hNH
              have hPreCost : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
                  ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
                cases ins <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegsLo]
              have hPreT : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
                rw [hPreCost, htime]; omega
              have hQPreC : _root_.MainSecurity.ramQueryPreOK w p Q S memOK₁ c := by
                unfold _root_.MainSecurity.ramQueryPreOK at hPre₀ ⊢; rw [hpc']; rw [hIns] at hPre₀
                cases ins with
                | query ptr len o ol =>
                    dsimp only [shiftLiftInstr8] at hPre₀ ⊢
                    have hU : c.touched ∪ Finset.Ico (c.data.regs (emb8 ptr)) (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))) =
                        (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) ∪ hiTch := by
                      rw [hRegsLo ptr, hRegsLo len, htchEq]; ext x; simp only [Finset.mem_union]; tauto
                    have hBSq := hBS _ hPre₀.2.1 hPre₀.2.2
                    exact ⟨hqEq ▸ hPre₀.1, hU ▸ hBSq.1, hU ▸ hBSq.2⟩
                | _ => trivial
              have hDetNext : ∀ (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r),
                  (∀ ptr len o ol, ins ≠ .query ptr len o ol) →
                  ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') →
                  ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
                  CfgLiftGenRel lo off Δt hiRegs hiMem hiTch c' c₀' →
                  ramRunHaltsAt W w p T Q S ansW memOK₁
                    (fun out snap => ∃ snap₀, post₀ out snap₀ ∧ memOK₀ snap₀.touched ∧ snap = snapFn out snap₀) (f' + 1) c ∧
                  ramCanonQueriesWhere W w qBufOK p T ansW (f' + 1) c ∧
                  ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
                    simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T (f' + 1) c)) =
                  ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
                    simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ (fuel + 1) c₀)) :=
                fun c' c₀' hNQ hS hS₀ hRel' => by
                have hMem₀ : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
                    (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hS₀, mem_supportAnsAt_pure]
                obtain ⟨hIH1, hIH2, hIH3⟩ := ih f' (by omega) hRel' (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                  (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))
                refine ⟨⟨by omega, hqEq ▸ hq₀, hCardC, hMemC, hQPreC, fun st hst => by rw [hS, mem_supportAnsAt_pure] at hst; subst hst; exact hIH1⟩,
                  ⟨by rw [hpc']; cases ins with | query ptr len o ol => exact absurd rfl (hNQ ptr len o ol) | _ => trivial,
                   fun st hst => by rw [hS, mem_supportAnsAt_pure] at hst; subst hst; exact hIH2⟩, ?_⟩
                rw [_root_.MainSecurity.ramRunWithin.eq_def, _root_.MainSecurity.ramRunWithin.eq_def]
                dsimp only; rw [hS, hS₀, pure_bind, pure_bind]; exact hIH3
              cases ins with
              | halt ptr len => exact absurd rfl (hNH ptr len)
              | const d v =>
                  have hf : Fits w v := by by_contra hnf; exact hNotFault₀ (by simp [ramStepWithin, hIns, hPreT₀, ramStep, hnf, supportAnsAt])
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  exact hDetNext { c with pc := c.pc + 1, data := c.data.set (emb8 d) v, time := c.time + 1 }
                    { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1 }
                    (fun _ _ _ _ h => by cases h)
                    (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hf, show c.time + 1 ≤ T by omega])
                    (by simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, hf, ht1₀])
                    (cfgLiftGenRel_set_emb8 hRel d v htchEq)
              | copy d s =>
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  exact hDetNext { c with pc := c.pc + 1, data := c.data.set (emb8 d) (c₀.data.regs s), time := c.time + 1 }
                    { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.regs s), time := c₀.time + 1 }
                    (fun _ _ _ _ h => by cases h)
                    (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hRegsLo, show c.time + 1 ≤ T by omega])
                    (by simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, ht1₀])
                    (cfgLiftGenRel_set_emb8 hRel d (c₀.data.regs s) htchEq)
              | bin f d i j =>
                  have hf : Fits w (f.eval (c₀.data.regs i) (c₀.data.regs j)) := by
                    by_contra hnf; exact hNotFault₀ (by simp [ramStepWithin, hIns, hPreT₀, ramStep, hnf, supportAnsAt])
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  exact hDetNext { c with pc := c.pc + 1, data := c.data.set (emb8 d) (f.eval (c₀.data.regs i) (c₀.data.regs j)), time := c.time + 1 }
                    { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (f.eval (c₀.data.regs i) (c₀.data.regs j)), time := c₀.time + 1 }
                    (fun _ _ _ _ h => by cases h)
                    (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hRegsLo, hf, show c.time + 1 ≤ T by omega])
                    (by simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, hf, ht1₀])
                    (cfgLiftGenRel_set_emb8 hRel d _ htchEq)
              | load d a =>
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  have hStep₀ : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next
                      { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.mem (c₀.data.regs a)),
                                time := c₀.time + 1, touched := insert (c₀.data.regs a) c₀.touched }) := by
                    simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, ht1₀]
                  have haLo : lo (c₀.data.regs a) :=
                    hMemLo _ (ramRunHaltsAt_memOK (hNext₀ _ (by rw [hStep₀, mem_supportAnsAt_pure]))) _ (Finset.mem_insert_self _ _)
                  exact hDetNext { c with pc := c.pc + 1, data := c.data.set (emb8 d) (c₀.data.mem (c₀.data.regs a)),
                                          time := c.time + 1, touched := insert (c₀.data.regs a) c.touched } _
                    (fun _ _ _ _ h => by cases h)
                    (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hRegsLo, hMemLo' _ haLo, show c.time + 1 ≤ T by omega])
                    hStep₀ (cfgLiftGenRel_set_emb8 hRel d _ (by rw [htchEq, Finset.insert_union]))
              | store a s =>
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  have hStep₀ : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next
                      { c₀ with pc := c₀.pc + 1, data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩,
                                time := c₀.time + 1, touched := insert (c₀.data.regs a) c₀.touched }) := by
                    simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, ht1₀]
                  have haLo : lo (c₀.data.regs a) :=
                    hMemLo _ (ramRunHaltsAt_memOK (hNext₀ _ (by rw [hStep₀, mem_supportAnsAt_pure]))) _ (Finset.mem_insert_self _ _)
                  exact hDetNext
                    { c with pc := c.pc + 1, data := ⟨c.data.regs, Function.update c.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩,
                             time := c.time + 1, touched := insert (c₀.data.regs a) c.touched } _
                    (fun _ _ _ _ h => by cases h)
                    (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hRegsLo, show c.time + 1 ≤ T by omega])
                    hStep₀
                    ⟨by dsimp; omega, hRegsLo, hRegsHi,
                     fun x hx => by
                       by_cases hxa : x = c₀.data.regs a
                       · subst hxa; simp
                       · simp [Function.update_of_ne hxa, hMemLo' x hx],
                     fun x hx => by dsimp; rw [Function.update_of_ne (fun h => hx (by rwa [h]))]; exact hMemHi x hx,
                     by dsimp; omega, hqEq, by dsimp; rw [htchEq, Finset.insert_union]⟩
              | jump t =>
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  exact hDetNext { c with pc := t + off, time := c.time + 1 } { c₀ with pc := t, time := c₀.time + 1 }
                    (fun _ _ _ _ h => by cases h)
                    (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, show c.time + 1 ≤ T by omega])
                    (by simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, ht1₀])
                    ⟨rfl, hRegsLo, hRegsHi, hMemLo', hMemHi, by dsimp; omega, hqEq, htchEq⟩
              | branch cnd t =>
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  cases cnd with
                  | eq i j =>
                      exact hDetNext
                        { c with pc := if c₀.data.regs i = c₀.data.regs j then t + off else c.pc + 1, time := c.time + 1 }
                        { c₀ with pc := if c₀.data.regs i = c₀.data.regs j then t else c₀.pc + 1, time := c₀.time + 1 }
                        (fun _ _ _ _ h => by cases h)
                        (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, RamGadgets.liftCond8, ramStep, hRegsLo, show c.time + 1 ≤ T by omega])
                        (by simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, ht1₀])
                        ⟨by dsimp; split_ifs <;> omega, hRegsLo, hRegsHi, hMemLo', hMemHi, by dsimp; omega, hqEq, htchEq⟩
                  | lt i j =>
                      exact hDetNext
                        { c with pc := if c₀.data.regs i < c₀.data.regs j then t + off else c.pc + 1, time := c.time + 1 }
                        { c₀ with pc := if c₀.data.regs i < c₀.data.regs j then t else c₀.pc + 1, time := c₀.time + 1 }
                        (fun _ _ _ _ h => by cases h)
                        (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, RamGadgets.liftCond8, ramStep, hRegsLo, show c.time + 1 ≤ T by omega])
                        (by simp [ramStepWithin, ramInstrPreCost, hIns, ramStep, ht1₀])
                        ⟨by dsimp; split_ifs <;> omega, hRegsLo, hRegsHi, hMemLo', hMemHi, by dsimp; omega, hqEq, htchEq⟩
              | rand d hi =>
                  have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀; omega
                  have ht1 : c.time + 1 ≤ T := by omega
                  have hStepRand : ∀ v : Fin (c₀.data.regs hi + 1), Fits w v.val ∧
                      RAMStep.next { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 } ∈
                        supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun v => by
                    have hfv : Fits w v.val := by
                      by_contra hnf; apply hNotFault₀
                      simp only [ramStepWithin, ramInstrPreCost, hIns, ht1₀, ↓reduceIte, ramStep, bind_assoc, pure_bind]
                      rw [mem_supportAnsAt_query_inl_bind]; exact ⟨v, by simp [hnf, mem_supportAnsAt_pure]⟩
                    refine ⟨hfv, ?_⟩
                    simp only [ramStepWithin, ramInstrPreCost, hIns, ht1₀, ↓reduceIte, ramStep, bind_assoc, pure_bind]
                    rw [mem_supportAnsAt_query_inl_bind]; exact ⟨v, by simp [hfv, ht1₀, mem_supportAnsAt_pure]⟩
                  have hIH_v : ∀ v : Fin (c₀.data.regs hi + 1),
                      let c' := { c with pc := c.pc + 1, data := c.data.set (emb8 d) v.val, time := c.time + 1 }
                      let c₀' := { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
                      ramRunHaltsAt W w p T Q S ansW memOK₁
                        (fun out snap => ∃ snap₀, post₀ out snap₀ ∧ memOK₀ snap₀.touched ∧ snap = snapFn out snap₀) f' c' ∧
                      ramCanonQueriesWhere W w qBufOK p T ansW f' c' ∧
                      ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
                        simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T f' c')) =
                      ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
                        simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')) := fun v =>
                    ih f' (by omega) (cfgLiftGenRel_set_emb8 hRel d v.val htchEq)
                      (hNext₀ _ (hStepRand v).2) (hCanNext₀ _ (hStepRand v).2)
                      (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next (hStepRand v).2 ho))
                  have hUnpack : ∀ st, st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) →
                      ∃ v : Fin (c₀.data.regs hi + 1), st = .next { c with pc := c.pc + 1, data := c.data.set (emb8 d) v.val, time := c.time + 1 } := by
                    intro st hst
                    simp only [ramStepWithin, ramInstrPreCost, hpc', ht1, ↓reduceIte, shiftLiftInstr8, ramStep,
                      bind_assoc, pure_bind, mem_supportAnsAt_query_inl_bind] at hst
                    obtain ⟨v, hv⟩ := hst
                    have hv' : v.val < c₀.data.regs hi + 1 := by rw [← hRegsLo hi]; exact v.isLt
                    have hfv := (hStepRand ⟨v.val, hv'⟩).1
                    simp only [hfv, ht1, ↓reduceIte, mem_supportAnsAt_pure] at hv; exact ⟨⟨v.val, hv'⟩, hv⟩
                  refine ⟨⟨by omega, hqEq ▸ hq₀, hCardC, hMemC, hQPreC, fun st hst => by obtain ⟨v, rfl⟩ := hUnpack st hst; exact (hIH_v v).1⟩,
                    ⟨by rw [hpc']; trivial, fun st hst => by obtain ⟨v, rfl⟩ := hUnpack st hst; exact (hIH_v v).2.1⟩, ?_⟩
                  rw [_root_.MainSecurity.ramRunWithin.eq_def, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only
                  simp only [ramStepWithin, ramInstrPreCost, hpc', hIns, ht1, ht1₀, ↓reduceIte,
                    shiftLiftInstr8, ramStep, bind_assoc, pure_bind, simulateQ_bind, map_bind]
                  have hBindCongr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
                      (k₁ : Fin (n₁ + 1) → OracleComp (unifSpec + specHonest W P) (Option (List Bool × RAMSnapshot (r + 8))))
                      (k₂ : Fin (n₂ + 1) → OracleComp (unifSpec + specHonest W P) (Option (List Bool × RAMSnapshot (r + 8)))),
                      (∀ v : Fin (n₂ + 1), k₁ ⟨v.val, hn ▸ v.isLt⟩ = k₂ v) →
                      (query (spec := unifSpec + specHonest W P) (.inl n₁) >>= k₁) =
                      (query (spec := unifSpec + specHonest W P) (.inl n₂) >>= k₂) := by
                    intro n₁ n₂ hn k₁ k₂ hk; subst hn; exact bind_congr hk
                  refine hBindCongr (hRegsLo hi) _ _ fun v => ?_
                  simp only [(hStepRand v).1, ht1, ht1₀, ↓reduceIte, simulateQ_pure, pure_bind]
                  exact (hIH_v v).2.2
              | query ptr len out outLen =>
                  have hPreTQ₀ : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by simpa [ramInstrPreCost] using hPreT₀
                  have hPreTQ : c.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T := by omega
                  have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                    by_contra hnf; exact hNotFault₀ (by simp [ramStepWithin, ramInstrPreCost, hIns, hPreTQ₀, ramStep, hnf, supportAnsAt])
                  cases hDec : BitCodec.decode (α := W.Domain)
                      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
                  | none => exact absurd (by simp [ramStepWithin, ramInstrPreCost, hIns, hPreTQ₀, ramStep, hfA, hDec, supportAnsAt]) hNotFault₀
                  | some qPair =>
                      rcases qPair with ⟨q0, rest⟩
                      have hAnsOK : ∀ ans : W.Range q0, ShortAnsAt W ansW q0 ans →
                          let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                          let ws := packBits w bits
                          let c₀' : RAMCfg r := { c₀ with
                            pc := c₀.pc + 1,
                            data := (⟨c₀.data.regs, writeWords c₀.data.mem (c₀.data.regs out) ws⟩ : RAMData r).set outLen bits.length,
                            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length, queries := c₀.queries + 1,
                            touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                              Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
                          Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length) ∧
                          c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧
                          RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                        intro ans hSh
                        let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                        let ws := packBits w bits
                        have hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length) := by
                          by_contra hnf; apply hNotFault₀
                          simp only [ramStepWithin, ramInstrPreCost, hIns, hPreTQ₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc]
                          rw [mem_supportAnsAt_query_inr_bind]; exact ⟨ans, hSh, by simp [bits, ws, hnf, mem_supportAnsAt_pure]⟩
                        have htB : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
                          by_contra hOver; apply hNotFault₀
                          simp only [ramStepWithin, ramInstrPreCost, hIns, hPreTQ₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc]
                          rw [mem_supportAnsAt_query_inr_bind]; exact ⟨ans, hSh, by simp [bits, ws, hfB, hOver, mem_supportAnsAt_pure]⟩
                        refine ⟨hfB.1, hfB.2, htB, ?_⟩
                        simp only [ramStepWithin, ramInstrPreCost, hIns, hPreTQ₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc]
                        rw [mem_supportAnsAt_query_inr_bind]
                        exact ⟨ans, hSh, by simp [bits, ws, hfB, htB, mem_supportAnsAt_pure, RAMData.set]⟩
                      have hInLo : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), lo x := by
                        unfold _root_.MainSecurity.ramQueryPreOK at hPre₀; rw [hIns] at hPre₀
                        exact fun x hx => hMemLo _ hPre₀.2.2 x (Finset.mem_union_right _ hx)
                      have hUnpQ := unpackWords_congr_pred hInLo hMemLo'
                      let mkC' (ans : W.Range q0) : RAMCfg (r + 8) :=
                        let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                        let ws := packBits w bits
                        RAMCfg.mk (c.pc + 1)
                          ⟨Function.update c.data.regs (emb8 outLen) bits.length, writeWords c.data.mem (c₀.data.regs out) ws⟩
                          (c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length) (c.queries + 1)
                          (c.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                            Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length))
                      have hIH_a : ∀ ans : W.Range q0, ShortAnsAt W ansW q0 ans →
                          let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                          let ws := packBits w bits
                          let c₀' : RAMCfg r := { c₀ with
                            pc := c₀.pc + 1,
                            data := (⟨c₀.data.regs, writeWords c₀.data.mem (c₀.data.regs out) ws⟩ : RAMData r).set outLen bits.length,
                            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length, queries := c₀.queries + 1,
                            touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                              Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
                          ramRunHaltsAt W w p T Q S ansW memOK₁
                            (fun out snap => ∃ snap₀, post₀ out snap₀ ∧ memOK₀ snap₀.touched ∧ snap = snapFn out snap₀) f' (mkC' ans) ∧
                          ramCanonQueriesWhere W w qBufOK p T ansW f' (mkC' ans) ∧
                          ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
                            simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T f' (mkC' ans))) =
                          ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
                            simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')) := by
                        intro ans hSh
                        let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                        let ws := packBits w bits
                        let c₀' : RAMCfg r := { c₀ with
                          pc := c₀.pc + 1,
                          data := (⟨c₀.data.regs, writeWords c₀.data.mem (c₀.data.regs out) ws⟩ : RAMData r).set outLen bits.length,
                          time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length, queries := c₀.queries + 1,
                          touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                            Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
                        have hMem₀ := (hAnsOK ans hSh).2.2.2
                        obtain ⟨hWLo, hWHi⟩ := writeWords_congr_pred
                          (fun x hx => hMemLo _ (ramRunHaltsAt_memOK (hNext₀ _ hMem₀)) x (Finset.mem_union_right _ hx)) hMemLo'
                        have hSubQ : CfgLiftGenRel lo off Δt hiRegs hiMem hiTch (mkC' ans) c₀' :=
                          ⟨by dsimp [mkC', c₀']; omega,
                           fun l => by
                             by_cases hl : l = outLen
                             · subst hl; simp [mkC', c₀', RAMData.set, bits]
                             · simp [mkC', c₀', RAMData.set, hl, RamGadgets.emb8_injective.ne hl, hRegsLo],
                           fun k hk => by dsimp [mkC']; rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega)]; exact hRegsHi k hk,
                           hWLo, fun x hx => (hWHi x hx).trans (hMemHi x hx),
                           by dsimp [mkC', c₀', ws, bits]; omega, by dsimp [mkC', c₀']; omega,
                           by dsimp [mkC', c₀']; rw [htchEq, Finset.union_right_comm c₀.touched hiTch, Finset.union_right_comm _ hiTch]⟩
                        exact ih f' (by omega) hSubQ (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                          (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))
                      have hUnpackQ : ∀ st, st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) →
                          ∃ ans : W.Range q0, ShortAnsAt W ansW q0 ans ∧ st = .next (mkC' ans) := by
                        intro st hst
                        simp only [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, hRegsLo ptr, hRegsLo len,
                          hRegsLo out, hPreTQ, ↓reduceIte, ramStep, hfA, hUnpQ, hDec, bind_assoc,
                          mem_supportAnsAt_query_inr_bind] at hst
                        obtain ⟨ans, hSh, hst⟩ := hst
                        obtain ⟨hf1, hf2, htB, _⟩ := hAnsOK ans hSh
                        simp only [hf1, hf2, and_self, show c.time + 1 + wordsFor w (c₀.data.regs len) +
                          (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T by omega,
                          ↓reduceIte, pure_bind, mem_supportAnsAt_pure] at hst
                        exact ⟨ans, hSh, hst⟩
                      refine ⟨⟨by omega, hqEq ▸ hq₀, hCardC, hMemC, hQPreC, fun st hst => by obtain ⟨ans, hSh, rfl⟩ := hUnpackQ st hst; exact (hIH_a ans hSh).1⟩,
                        ⟨by rw [hpc']; dsimp only [shiftLiftInstr8]; intro _; rw [hRegsLo ptr, hRegsLo len, hUnpQ]; rw [hIns] at hCan₀; exact hCan₀ (by omega),
                         fun st hst => by obtain ⟨ans, hSh, rfl⟩ := hUnpackQ st hst; exact (hIH_a ans hSh).2.1⟩, ?_⟩
                      rw [_root_.MainSecurity.ramRunWithin.eq_def, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only
                      simp only [ramStepWithin, ramInstrPreCost, hpc', hIns, shiftLiftInstr8,
                        hRegsLo ptr, hRegsLo len, hRegsLo out, hPreTQ, hPreTQ₀, ↓reduceIte, ramStep,
                        hfA, hUnpQ, hDec, bind_assoc, simulateQ_bind]
                      have hQEq : simulateQ (restrictHonest (spec := W) P) (query (spec := unifSpec + W) (.inr q0)) =
                          restrictHonest (spec := W) P (.inr q0) := by simp [OracleSpec.query]
                      rw [hQEq]; simp only [restrictHonest, bind_map_left, map_bind]
                      congr 1; funext ⟨ans, hPans⟩
                      have hSh := hP q0 ans hPans
                      obtain ⟨hf1, hf2, htB, _⟩ := hAnsOK ans hSh
                      simp only [hf1, hf2, and_self, htB, show c.time + 1 + wordsFor w (c₀.data.regs len) +
                        (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T by omega,
                        ↓reduceIte, simulateQ_pure, pure_bind]
                      simpa only [mkC', RAMData.set] using (hIH_a ans hSh).2.2
              | «macro» _ _ _ _ _ => exact absurd (by simp [ramStepWithin, hIns, ramStep, RAMMacros.none, supportAnsAt]) hNotFault₀

/-- Direct `shiftLift8` halt instantiation shared by `evalRAMPhase_shiftLift8_restrictHonest`
and `ramRun_shiftLift8_lt`. -/
private theorem ramRun_shiftLift8_direct {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    {lo : ℕ → Prop} {memOK₀ memOK₁ : Finset ℕ → Prop}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop} (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hMemLo : ∀ t₀, memOK₀ t₀ → ∀ a ∈ t₀, lo a)
    (hBS : ∀ t₀ : Finset ℕ, t₀.card ≤ S → memOK₀ t₀ → (t₀ ∪ hiTch).card ≤ S ∧ memOK₁ (t₀ ∪ hiTch))
    (snapFn : RAMSnapshot r → RAMSnapshot (r + 8))
    (hSnapFn : ∀ (cH : RAMCfg (r + 8)) (c₀H : RAMCfg r) (tOut : Finset ℕ),
      CfgLiftGenRel lo off Δt hiRegs hiMem hiTch cH c₀H →
      (⟨cH.data, cH.touched ∪ tOut⟩ : RAMSnapshot (r + 8)) = snapFn ⟨c₀H.data, c₀H.touched ∪ tOut⟩)
    {post₀ : List Bool → RAMSnapshot r → Prop} {qBufOK : ℕ → List Bool → Prop}
    {fuel fuel' : ℕ} (hle : fuel ≤ fuel') {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hRel : CfgLiftGenRel lo off Δt hiRegs hiMem hiTch c c₀)
    (hH : ramRunHaltsAt W w p₀ T₀ Q S ansW memOK₀ post₀ fuel c₀)
    (hCan : ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀) :
    ramRunHaltsAt W w p T Q S ansW memOK₁
      (fun out snap => ∃ snap₀, post₀ out snap₀ ∧ memOK₀ snap₀.touched ∧ snap = snapFn snap₀) fuel' c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
    ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
      simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
    ((fun o => o.map fun (out, c₀') => (out, snapFn ⟨c₀'.data, c₀'.touched⟩)) <$>
      simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) := by
  refine ramRun_shiftLift8_gen (epFuel := 0) (haltPc := fun _ => True)
    (fun k ins hIns _ => by rw [hSlice k, hIns]; rfl) hT hP hMemLo hBS (fun _ => snapFn) ?_
    fuel fuel' (by omega) hRel hH hCan (fun _ _ _ => trivial)
  intro fuelH cH c₀H ptr len hFuelH hRelH hInsH _ hqH hfA htH₀ hs₀ hm₀ hsEnd hmEnd hPost₀
  have ⟨hpcH, hRegsLo, _, hMemLo', _, htimeH, hqEq, htchEq⟩ := hRelH
  have hpc' : p[cH.pc]? = some (.halt (emb8 ptr) (emb8 len)) := by rw [hpcH, hSlice c₀H.pc, hInsH]; rfl
  have htH : cH.time + 1 + wordsFor w (c₀H.data.regs len) ≤ T := by omega
  set tOut := Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len))
  set cEnd := { cH with time := cH.time + 1 + wordsFor w (c₀H.data.regs len), touched := cH.touched ∪ tOut }
  have hOutLo : ∀ x ∈ tOut, lo x := fun x hx => hMemLo _ hmEnd x (Finset.mem_union_right _ hx)
  have hStepC : ramStepWithin (spec := W) w RAMMacros.none T p cH =
      pure (.halt (unpackWords w c₀H.data.mem (c₀H.data.regs ptr) (c₀H.data.regs len)) cEnd) := by
    simp [ramStepWithin, ramInstrPreCost, hpc', ramStep, hRegsLo ptr, hRegsLo len, hfA, htH,
      show cH.time + (1 + wordsFor w (c₀H.data.regs len)) ≤ T by omega,
      unpackWords_congr_pred hOutLo hMemLo', cEnd, tOut]
  have hTchEnd : cEnd.touched = (c₀H.touched ∪ tOut) ∪ hiTch := by
    dsimp [cEnd]; rw [htchEq]; ext x; simp only [Finset.mem_union]; tauto
  have hSnapEq : (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) = snapFn ⟨c₀H.data, c₀H.touched ∪ tOut⟩ :=
    hSnapFn cH c₀H tOut hRelH
  have hBS0 := hBS c₀H.touched hs₀ hm₀; have hBSEnd := hBS _ hsEnd hmEnd
  obtain ⟨fR, rfl⟩ : ∃ fR, fuelH = fR + 1 := ⟨fuelH - 1, by omega⟩
  refine ⟨⟨by omega, hqEq ▸ hqH, htchEq ▸ hBS0.1, htchEq ▸ hBS0.2,
    by unfold _root_.MainSecurity.ramQueryPreOK; rw [hpc']; trivial, fun st hst => by
      rw [hStepC, mem_supportAnsAt_pure] at hst; subst hst
      exact ⟨by dsimp [cEnd]; omega, hqEq ▸ hqH, hTchEnd ▸ hBSEnd.1, hTchEnd ▸ hBSEnd.2, ⟨_, hPost₀, hmEnd, hSnapEq⟩⟩⟩,
    ⟨by rw [hpc']; trivial, fun st hst => by rw [hStepC, mem_supportAnsAt_pure] at hst; subst hst; trivial⟩,
    cEnd, hSnapEq, by rw [_root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStepC, pure_bind]⟩

/-- Exact `evalRAMPhase` transfer across a pure prologue `PureExec` followed by `shiftLift8`. -/
theorem evalRAMPhase_shiftLift8_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c₀)
    (hLoad₁ : _root_.MainSecurity.ramLoad w (proj8 snap) bs = some c₁)
    (hProl : PureExec w T S memOK p steps c₀ c)
    (hRel : CfgLiftRel off steps c c₁)
    (hHalt : ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post T₀ c₁) :
    simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun (out, s₀) => (out, unproj8 c.data.regs s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) bs) := by
  refine evalRAMPhase_of_ramRunWithin_restrictHonest_gen hP hLoad hLoad₁ (by omega) hProl hHalt
    (fun _ s₀ => unproj8 c.data.regs s₀) ?_
  have hRelG : CfgLiftGenRel (fun _ => True) off steps c.data.regs (fun _ => 0) ∅ c c₁ :=
    ⟨hRel.1, fun j => by rw [← hRel.2.1]; rfl, fun _ _ => rfl,
     fun a _ => by rw [← hRel.2.1]; rfl, fun _ h => False.elim (h trivial),
     hRel.2.2.1, hRel.2.2.2.1, by simpa using hRel.2.2.2.2⟩
  exact (ramRun_shiftLift8_direct (lo := fun _ => True) (memOK₀ := memOK) (memOK₁ := memOK)
    (hiRegs := c.data.regs) (hiMem := fun _ => 0) (hiTch := ∅) hSlice hT hP
    (fun _ _ _ _ => trivial) (fun t₀ hc hm => by simpa using ⟨hc, hm⟩) (unproj8 c.data.regs)
    (fun cH c₀H tOut hRG => by
      obtain ⟨_, hRLo, hRHi, hMLo, _, _, _, hTch⟩ := hRG
      simp only [Finset.union_empty] at hTch
      cases hD : cH.data with
      | mk regs mem =>
          have hr : regs = cH.data.regs := by rw [hD]
          have hm : mem = cH.data.mem := by rw [hD]
          unfold unproj8 unproj8Data
          refine congrArg₂ RAMSnapshot.mk (congrArg₂ RAMData.mk ?_ (funext fun a => hm ▸ hMLo a trivial)) (by rw [hTch])
          funext j; split_ifs with hj
          · exact (congrArg regs (Fin.ext rfl : j = emb8 ⟨j.val, hj⟩)).trans (hr ▸ hRLo ⟨j.val, hj⟩)
          · exact hr ▸ hRHi j (Nat.le_of_not_lt hj))
    (by omega) hRelG hHalt (ramCanonQueriesWhere_true T₀ c₁)).2.2

/-- Direct `liftRegs8` (`shiftLift8 0`) transfer under `CfgLiftLtRel B` (for `initP` and `finishP`). -/
theorem ramRun_shiftLift8_lt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B off Δt T₀ T Q S S_hi : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (_hw0 : 0 < w)
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    (_hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hBS : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < B) → (t₀ ∪ hiTch).card ≤ S ∧ ∀ a ∈ t₀ ∪ hiTch, a < S_hi)
    {post₀ : List Bool → RAMSnapshot r → Prop} {qBufOK : ℕ → List Bool → Prop}
    {fuel fuel' : ℕ} (hle : fuel ≤ fuel') {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hRel : CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀)
    (hH : ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ fuel c₀)
    (hCan : ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀) :
    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < S_hi)
      (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
        (∀ a ∈ snap₀.touched, a < B) ∧ snap = unproj8Lt B hiRegs hiMem hiTch snap₀) fuel' c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
    ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
      simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
    ((fun o => o.map fun (out, c₀') => (out, unproj8Lt B hiRegs hiMem hiTch ⟨c₀'.data, c₀'.touched⟩)) <$>
      simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) :=
  ramRun_shiftLift8_direct (lo := (· < B)) (memOK₀ := fun t => ∀ a ∈ t, a < B) (memOK₁ := fun t => ∀ a ∈ t, a < S_hi)
    hSlice hT hP (fun _ hm => hm) (fun t₀ _ hm => hBS t₀ hm) (unproj8Lt B hiRegs hiMem hiTch)
    (fun cH c₀H tOut hRG => by
      obtain ⟨_, hRLo, hRHi, hMLo, hMHi, _, _, hTch⟩ := hRG
      have hTchEnd : cH.touched ∪ tOut = (c₀H.touched ∪ tOut) ∪ hiTch := by
        rw [hTch]; ext x; simp only [Finset.mem_union]; tauto
      unfold unproj8Lt; refine congrArg₂ RAMSnapshot.mk ?_ hTchEnd
      cases hD : cH.data with
      | mk regs mem =>
          have hr : regs = cH.data.regs := by rw [hD]
          have hm : mem = cH.data.mem := by rw [hD]
          refine congrArg₂ RAMData.mk (funext fun j => ?_) (funext fun a => ?_)
          · split_ifs with hj
            · exact (congrArg regs (Fin.ext rfl : j = emb8 ⟨j.val, hj⟩)).trans (hr ▸ hRLo ⟨j.val, hj⟩)
            · exact hr ▸ hRHi j (Nat.le_of_not_lt hj)
          · split_ifs with ha
            · exact hm ▸ hMLo a ha
            · exact hm ▸ hMHi a ha)
    hle (cfgLiftGenRel_of_lt hRel) hH hCan

/-- Transfer across `pre ++ shiftLift8 off p₀.dropLast ++ corrEpilogueCode ...` (for `handleP`)! -/
theorem ramRun_dropLast_epilogue_lt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B qStart off Δt T₀ T Q S : ℕ} {ptr len : Fin r}
    {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hw0 : 0 < w) (hFit1 : Fits w 1) (hFitCorrEnd : Fits w (B + qStart)) (hS : B + qStart ≤ S)
    (hLast : 0 < p₀.length ∧ p₀[p₀.length - 1]? = some (.halt ptr len))
    (hSliceBody : ∀ k < p₀.length - 1, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hSliceEp : ∀ j < 12, p[(p₀.length - 1 + off) + j]? =
      (corrEpilogueCode qStart B (p₀.length - 1 + off) ptr len)[j]?)
    (hT : T₀ + Δt + 11 ≤ T) {ansW : W.Domain → ℕ}
    (_hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hHiTch : ∀ a ∈ hiTch, B ≤ a ∧ a < B + qStart)
    {post₀ : List Bool → RAMSnapshot r → Prop}
    (hNonEmpty : hiRegs s7 < qStart → ∀ out snap₀, post₀ out snap₀ → 0 < out.length)
    {qBufOK : ℕ → List Bool → Prop}
    {fuel fuel' : ℕ} (hle : fuel + 11 ≤ fuel') {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hRel : CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀)
    (hH : ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ fuel c₀)
    (hCan : ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀)
    (hHaltLast : ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := W) ansW
      (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀) → c_end.pc = p₀.length - 1) :
    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B + qStart)
      (fun out snap => ∃ snap₀, post₀ out snap₀ ∧ (∀ a ∈ snap₀.touched, a < B) ∧
        snap = corrEpilogueSnap B qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀) fuel' c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
    ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
      simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
    ((fun o => o.map fun (out, c₀') => (out, corrEpilogueSnap B qStart (hiRegs s7) hiRegs hiMem hiTch out ⟨c₀'.data, c₀'.touched⟩)) <$>
      simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) := by
  have hBS : ∀ t₀ : Finset ℕ, t₀.card ≤ S → (∀ a ∈ t₀, a < B) →
      (t₀ ∪ hiTch).card ≤ S ∧ ∀ a ∈ t₀ ∪ hiTch, a < B + qStart := fun t₀ _ ht₀ => by
    have hAll : ∀ a ∈ t₀ ∪ hiTch, a < B + qStart := fun a ha => by
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · have := ht₀ a ha; omega
      · exact (hHiTch a ha).2
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx)) (by rw [Finset.card_range]; exact hS), hAll⟩
  have hSliceNonHalt : ∀ k ins, p₀[k]? = some ins → (∀ p' l', ins ≠ .halt p' l') →
      p[k + off]? = some (shiftLiftInstr8 off ins) := by
    intro k ins hIns hNH
    have hkLt : k < p₀.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hIns; cases hIns
    have hkNe : k ≠ p₀.length - 1 := fun heq => by
      subst heq; rw [hLast.2] at hIns; cases hIns; exact hNH ptr len rfl
    rw [hSliceBody k (by omega), hIns]; rfl
  refine ramRun_shiftLift8_gen (lo := (· < B)) (memOK₀ := fun t => ∀ a ∈ t, a < B)
    (memOK₁ := fun t => ∀ a ∈ t, a < B + qStart) (epFuel := 11) (haltPc := fun pc => pc = p₀.length - 1)
    hSliceNonHalt (by omega) hP (fun _ hm => hm) hBS
    (corrEpilogueSnap B qStart (hiRegs s7) hiRegs hiMem hiTch) ?_ fuel fuel' hle
    (cfgLiftGenRel_of_lt hRel) hH hCan hHaltLast
  intro fuelH cH c₀H ptr' len' hFuelH hRelH hInsH hPcEq hqH hfA htH₀ _ hm₀ _ hmEnd hPost₀
  obtain ⟨hpcH, hRegsLo, hRegsHi, hMemLo, hMemHi, htimeH, hqEq, htchEq⟩ := cfgLiftLtRel_of_gen hRelH
  obtain ⟨rfl, rfl⟩ : ptr = ptr' ∧ len = len' := by rw [hPcEq, hLast.2] at hInsH; cases hInsH; exact ⟨rfl, rfl⟩
  have hNE_len : hiRegs s7 < qStart → 0 < c₀H.data.regs len := fun hlt => by
    have hPos := hNonEmpty hlt _ _ hPost₀; rwa [unpackWords_length hw0] at hPos
  have hOutLtB : ∀ a ∈ Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len)), a < B :=
    fun a ha => hmEnd a (Finset.mem_union_right _ ha)
  exact corrEpilogueCode_exec (W := W) (ansW := ansW) (qBufOK := qBufOK) p hSliceEp hw0
    hFit1 hFitCorrEnd hS hHiTch cH c₀H (by rw [hpcH, hPcEq]) hRegsLo hRegsHi hMemLo hMemHi
    htchEq hm₀ (hqEq ▸ hqH) hfA hOutLtB hNE_len (by omega) hFuelH ⟨_, hPost₀, hmEnd, rfl⟩

/-- `evalRAMPhase` transfer from `ramRunWithin` equality + `ramRunHaltsAt` (works for BOTH
`liftRegs8` and `pre ++ shiftLift8 off p₀.dropLast ++ corrEpilogueCode`!). -/
theorem evalRAMPhase_of_ramRunWithin_lt_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B T₀ T Q S steps : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post₀ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c₀)
    (hLoad₁ : _root_.MainSecurity.ramLoad w (proj8Lt B snap) bs = some c₁)
    (hStepsLe : steps ≤ T) (hProl : PureExec w T S memOK p steps c₀ c)
    (hHalt : ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ T₀ c₁)
    (snapFn : List Bool → RAMSnapshot r → RAMSnapshot (r + 8))
    (hRunEq :
      ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
        simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c)) =
      ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
        simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁))) :
    simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun (out, s₀) => (out, snapFn out s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8Lt B snap) bs) :=
  evalRAMPhase_of_ramRunWithin_restrictHonest_gen hP hLoad hLoad₁ hStepsLe hProl hHalt snapFn hRunEq

end FsGuardExec

end Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
