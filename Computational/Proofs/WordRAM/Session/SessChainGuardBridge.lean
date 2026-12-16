/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, Step1Spec, Step2Spec, Coin1Spec, Coin2Spec appear in public bridge theorems
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import CompGuardBudget, abortOnceCost, sessPrimAllCapBudget appear in public bridge theorems
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import ProofLib.Solvers

/-!
# Session Chain Target-Guard Bridge (`SessChainGuardBridge`)

**Not trusted.** Upstream helper wiring `SessPrimCapTargetGuard` into `BankedSessionChain`:
1. Order-preserving register compression (`compressRAMProgram`, `compressAdvProg_spec`, §1).
2. Downward `bPrim` antitonicity on `SessionRedsPhaseSpecs` (§2).
3. Ambient class-0 word-count propagation (`AmbPrimWords` → `CompGuardBudget`, §3).
4. Universal guard fit & time-slack closer (`chainGuard_fits_and_slack_le`, §4).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E.Abstract (ratchetCostBudgetA ratchetFsAdapterBudgetA sessionCostSum
  sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH)
open CryptoVerification.E2E.RAM (SessionRAMReds)
open MainSecurity (BitCodec Fits OracleRAMTransducer OracleRangeCodec RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum evalOracleRAM evalRAMPhase linkOverhead natFieldBits natToBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC liftGameToPrim)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  PhaseQSpec SplitQWithin StagePhaseQBound Step1Spec Step2Spec ambEval1 ambEval2Shared
  ambHandleLoop ambPostCont ambStage1LoopShared ambStage2Cont primCallWords
  shortAnsAt_of_pair_encode_append support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQBound
  CoinPhaseQSpec CoinQWithin CoinTopEnv ambCoinEval1 ambCoinEval2 ambCoinEval2Cont
  ambCoinHandleLoop ambCoinStage1Loop capInrChal ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode clsPredOne clsPredTwoSum
  wordsFor_mono)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessCoin1Spec SessCoin2Spec SessionRedsPhaseSpecs)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget
  sessPrimAllCapBudget_le_allCap)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (CompGuardBudget abortOnceCost
  compGuardBudget_mono guardStepCost wordsFor_le_div64_add_two)

namespace Computational.Proofs.WordRAM.Session.SessChainGuardBridge

/-! ## §1. Order-Preserving Register Compression (`compressRAMProgram`) -/

section RegisterCompression

private theorem natToBits_length_mono :
    ∀ {m n : ℕ}, m ≤ n → (natToBits m).length ≤ (natToBits n).length
  | 0, _, _ => by simp [natToBits]
  | _ + 1, 0, h => by omega
  | _ + 1, _ + 1, h => by
      simp only [natToBits, List.length_cons]
      exact Nat.add_le_add_right (natToBits_length_mono (Nat.div_le_div_right h)) 1

theorem natFieldBits_mono {m n : ℕ} (h : m ≤ n) : natFieldBits m ≤ natFieldBits n := by
  unfold natFieldBits; have := natToBits_length_mono h; bound_solve

/-- Registers referenced by a single `RAMInstr r` (at most `4`). -/
@[expose] def instrRegs {r : ℕ} : RAMInstr r → List (Fin r)
  | .const d _ => [d] | .copy d s => [d, s] | .bin _ d i j => [d, i, j]
  | .load d a => [d, a] | .store a s => [a, s] | .jump _ => []
  | .branch (.eq i j) _ | .branch (.lt i j) _ => [i, j] | .rand d s => [d, s]
  | .query p l o n | .macro _ p l o n => [p, l, o, n] | .halt p l => [p, l]

/-- Strictly sorted list of distinct registers appearing in `p`. -/
@[expose] def usedRegList {r : ℕ} (p : RAMProgram r) : List (Fin r) :=
  ((p.flatMap instrRegs).toFinset).sort (· ≤ ·)

/-- Compressed register count of `p`. -/
abbrev compressedRegs {r : ℕ} (p : RAMProgram r) : ℕ :=
  (usedRegList p).length

section RegOps
variable {r : ℕ}

private theorem flatMap_instrRegs_length_le :
    ∀ (p : RAMProgram r), (p.flatMap instrRegs).length ≤ 4 * p.length
  | [] => by simp
  | i :: tl => by
      have hi : (instrRegs i).length ≤ 4 := by
        cases i with | branch c _ => cases c <;> simp [instrRegs] | _ => simp [instrRegs]
      have htl := flatMap_instrRegs_length_le tl
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; bound_solve

private theorem length_le_ramInstrBits_sum' :
    ∀ (p : RAMProgram r), p.length ≤ (p.map ramInstrBits).sum
  | [] => by simp
  | i :: tl => by
      have hi : 1 ≤ ramInstrBits i := by
        cases i with
        | branch c _ => cases c <;> (dsimp only [ramInstrBits]; omega)
        | _ => dsimp only [ramInstrBits]; omega
      have htl := length_le_ramInstrBits_sum' tl
      simp only [List.length_cons, List.map_cons, List.sum_cons]; bound_solve

private theorem pairwise_lt_of_le_of_nodup {α : Type} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => .nil
  | _ :: _, hle, hnd => by
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hle; obtain ⟨h3, h4⟩ := List.nodup_cons.1 hnd
      exact List.pairwise_cons.2
        ⟨fun _ hx => lt_of_le_of_ne (h1 _ hx) fun heq => h3 (heq ▸ hx),
         pairwise_lt_of_le_of_nodup h2 h4⟩

private theorem mem_usedRegList {p : RAMProgram r} {instr : RAMInstr r} {rg : Fin r}
    (hi : instr ∈ p) (hrg : rg ∈ instrRegs instr) : rg ∈ usedRegList p := by
  unfold usedRegList; rw [Finset.mem_sort, List.mem_toFinset, List.mem_flatMap]
  exact ⟨instr, hi, hrg⟩

theorem compressedRegs_le_four_mul (p : RAMProgram r) : compressedRegs p ≤ 4 * p.length := by
  unfold compressedRegs usedRegList; rw [Finset.length_sort]
  exact le_trans (List.toFinset_card_le _) (flatMap_instrRegs_length_le p)

private theorem pairwise_lt_val_ge :
    ∀ {l : List (Fin r)} (lb : ℕ),
      (∀ x ∈ l, lb ≤ x.val) → l.Pairwise (· < ·) →
      ∀ (i : Fin l.length), lb + i.val ≤ (l[i.val]).val
  | [], _, _, _, i => Fin.elim0 i
  | hd :: _, lb, hLb, _, ⟨0, _⟩ => by simpa using hLb hd List.mem_cons_self
  | hd :: tl, lb, hLb, hPw, ⟨j + 1, hj⟩ => by
      obtain ⟨hHdLt, hTlPw⟩ := List.pairwise_cons.1 hPw
      have hRec := pairwise_lt_val_ge (lb + 1)
        (fun x hx => by have := hLb hd List.mem_cons_self; have : hd.val < x.val := hHdLt x hx; omega)
        hTlPw ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      dsimp only at hRec ⊢; rw [List.getElem_cons_succ]; bound_solve

private def idxIn (us : List (Fin r)) (rg : Fin r) (h : rg ∈ us) : Fin us.length :=
  ⟨us.idxOf rg, List.idxOf_lt_length_of_mem h⟩

private theorem idxIn_val_le {us : List (Fin r)} (hpw : us.Pairwise (· < ·))
    (rg : Fin r) (h : rg ∈ us) : (idxIn us rg h).val ≤ rg.val := by
  have h0 := pairwise_lt_val_ge 0 (fun _ _ => Nat.zero_le _) hpw (idxIn us rg h)
  have hEq := List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  rw [Nat.zero_add] at h0; exact h0.trans (le_of_eq (congrArg Fin.val hEq))

private def compressInstr (us : List (Fin r)) (instr : RAMInstr r)
    (h : ∀ rg ∈ instrRegs instr, rg ∈ us) : RAMInstr us.length :=
  let ix rg hrg := idxIn us rg (h rg hrg)
  match instr, ix with
  | .const d v, ix => .const (ix d (by simp [instrRegs])) v
  | .copy d s, ix => .copy (ix d (by simp [instrRegs])) (ix s (by simp [instrRegs]))
  | .bin f d i j, ix =>
      .bin f (ix d (by simp [instrRegs])) (ix i (by simp [instrRegs])) (ix j (by simp [instrRegs]))
  | .load d a, ix => .load (ix d (by simp [instrRegs])) (ix a (by simp [instrRegs]))
  | .store a s, ix => .store (ix a (by simp [instrRegs])) (ix s (by simp [instrRegs]))
  | .jump t, _ => .jump t
  | .branch (.eq i j) t, ix =>
      .branch (.eq (ix i (by simp [instrRegs])) (ix j (by simp [instrRegs]))) t
  | .branch (.lt i j) t, ix =>
      .branch (.lt (ix i (by simp [instrRegs])) (ix j (by simp [instrRegs]))) t
  | .rand d s, ix => .rand (ix d (by simp [instrRegs])) (ix s (by simp [instrRegs]))
  | .query p l o n, ix =>
      .query (ix p (by simp [instrRegs])) (ix l (by simp [instrRegs]))
        (ix o (by simp [instrRegs])) (ix n (by simp [instrRegs]))
  | .macro id p l o n, ix =>
      .macro id (ix p (by simp [instrRegs])) (ix l (by simp [instrRegs]))
        (ix o (by simp [instrRegs])) (ix n (by simp [instrRegs]))
  | .halt p l, ix => .halt (ix p (by simp [instrRegs])) (ix l (by simp [instrRegs]))

private theorem ramInstrBits_compressInstr_le {us : List (Fin r)} (hpw : us.Pairwise (· < ·))
    (instr : RAMInstr r) (h : ∀ rg ∈ instrRegs instr, rg ∈ us) :
    ramInstrBits (compressInstr us instr h) ≤ ramInstrBits instr := by
  have hb (rg : Fin r) (hrg : rg ∈ instrRegs instr := by simp [instrRegs]) :
      natFieldBits (idxIn us rg (h rg hrg)).val ≤ natFieldBits rg.val :=
    natFieldBits_mono (idxIn_val_le hpw rg (h rg hrg))
  cases instr with
  | jump _ => exact le_rfl
  | const d _ => dsimp only [compressInstr, ramInstrBits]; have := hb d; bound_solve
  | bin _ d i j =>
      dsimp only [compressInstr, ramInstrBits]; have := hb d; have := hb i; have := hb j; bound_solve
  | branch c _ => cases c with
      | eq i j | lt i j =>
          dsimp only [compressInstr, ramInstrBits]; have := hb i; have := hb j; bound_solve
  | query p l o n | «macro» _ p l o n =>
      dsimp only [compressInstr, ramInstrBits]
      have := hb p; have := hb l; have := hb o; have := hb n; bound_solve
  | copy a b | load a b | store a b | rand a b | halt a b =>
      dsimp only [compressInstr, ramInstrBits]; have := hb a; have := hb b; bound_solve

private def compressProgAux (us : List (Fin r)) :
    (q : RAMProgram r) → (∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) → RAMProgram us.length
  | [], _ => []
  | instr :: tl, h =>
      compressInstr us instr (h instr List.mem_cons_self) ::
        compressProgAux us tl (fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem compressProgAux_length (us : List (Fin r)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us),
      (compressProgAux us q h).length = q.length
  | [], _ => rfl
  | _ :: tl, _ => congrArg Nat.succ (compressProgAux_length us tl _)

private theorem compressProgAux_bits_sum_le {us : List (Fin r)} (hpw : us.Pairwise (· < ·)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us),
      ((compressProgAux us q h).map ramInstrBits).sum ≤ (q.map ramInstrBits).sum
  | [], _ => le_rfl
  | instr :: tl, h =>
      Nat.add_le_add (ramInstrBits_compressInstr_le hpw instr (h instr List.mem_cons_self))
        (compressProgAux_bits_sum_le hpw tl _)

private theorem getElem?_compressProgAux (us : List (Fin r)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) (pc : ℕ),
      (pc ≥ q.length ∧ (compressProgAux us q h)[pc]? = none ∧ q[pc]? = none) ∨
      ∃ (instr : RAMInstr r) (hi : ∀ rg ∈ instrRegs instr, rg ∈ us),
        (compressProgAux us q h)[pc]? = some (compressInstr us instr hi) ∧ q[pc]? = some instr
  | [], _, pc => Or.inl ⟨Nat.zero_le pc, rfl, rfl⟩
  | instr :: _, h, 0 => Or.inr ⟨instr, h instr List.mem_cons_self, rfl, rfl⟩
  | _ :: tl, h, pc + 1 =>
      (getElem?_compressProgAux us tl (fun i hi => h i (List.mem_cons_of_mem _ hi)) pc).imp_left
        fun ⟨hge, h1, h2⟩ => ⟨Nat.succ_le_succ hge, h1, h2⟩

/-- Order-preserving register-compressed copy of `p : RAMProgram r`. -/
def compressRAMProgram (p : RAMProgram r) : RAMProgram (compressedRegs p) :=
  compressProgAux (usedRegList p) p (fun _ hi _ hrg => mem_usedRegList hi hrg)

private theorem compressRAMProgram_bits_le (p : RAMProgram r) :
    ramProgramBits (compressRAMProgram p) ≤ ramProgramBits p := by
  have hLeR : compressedRegs p ≤ r := by
    unfold compressedRegs usedRegList; rw [Finset.length_sort]
    exact le_trans (Finset.card_le_univ _) (by simp)
  unfold ramProgramBits compressRAMProgram; rw [compressProgAux_length]
  exact Nat.add_le_add (Nat.add_le_add_right (natFieldBits_mono hLeR) _)
    (compressProgAux_bits_sum_le
      (pairwise_lt_of_le_of_nodup (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)) p _)

private def expandRegs (us : List (Fin r)) (regs₁ : Fin us.length → ℕ) (rg : Fin r) : ℕ :=
  if h : rg ∈ us then regs₁ (idxIn us rg h) else 0

private def expandCfg (us : List (Fin r)) (c₁ : RAMCfg us.length) : RAMCfg r :=
  { pc := c₁.pc, data := ⟨expandRegs us c₁.data.regs, c₁.data.mem⟩,
    time := c₁.time, queries := c₁.queries, touched := c₁.touched }

private def expandStep (us : List (Fin r)) : RAMStep us.length → RAMStep r
  | .next c₁ => .next (expandCfg us c₁)
  | .halt out c₁ => .halt out (expandCfg us c₁)
  | .fault => .fault

private theorem expandRegs_update {us : List (Fin r)} (regs₁ : Fin us.length → ℕ)
    (d : Fin r) (hd : d ∈ us) (v : ℕ) :
    expandRegs us (Function.update regs₁ (idxIn us d hd) v) =
      Function.update (expandRegs us regs₁) d v := by
  funext rg; by_cases hEq : rg = d
  · subst hEq; simp [expandRegs, hd]
  · rw [Function.update_of_ne hEq]; by_cases hMem : rg ∈ us
    · have hNe : idxIn us rg hMem ≠ idxIn us d hd := fun hIdx => hEq <| by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hMem)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hd)
        have hV : us.idxOf rg = us.idxOf d := congrArg Fin.val hIdx
        exact h1.symm.trans ((by simp only [hV] :
          us[us.idxOf rg]'(List.idxOf_lt_length_of_mem hMem) =
          us[us.idxOf d]'(List.idxOf_lt_length_of_mem hd)).trans h2)
      simp [expandRegs, hMem, Function.update_of_ne hNe]
    · simp [expandRegs, hMem]

private theorem expandRegs_zero (us : List (Fin r)) :
    expandRegs us (fun _ => 0) = (fun _ : Fin r => 0) := by
  funext _; unfold expandRegs; split_ifs <;> rfl

private theorem expandRegs_at_mem (us : List (Fin r)) (regs₁ : Fin us.length → ℕ)
    (rg : Fin r) (h : rg ∈ us) : expandRegs us regs₁ rg = regs₁ (idxIn us rg h) := by
  unfold expandRegs; simp [h]

end RegOps

section CompressSem
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem ramStepWithin_compress {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r)
    (c₁ : RAMCfg (compressedRegs p)) :
    expandStep (usedRegList p) <$>
        ramStepWithin (spec := spec) w RAMMacros.none maxTime (compressRAMProgram p) c₁ =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p (expandCfg (usedRegList p) c₁) := by
  let us := usedRegList p
  unfold ramStepWithin compressRAMProgram; have hpcEq : (expandCfg us c₁).pc = c₁.pc := rfl
  rw [hpcEq]
  rcases getElem?_compressProgAux us p _ c₁.pc with ⟨_, hn1, hn2⟩ | ⟨instr, hi, hs1, hs2⟩
  · rw [hn1, hn2]; simp [expandStep]
  · rw [hs1, hs2]
    have hAt (rg : Fin r) (hrg : rg ∈ instrRegs instr := by simp [instrRegs]) :
        expandRegs us c₁.data.regs rg = c₁.data.regs (idxIn us rg (hi rg hrg)) := by
      unfold expandRegs; simp [hi rg hrg]
    have hUp (d : Fin r) (hd : d ∈ instrRegs instr := by simp [instrRegs]) (v : ℕ) :
        expandRegs us (Function.update c₁.data.regs (idxIn us d (hi d hd)) v) =
          Function.update (expandRegs us c₁.data.regs) d v :=
      expandRegs_update c₁.data.regs d (hi d hd) v
    have hPreEq : ramInstrPreCost w RAMMacros.none (compressInstr us instr hi) c₁.data.regs =
        ramInstrPreCost w RAMMacros.none instr (expandCfg us c₁).data.regs := by
      cases instr with
      | query _ len _ _ | «macro» _ _ len _ _ | halt _ len =>
          dsimp only [compressInstr, ramInstrPreCost, expandCfg]; rw [hAt len]
      | branch c _ => cases c <;> rfl
      | _ => rfl
    change (expandStep us <$> if c₁.time + _ ≤ maxTime then _ else _) =
      (if c₁.time + _ ≤ maxTime then _ else _)
    rw [← hPreEq]
    by_cases hPre : c₁.time + ramInstrPreCost w RAMMacros.none (compressInstr us instr hi) c₁.data.regs ≤ maxTime
    · simp only [hPre, ↓reduceIte]
      have hStep : expandStep us <$> ramStep (spec := spec) w RAMMacros.none
            (compressProgAux us p (fun _ hi _ hrg => mem_usedRegList hi hrg)) c₁ =
          ramStep (spec := spec) w RAMMacros.none p (expandCfg us c₁) := by
        unfold ramStep; rw [hpcEq, hs1, hs2]
        cases instr with
        | const d _ => dsimp only [compressInstr]; split_ifs <;> simp [expandStep, expandCfg, RAMData.set, hUp d]
        | copy d s => dsimp only [compressInstr]; simp [expandStep, expandCfg, RAMData.set, hAt s, hUp d]
        | bin _ d i j =>
            dsimp only [compressInstr, expandCfg]; rw [hAt i, hAt j]
            split_ifs <;> simp [expandStep, expandCfg, RAMData.set, hUp d]
        | load d a => dsimp only [compressInstr]; simp [expandStep, expandCfg, RAMData.set, hAt a, hUp d]
        | store a s => dsimp only [compressInstr]; simp [expandStep, expandCfg, hAt a, hAt s]
        | jump _ => simp [compressInstr, expandStep, expandCfg]
        | branch c _ => cases c with
            | eq i j | lt i j => dsimp only [compressInstr]; simp [expandStep, expandCfg, hAt i, hAt j]
        | rand d s =>
            dsimp only [compressInstr, expandCfg]; have hsR := hAt s
            generalize expandRegs us c₁.data.regs s = sv at hsR ⊢; subst hsR; rw [map_bind]
            exact bind_congr fun _ => by split_ifs <;> simp [expandStep, expandCfg, RAMData.set, hUp d]
        | query ptr len out outLen =>
            dsimp only [compressInstr, expandCfg]; rw [hAt ptr, hAt len, hAt out]
            split_ifs
            · cases BitCodec.decode (α := spec.Domain) _ with
              | none => simp [expandStep]
              | some _ =>
                  rw [map_bind]
                  exact bind_congr fun _ => by split_ifs <;> simp [expandStep, expandCfg, hUp outLen]
            · simp [expandStep]
        | «macro» _ ptr len _ _ =>
            dsimp only [compressInstr, expandCfg, RAMMacros.none]; rw [hAt ptr, hAt len]
            split_ifs <;> simp [expandStep]
        | halt ptr len =>
            dsimp only [compressInstr, expandCfg]; rw [hAt ptr, hAt len]
            split_ifs <;> simp [expandStep, expandCfg]
      rw [← hStep, map_bind, bind_map_left]
      exact bind_congr fun
        | .next c₁' | .halt _ c₁' => by
            dsimp only [expandStep]
            change _ = (if c₁'.time ≤ maxTime then _ else _); split_ifs <;> simp [expandStep]
        | .fault => by simp [expandStep]
    · simp only [hPre, ↓reduceIte, map_pure, expandStep]

private theorem ramRunWithin_compress_fst {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c₁ : RAMCfg (compressedRegs p)),
      Option.map Prod.fst <$>
          ramRunWithin (spec := spec) w RAMMacros.none (compressRAMProgram p) maxTime fuel c₁ =
        Option.map Prod.fst <$>
          ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel (expandCfg (usedRegList p) c₁)
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c₁ => by
      simp only [ramRunWithin]
      rw [← ramStepWithin_compress w maxTime p c₁, bind_map_left, map_bind, map_bind]
      exact bind_congr fun
        | .next c₁' => ramRunWithin_compress_fst w maxTime p fuel c₁'
        | .halt _ _ | .fault => by simp [expandStep]

private theorem ramStep_compress_supp {r : ℕ} (w maxTime : ℕ) (ansB : spec.Domain → ℕ)
    (p : RAMProgram r) (c₁ : RAMCfg (compressedRegs p)) {st₁ : RAMStep (compressedRegs p)}
    (hst₁ : st₁ ∈ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime (compressRAMProgram p) c₁)) :
    expandStep (usedRegList p) st₁ ∈ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p (expandCfg (usedRegList p) c₁)) := by
  rw [← ramStepWithin_compress w maxTime p c₁]; unfold supportAnsAt
  rw [simulateQ_map, support_map]; exact ⟨st₁, hst₁, rfl⟩

private theorem ramRunHaltsAt_compress {r : ℕ} (w maxTime Q S : ℕ) (ansB : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop) (postOut : List Bool → Prop) (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c₁ : RAMCfg (compressedRegs p)),
      ramRunHaltsAt spec w p maxTime Q S ansB memOK (fun out _ => postOut out) fuel
        (expandCfg (usedRegList p) c₁) →
      ramRunHaltsAt spec w (compressRAMProgram p) maxTime Q S ansB memOK
        (fun out _ => postOut out) fuel c₁
  | 0, _, h => h
  | fuel + 1, c₁, ⟨hT, hQ, hSp, hM, hPre, hStep⟩ =>
      ⟨hT, hQ, hSp, hM, by
        unfold ramQueryPreOK at hPre ⊢; unfold compressRAMProgram
        rcases getElem?_compressProgAux (usedRegList p) p _ c₁.pc with ⟨_, hn1, _⟩ | ⟨instr, hi, hs1, hs2⟩
        · rw [hn1]; trivial
        · rw [hs1]; have hpcEq : (expandCfg (usedRegList p) c₁).pc = c₁.pc := rfl; rw [hpcEq, hs2] at hPre
          cases instr with
          | query ptr len _ _ =>
              dsimp only [compressInstr]; dsimp only [expandCfg] at hPre
              rwa [expandRegs_at_mem _ _ ptr (hi ptr (by simp [instrRegs])),
                expandRegs_at_mem _ _ len (hi len (by simp [instrRegs]))] at hPre
          | branch c _ => cases c <;> trivial
          | _ => trivial,
       fun st₁ hst₁ => by
         have hCont := hStep _ (ramStep_compress_supp w maxTime ansB p c₁ hst₁)
         cases st₁ with
         | next c₁' => exact ramRunHaltsAt_compress w maxTime Q S ansB memOK postOut p fuel c₁' hCont
         | fault | halt _ _ => exact hCont⟩

private theorem ramCanonQueriesWhere_compress {r : ℕ} (w maxTime : ℕ)
    (qBufOK : ℕ → List Bool → Prop) (ansB : spec.Domain → ℕ) (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c₁ : RAMCfg (compressedRegs p)),
      ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel (expandCfg (usedRegList p) c₁) →
      ramCanonQueriesWhere spec w qBufOK (compressRAMProgram p) maxTime ansB fuel c₁
  | 0, _, _ => trivial
  | fuel + 1, c₁, ⟨hCur, hStep⟩ =>
      ⟨by
        unfold compressRAMProgram
        rcases getElem?_compressProgAux (usedRegList p) p _ c₁.pc with ⟨_, hn1, _⟩ | ⟨instr, hi, hs1, hs2⟩
        · rw [hn1]; trivial
        · rw [hs1]; have hpcEq : (expandCfg (usedRegList p) c₁).pc = c₁.pc := rfl; rw [hpcEq, hs2] at hCur
          cases instr with
          | query ptr len _ _ =>
              dsimp only [compressInstr]; dsimp only [expandCfg] at hCur
              rwa [expandRegs_at_mem _ _ ptr (hi ptr (by simp [instrRegs])),
                expandRegs_at_mem _ _ len (hi len (by simp [instrRegs]))] at hCur
          | branch c _ => cases c <;> trivial
          | _ => trivial,
       fun st₁ hst₁ => by
         have hCont := hStep _ (ramStep_compress_supp w maxTime ansB p c₁ hst₁)
         cases st₁ with
         | next c₁' => exact ramCanonQueriesWhere_compress w maxTime qBufOK ansB p fuel c₁' hCont
         | _ => trivial⟩

/-- **Master Register-Compression Transfer (`compressAdvProg_spec`):**
transfers `ramProgramBits`, `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, and `evalOracleRAM`
from `p_A : RAMProgram r_A` to `compressRAMProgram p_A : RAMProgram (compressedRegs p_A)`. -/
theorem compressAdvProg_spec {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_A w T_A q Sp_A D_A : ℕ} (p_A : RAMProgram r_A) (dOut : Out) (x : In)
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {postOut : List Bool → Prop} (hDA : D_A < 2 ^ 192)
    (hBits : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A)
    (hHalts : RAMPhaseHaltsStepAt spec w p_A T_A q Sp_A ansB memOK
      (fun out _ => postOut out) (RAMSnapshot.empty r_A) (BitCodec.encode x))
    (hCanon : RAMPhaseCanonQueriesWhere spec w qBufOK p_A T_A ansB
      (RAMSnapshot.empty r_A) (BitCodec.encode x)) :
    let p_A' := compressRAMProgram p_A
    compressedRegs p_A + 4096 < immCapC ∧
    ramProgramBits p_A' + (BitCodec.encode dOut).length ≤ D_A ∧
    RAMPhaseHaltsStepAt spec w p_A' T_A q Sp_A ansB memOK
      (fun out _ => postOut out) (RAMSnapshot.empty (compressedRegs p_A)) (BitCodec.encode x) ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK p_A' T_A ansB
      (RAMSnapshot.empty (compressedRegs p_A)) (BitCodec.encode x) ∧
    evalOracleRAM (spec := spec) w RAMMacros.none p_A' dOut T_A x =
      evalOracleRAM (spec := spec) w RAMMacros.none p_A dOut T_A x := by
  intro p_A'; let bs := BitCodec.encode x
  let c₁ : RAMCfg (compressedRegs p_A) :=
    { pc := 0, data := ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: packBits w bs)⟩,
      time := 0, queries := 0, touched := ∅ ∪ Finset.range ((packBits w bs).length + 1) }
  have hLoadIff : ∀ hF : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1),
      ramLoad w (RAMSnapshot.empty (compressedRegs p_A)) bs = some c₁ ∧
      ramLoad w (RAMSnapshot.empty r_A) bs = some (expandCfg (usedRegList p_A) c₁) := fun hF => by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, hF, expandCfg, expandRegs_zero, c₁]
  have hRegsLt : compressedRegs p_A + 4096 < immCapC := by
    have h1 := compressedRegs_le_four_mul p_A; have h2 := length_le_ramInstrBits_sum' p_A
    unfold ramProgramBits at hBits; clear * - h1 h2 hBits hDA; bound_solve [immCapC]
  refine ⟨hRegsLt, le_trans (Nat.add_le_add_right (compressRAMProgram_bits_le p_A) _) hBits, ?_,
    fun c hL => by
      unfold ramLoad RAMSnapshot.empty RAMData.zero at hL; dsimp only at hL
      split_ifs at hL with hF; simp only [Option.some.injEq] at hL; subst hL
      exact ramCanonQueriesWhere_compress w T_A qBufOK ansB p_A T_A c₁ (hCanon _ (hLoadIff hF).2), ?_⟩
  · obtain ⟨c₂, hL₂, hRun₂⟩ := hHalts
    have hF : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1) := by
      unfold ramLoad RAMSnapshot.empty RAMData.zero at hL₂; dsimp only at hL₂
      split_ifs at hL₂ with h; exact h
    obtain ⟨hL₁, hL₂'⟩ := hLoadIff hF; rw [hL₂'] at hL₂; cases hL₂
    exact ⟨c₁, hL₁, ramRunHaltsAt_compress w T_A q Sp_A ansB memOK postOut p_A T_A c₁ hRun₂⟩
  · let decodeOpt : Option (List Bool) → OracleComp (unifSpec + spec) Out
      | some out => match BitCodec.decode (α := Out) out with | some (y, _) => pure y | none => pure dOut
      | none => pure dOut
    have hEqF : ∀ {r₀ : ℕ} (p₀ : RAMProgram r₀),
        evalOracleRAM (spec := spec) w RAMMacros.none p₀ dOut T_A x =
          (Option.map Prod.fst <$>
            ramRunPhase (spec := spec) w RAMMacros.none p₀ T_A (RAMSnapshot.empty r₀) bs) >>=
            decodeOpt := fun p₀ => by
      unfold evalOracleRAM; rw [bind_map_left]; exact bind_congr fun res => by cases res <;> rfl
    rw [hEqF p_A', hEqF p_A]; refine congrArg (· >>= decodeOpt) ?_; unfold ramRunPhase
    by_cases hF : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1)
    · obtain ⟨hL₁, hL₂⟩ := hLoadIff hF; rw [hL₁, hL₂]; exact ramRunWithin_compress_fst w T_A p_A T_A c₁
    · have hN : ∀ r₀, ramLoad w (RAMSnapshot.empty r₀) bs = none := fun _ => by
        unfold ramLoad RAMSnapshot.empty RAMData.zero; simp [hF]
      rw [hN _, hN _]; rfl

end CompressSem
end RegisterCompression

/-! ## §2. Downward `bPrim` Antitonicity on `SessionRedsPhaseSpecs` -/

section PhaseSpecsAntitone

private theorem sim_restrict_inl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (b : spec.Domain → ℕ) {α : Type} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) b)
        ((liftM ((unifSpec + spec).query (.inl u)) : OracleComp _ _) >>= mx) =
      (liftM ((unifSpec + specAnsAt spec b).query (.inl u)) :
        OracleComp (unifSpec + specAnsAt spec b) _) >>=
        fun v => simulateQ (restrictAnsAt (spec := spec) b) (mx v) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl

private theorem sim_restrict_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (b : spec.Domain → ℕ) {α : Type} (q : spec.Domain)
    (mx : spec.Range q → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) b)
        ((liftM ((unifSpec + spec).query (.inr q)) : OracleComp _ _) >>= mx) =
      (liftM ((unifSpec + specAnsAt spec b).query (.inr q)) :
        OracleComp (unifSpec + specAnsAt spec b) _) >>=
        fun a => simulateQ (restrictAnsAt (spec := spec) b) (mx a.1) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]; rfl

private theorem shortAnsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) {q : spec.Domain} {a : spec.Range q}
    (h : ShortAnsAt spec b₁ q a) : ShortAnsAt spec b₂ q a := by
  unfold ShortAnsAt at h ⊢; have := hb q; bound_solve

private theorem primCallWords_mono_budget {ιP : Type} {Prim : OracleSpec ιP} [BitCodec Prim.Domain]
    {w : ℕ} {b₁ b₂ : Prim.Domain → ℕ} (hb : ∀ pq, b₁ pq ≤ b₂ pq) (pq : Prim.Domain) :
    primCallWords w b₁ pq ≤ primCallWords w b₂ pq :=
  Nat.add_le_add_left (wordsFor_mono w (by have := hb pq; bound_solve)) _

private theorem ansBudgetSum_mono_left {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {b₁ b₂ : S₁.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) (ansG : S₂.Domain → ℕ) :
    ∀ q : (S₁ + S₂).Domain, ansBudgetSum b₁ ansG q ≤ ansBudgetSum b₂ ansG q
  | .inl pq => hb pq | .inr _ => le_rfl

section AntitoneBase
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem supportAnsAt_mono_budget {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) b₁ oa ⊆ supportAnsAt (spec := spec) b₂ oa := by
  unfold supportAnsAt
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
      rcases t with u | q
      · rw [sim_restrict_inl, sim_restrict_inl]; intro _ hx; rw [mem_support_bind_iff] at hx ⊢
        obtain ⟨v, _, hv⟩ := hx; exact ⟨v, by simp, ih v hv⟩
      · rw [sim_restrict_inr, sim_restrict_inr]; intro _ hx; rw [mem_support_bind_iff] at hx ⊢
        obtain ⟨a₁, _, hx'⟩ := hx; exact ⟨⟨a₁.1, shortAnsAt_mono hb a₁.2⟩, by simp, ih a₁.1 hx'⟩

private theorem ramPhaseCanonQueriesWhere_antitone {r w T : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {p : RAMProgram r} {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBufOK p T b₂ snap bs) :
    RAMPhaseCanonQueriesWhere spec w qBufOK p T b₁ snap bs := by
  let rec go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w qBufOK p T b₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p T b₁ fuel c
    | 0, _, _ => trivial
    | fuel + 1, _, ⟨hCur, hStep⟩ =>
        ⟨hCur, fun st hst => by
          have hCont := hStep st (supportAnsAt_mono_budget hb _ hst)
          cases st with | next c' => exact go fuel c' hCont | _ => trivial⟩
  exact fun c₀ hL => go T c₀ (h c₀ hL)

private theorem ramPhaseHaltsStepAt_antitone {r w T Q S : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S b₂ memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S b₁ memOK post snap bs := by
  let rec go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p T Q S b₂ memOK post fuel c →
      ramRunHaltsAt spec w p T Q S b₁ memOK post fuel c
    | 0, _, hc => hc
    | fuel + 1, _, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
        ⟨h1, h2, h3, h4, h5, fun st hst => by
          have hCont := hStep st (supportAnsAt_mono_budget hb _ hst)
          cases st with | next c' => exact go fuel c' hCont | _ => exact hCont⟩
  obtain ⟨c₀, hL, hRun⟩ := h; exact ⟨c₀, hL, go T c₀ hRun⟩

end AntitoneBase

section QBoundAntitone
variable {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]

private theorem splitQWithin_mono_wEx {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w bW : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α}
    {qP wEx₁ wEx₂ qG : ℕ} (hw : wEx₁ ≤ wEx₂)
    (h : SplitQWithin w bPrim ansG bW t qP wEx₁ qG) : SplitQWithin w bPrim ansG bW t qP wEx₂ qG := by
  induction t using OracleComp.inductionOn generalizing qP wEx₁ wEx₂ qG with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
      rcases q with _ | (_ | _)
      · exact fun v => ih v hw (h v)
      · exact ⟨h.1, by bound_solve, fun a => ih a (by bound_solve) (h.2.2 a)⟩
      · exact ⟨h.1, fun a => ih a hw (h.2 a)⟩

private theorem stagePhaseQBound_antitone_bPrim {ιG : Type} {G_out : OracleSpec.{0, 0} ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {r₀ w T₀ : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    {ansG_out : G_out.Domain → ℕ} {p₀ : RAMProgram r₀} {qs : PhaseQSpec}
    {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : StagePhaseQBound Prim G_out w bPrim₂ ansG_out p₀ T₀ qs snap bs) :
    StagePhaseQBound Prim G_out w bPrim₁ ansG_out p₀ T₀ qs snap bs := by
  unfold StagePhaseQBound at h ⊢
  suffices hGen : ∀ (oa : OracleComp (unifSpec + (Prim + G_out)) (List Bool × RAMSnapshot r₀))
      {qP wEx qG : ℕ},
      SplitQWithin w bPrim₂ ansG_out qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim₂ ansG_out)) oa) qP wEx qG →
      SplitQWithin w bPrim₁ ansG_out qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim₁ ansG_out)) oa) qP wEx qG from
    hGen _ h
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp [SplitQWithin]
  | query_bind q _ ih =>
      intro qP wEx qG h; rcases q with u | (pq | gq)
      · rw [sim_restrict_inl] at h ⊢
        simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢; exact fun v => ih v (h v)
      · rw [sim_restrict_inr] at h ⊢
        simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
        have hcw := primCallWords_mono_budget (w := w) hb pq
        refine ⟨h.1, by omega, fun a₁ => splitQWithin_mono_wEx (by omega)
          (ih a₁.1 (h.2.2 ⟨a₁.1, (shortAnsAt_sum_inl_iff _ _ bPrim₂ ansG_out pq a₁.1).2
            (shortAnsAt_mono hb ((shortAnsAt_sum_inl_iff _ _ bPrim₁ ansG_out pq a₁.1).1 a₁.2))⟩))⟩
      · rw [sim_restrict_inr] at h ⊢
        simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
        exact ⟨h.1, fun a₁ => ih a₁.1 (h.2 ⟨a₁.1, (shortAnsAt_sum_inr_iff _ _ bPrim₂ ansG_out gq a₁.1).2
          ((shortAnsAt_sum_inr_iff _ _ bPrim₁ ansG_out gq a₁.1).1 a₁.2)⟩)⟩

private theorem coinQWithin_mono_wEx {w bW : ℕ} {bPrim : Prim.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt Prim bPrim) α}
    {qP wEx₁ wEx₂ : ℕ} (hw : wEx₁ ≤ wEx₂)
    (h : CoinQWithin w bPrim bW t qP wEx₁) : CoinQWithin w bPrim bW t qP wEx₂ := by
  induction t using OracleComp.inductionOn generalizing qP wEx₁ wEx₂ with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
      rcases q with _ | _
      · exact fun v => ih v hw (h v)
      · exact ⟨h.1, by bound_solve, fun a => ih a (by bound_solve) (h.2.2 a)⟩

private theorem coinPhaseQBound_antitone_bPrim {r₀ w T₀ : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq) {p₀ : RAMProgram r₀} {qs : CoinPhaseQSpec}
    {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : CoinPhaseQBound Prim w bPrim₂ p₀ T₀ qs snap bs) :
    CoinPhaseQBound Prim w bPrim₁ p₀ T₀ qs snap bs := by
  unfold CoinPhaseQBound at h ⊢
  suffices hGen : ∀ (oa : OracleComp (unifSpec + Prim) (List Bool × RAMSnapshot r₀)) {qP wEx : ℕ},
      CoinQWithin w bPrim₂ qs.bPrimWords (simulateQ (restrictAnsAt (spec := Prim) bPrim₂) oa) qP wEx →
      CoinQWithin w bPrim₁ qs.bPrimWords (simulateQ (restrictAnsAt (spec := Prim) bPrim₁) oa) qP wEx from
    hGen _ h
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp [CoinQWithin]
  | query_bind q _ ih =>
      intro qP wEx h; rcases q with u | pq
      · rw [sim_restrict_inl] at h ⊢
        simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢; exact fun v => ih v (h v)
      · rw [sim_restrict_inr] at h ⊢
        simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
        have hcw := primCallWords_mono_budget (w := w) hb pq
        exact ⟨h.1, by omega, fun a₁ => coinQWithin_mono_wEx (by omega)
          (ih a₁.1 (h.2.2 ⟨a₁.1, shortAnsAt_mono hb a₁.2⟩))⟩

private theorem stageTriple_antitone {ιG : Type} {G_out : OracleSpec.{0, 0} ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {r₀ w T₀ Q S : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    {ansG_out : G_out.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop} {p₀ : RAMProgram r₀}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r₀ → Prop}
    {qs : PhaseQSpec} {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt (Prim + G_out) w p₀ T₀ Q S (ansBudgetSum bPrim₂ ansG_out) memOK post snap bs ∧
         RAMPhaseCanonQueriesWhere (Prim + G_out) w qBufOK p₀ T₀ (ansBudgetSum bPrim₂ ansG_out) snap bs ∧
         StagePhaseQBound Prim G_out w bPrim₂ ansG_out p₀ T₀ qs snap bs) :
    RAMPhaseHaltsStepAt (Prim + G_out) w p₀ T₀ Q S (ansBudgetSum bPrim₁ ansG_out) memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere (Prim + G_out) w qBufOK p₀ T₀ (ansBudgetSum bPrim₁ ansG_out) snap bs ∧
    StagePhaseQBound Prim G_out w bPrim₁ ansG_out p₀ T₀ qs snap bs :=
  let hbSum := ansBudgetSum_mono_left hb ansG_out
  ⟨ramPhaseHaltsStepAt_antitone hbSum h.1, ramPhaseCanonQueriesWhere_antitone hbSum h.2.1,
   stagePhaseQBound_antitone_bPrim hb h.2.2⟩

private theorem coinTriple_antitone {r₀ w T₀ Q S : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq) {qBufOK : ℕ → List Bool → Prop} {p₀ : RAMProgram r₀}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r₀ → Prop}
    {qs : CoinPhaseQSpec} {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt Prim w p₀ T₀ Q S bPrim₂ memOK post snap bs ∧
         RAMPhaseCanonQueriesWhere Prim w qBufOK p₀ T₀ bPrim₂ snap bs ∧
         CoinPhaseQBound Prim w bPrim₂ p₀ T₀ qs snap bs) :
    RAMPhaseHaltsStepAt Prim w p₀ T₀ Q S bPrim₁ memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere Prim w qBufOK p₀ T₀ bPrim₁ snap bs ∧
    CoinPhaseQBound Prim w bPrim₁ p₀ T₀ qs snap bs :=
  ⟨ramPhaseHaltsStepAt_antitone hb h.1, ramPhaseCanonQueriesWhere_antitone hb h.2.1,
   coinPhaseQBound_antitone_bPrim hb h.2.2⟩

end QBoundAntitone

section AntitoneSpecs
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {In : Type} [BitCodec In]
  {w n_red qF c_map tBudget : ℕ} {qPredIn : G_in.Domain → Prop}
  {bPrim₁ bPrim₂ : (sessPrimSpec ℓ Pt).Domain → ℕ}

theorem sessAdv1Spec_antitone_bPrim {ιW : Type} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ} {aIn : Type} [BitCodec aIn]
    {dA : aIn} {paMode : PassAInMode} {qOut : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {R : OracleRAMTransducer}
    {qPredOut : G_out.Domain → Prop} {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim₂) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hQOutSem hShort := S.hQOutSem fun pq a ha => shortAnsAt_mono hb (hShort pq a ha)
  hPhases := by
    obtain ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hPh⟩ :=
      S.hPhases
    refine ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      fun x hx => ?_⟩
    obtain ⟨hInit, hStep, hFin⟩ := hPh x hx
    exact ⟨stageTriple_antitone hb hInit,
      fun f s hI g hq hg => stageTriple_antitone hb (hStep f s hI g hq hg),
      fun f s hI b => stageTriple_antitone hb (hFin f s hI b)⟩

private theorem sessAdv2Spec_antitone_bPrim {ιW : Type} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_out : G_out.Domain → ℕ} {n_out qOut : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {R : TwoStageRAMTransducer}
    {qPredOut : G_out.Domain → Prop} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut bPrim₂) :
    SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hQOutSem hShort := S.hQOutSem fun pq a ha => shortAnsAt_mono hb (hShort pq a ha)
  hPhases := by
    have hbSum := ansBudgetSum_mono_left hb ansG_out
    obtain ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, hPh⟩ := S.hPhases
    refine ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, fun x hx => ?_⟩
    obtain ⟨hInit, hPre, hPost, hCD, hPF, hFin⟩ := hPh x hx
    refine ⟨stageTriple_antitone hb hInit, fun f₁ s hIP g hq hg => ?_,
      fun f₂ s hIPo g hq hg => stageTriple_antitone hb (hPost f₂ s hIPo g hq hg),
      fun f₁ s hIP b => stageTriple_antitone hb (hCD f₁ s hIP b), hPF,
      fun s hIF b => stageTriple_antitone hb (hFin s hIF b)⟩
    obtain ⟨hH, hC, hQ⟩ := hPre f₁ s hIP g hq hg
    exact ⟨ramPhaseHaltsStepAt_mono (ramPhaseHaltsStepAt_antitone hbSum hH) le_rfl le_rfl le_rfl
        (fun _ h => h) (fun outB _ hOut => by
          rcases outB with _ | ⟨_ | _, _⟩; exact hOut; exact hOut; exact stageTriple_antitone hb hOut),
      ramPhaseCanonQueriesWhere_antitone hbSum hC, stagePhaseQBound_antitone_bPrim hb hQ⟩

theorem sessCoin1Spec_antitone_bPrim {R : OracleRAMTransducer}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim₂) :
    SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hPhases := by
    obtain ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, hPh⟩ := S.hPhases
    refine ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun x hx => ?_⟩
    obtain ⟨hInit, hStep, hFin⟩ := hPh x hx
    exact ⟨coinTriple_antitone hb hInit,
      fun f s hI g hq hg => coinTriple_antitone hb (hStep f s hI g hq hg),
      fun f s hI b => coinTriple_antitone hb (hFin f s hI b)⟩

private theorem sessCoin2Spec_antitone_bPrim {R : TwoStageRAMTransducer}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R qPredIn bPrim₂) :
    SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R qPredIn bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hPhases := by
    obtain ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hPh⟩ := S.hPhases
    refine ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, fun x hx => ?_⟩
    obtain ⟨hInit, hPre, hPost, hCD, hPF, hFin⟩ := hPh x hx
    refine ⟨coinTriple_antitone hb hInit, fun f₁ s hIP g hq hg => ?_,
      fun f₂ s hIPo g hq hg => coinTriple_antitone hb (hPost f₂ s hIPo g hq hg),
      fun f₁ s hIP b => coinTriple_antitone hb (hCD f₁ s hIP b), hPF,
      fun s hIF b => coinTriple_antitone hb (hFin s hIF b)⟩
    obtain ⟨hH, hC, hQ⟩ := hPre f₁ s hIP g hq hg
    exact ⟨ramPhaseHaltsStepAt_mono (ramPhaseHaltsStepAt_antitone hb hH) le_rfl le_rfl le_rfl
        (fun _ h => h) (fun outB _ hOut => by
          rcases outB with _ | ⟨_ | _, _⟩; exact hOut; exact hOut; exact coinTriple_antitone hb hOut),
      ramPhaseCanonQueriesWhere_antitone hb hC, coinPhaseQBound_antitone_bPrim hb hQ⟩

end AntitoneSpecs

theorem sessPrimAllCapBudget_le_specsAllCap (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    sessPrimAllCapBudget ℓ pq ≤
      Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessAllPrimCap ℓ pq.1 := by
  have hEq : Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessAllPrimCap ℓ pq.1 =
      Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 := by
    rcases pq.1 with s | g | sp | _ | _ | _ | _
    · cases s <;> rfl
    · cases g <;> rfl
    · cases sp <;> rfl
    all_goals rfl
  rw [hEq]; exact sessPrimAllCapBudget_le_allCap ℓ pq

theorem sessionRedsPhaseSpecs_to_allCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {nAns_sess : ℕ}
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess (sessPrimAllCapBudget ℓ) :=
  let hb := sessPrimAllCapBudget_le_specsAllCap (Pt := Pt) ℓ
  { spkLeakRed := sessAdv1Spec_antitone_bPrim hb h.spkLeakRed
    spkLeakRedU := sessAdv1Spec_antitone_bPrim hb h.spkLeakRedU
    hop2PrgRedK := fun j hj => sessCoin1Spec_antitone_bPrim hb (h.hop2PrgRedK j hj)
    hop2PrfRedK := fun j hj => sessAdv1Spec_antitone_bPrim hb (h.hop2PrfRedK j hj)
    challSim := sessAdv1Spec_antitone_bPrim hb h.challSim
    privRedB := fun i hi => sessAdv1Spec_antitone_bPrim hb (h.privRedB i hi)
    redCKAAuth := fun tL htL => sessAdv1Spec_antitone_bPrim hb (h.redCKAAuth tL htL)
    redPRNGAuth := fun tL t htL ht => sessAdv1Spec_antitone_bPrim hb (h.redPRNGAuth tL t htL ht)
    redFSAuth := fun st la j tL t htL ht hj =>
      sessAdv1Spec_antitone_bPrim hb (h.redFSAuth st la j tL t htL ht hj)
    redCKAPriv := fun tL i hi htL => sessAdv1Spec_antitone_bPrim hb (h.redCKAPriv tL i hi htL)
    redCKAPrivU := fun tL i hi htL => sessAdv1Spec_antitone_bPrim hb (h.redCKAPrivU tL i hi htL)
    redPRNGPriv := fun tL i hi htL => sessAdv1Spec_antitone_bPrim hb (h.redPRNGPriv tL i hi htL)
    redFSPriv := fun i hi => sessAdv1Spec_antitone_bPrim hb (h.redFSPriv i hi)
    redFSPrivCoin := fun i hi => sessAdv1Spec_antitone_bPrim hb (h.redFSPrivCoin i hi)
    pubRed := sessAdv1Spec_antitone_bPrim hb h.pubRed
    prgRedZero := fun m hm => sessCoin2Spec_antitone_bPrim hb (h.prgRedZero m hm)
    multiRed := fun la => sessAdv2Spec_antitone_bPrim hb (h.multiRed la)
    slotSaltRed := fun m hm => sessAdv1Spec_antitone_bPrim hb (h.slotSaltRed m hm)
    lSaltRed := sessAdv1Spec_antitone_bPrim hb h.lSaltRed
    slotWireRed := fun m hm => sessAdv1Spec_antitone_bPrim hb (h.slotWireRed m hm)
    lWireRed := sessAdv1Spec_antitone_bPrim hb h.lWireRed
    prgRedAuth := fun m hm => sessCoin2Spec_antitone_bPrim hb (h.prgRedAuth m hm)
    multiRedAuth := fun la => sessAdv2Spec_antitone_bPrim hb (h.multiRedAuth la)
    simFig8 := sessAdv1Spec_antitone_bPrim hb h.simFig8
    simDeliverForge := sessAdv1Spec_antitone_bPrim hb h.simDeliverForge
    epoch0Red := sessCoin1Spec_antitone_bPrim hb h.epoch0Red
    uniformStartRed := sessCoin1Spec_antitone_bPrim hb h.uniformStartRed
    challSimDF := sessAdv1Spec_antitone_bPrim hb h.challSimDF
    B_cka := fun tL t ht hc => sessAdv1Spec_antitone_bPrim hb (h.B_cka tL t ht hc)
    B_prng := fun tL t ht hc => sessAdv1Spec_antitone_bPrim hb (h.B_prng tL t ht hc)
    B_fs := fun st la j tL t hj ht hc => sessAdv1Spec_antitone_bPrim hb (h.B_fs st la j tL t hj ht hc)
    B_cka_u := fun tL par htL => sessAdv1Spec_antitone_bPrim hb (h.B_cka_u tL par htL)
    B_prng_u := fun tL par t htL ht => sessAdv1Spec_antitone_bPrim hb (h.B_prng_u tL par t htL ht)
    B_fs_u := fun st la j tL par t htL ht hj =>
      sessAdv1Spec_antitone_bPrim hb (h.B_fs_u st la j tL par t htL ht hj) }

end PhaseSpecsAntitone

/-! ## §3. Ambient Class-0 Word-Count Propagation (`AmbPrimWords` → `CompGuardBudget`) -/

section AmbPrimWordsPropagation

/-- Class-0 query-count and excess-word budget along an answer-restricted computation
`t : OracleComp (unifSpec + specAnsAt S_out ansOut) α`. -/
@[expose] def AmbPrimWords {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    (s0Of : S_out.Domain → Option S₀.Domain) (ansOut : S_out.Domain → ℕ)
    (w qWordsMax : ℕ) {α : Type}
    (t : OracleComp (unifSpec + specAnsAt S_out ansOut) α) : ℕ → ℕ → Prop :=
  OracleComp.construct (C := fun _ => ℕ → ℕ → Prop) (fun _ _ _ => True)
    (fun q _ r qP wEx => match q with
      | .inl _ => ∀ u, r u qP wEx
      | .inr sq => match s0Of sq with
          | none => ∀ a, r a qP wEx
          | some pa =>
              let qw := wordsFor w ((BitCodec.encode pa).length + 1)
              1 ≤ qP ∧ qw ≤ qWordsMax ∧ 2 * qw ≤ 514 + wEx ∧
                ∀ a, r a (qP - 1) (wEx - (2 * qw - 514))) t

@[expose] def s0OfSum {ι₀ ιG : Type} {S₀ : OracleSpec.{0, 0} ι₀} {G : OracleSpec.{0, 0} ιG} :
    (S₀ + G).Domain → Option S₀.Domain
  | .inl pa => some pa | .inr _ => none

@[expose] def s0OfId {ι₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀} :
    S₀.Domain → Option S₀.Domain := some

section APWBase
variable {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀} {S_out : OracleSpec.{0, 0} ιOut}
  [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
  {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ} {w qWordsMax : ℕ}

theorem ambPrimWords_mono {qP₁ qP₂ wEx₁ wEx₂ : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α} (hq : qP₁ ≤ qP₂) (hw : wEx₁ ≤ wEx₂)
    (h : AmbPrimWords s0Of ansOut w qWordsMax t qP₁ wEx₁) :
    AmbPrimWords s0Of ansOut w qWordsMax t qP₂ wEx₂ := by
  induction t using OracleComp.inductionOn generalizing qP₁ qP₂ wEx₁ wEx₂ with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at h ⊢
      rcases q with _ | sq
      · exact fun v => ih v hq hw (h v)
      · cases hS0 : s0Of sq with
        | none => simp only [hS0] at h ⊢; exact fun a => ih a hq hw (h a)
        | some pa =>
            simp only [hS0] at h ⊢
            exact ⟨by bound_solve, h.2.1, by bound_solve,
              fun a => ih a (by bound_solve) (by bound_solve) (h.2.2.2 a)⟩

theorem ambPrimWords_bind_add {qP₁ qP₂ wEx₁ wEx₂ : ℕ} {α β : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α}
    {k : α → OracleComp (unifSpec + specAnsAt S_out ansOut) β}
    (h₁ : AmbPrimWords s0Of ansOut w qWordsMax t qP₁ wEx₁)
    (h₂ : ∀ x ∈ support t, AmbPrimWords s0Of ansOut w qWordsMax (k x) qP₂ wEx₂) :
    AmbPrimWords s0Of ansOut w qWordsMax (t >>= k) (qP₁ + qP₂) (wEx₁ + wEx₂) := by
  induction t using OracleComp.inductionOn generalizing qP₁ wEx₁ with
  | pure a =>
      rw [pure_bind]
      exact ambPrimWords_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (h₂ a (by simp))
  | query_bind q _ ih =>
      rw [bind_assoc]; simp only [AmbPrimWords, OracleComp.construct_query_bind] at h₁ ⊢
      rcases q with _ | sq
      · exact fun v => ih v (h₁ v) fun _ hx => h₂ _ ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, hx⟩)
      · cases hS0 : s0Of sq with
        | none =>
            simp only [hS0] at h₁ ⊢
            exact fun a => ih a (h₁ a) fun _ hx =>
              h₂ _ ((mem_support_bind_iff _ _ _).2 ⟨a, by simp, hx⟩)
        | some pa =>
            simp only [hS0] at h₁ ⊢; obtain ⟨hq0, hqw, h2qw, hCont⟩ := h₁
            exact ⟨by omega, hqw, by omega, fun a => ambPrimWords_mono (by omega) (by omega)
              (ih a (hCont a) fun _ hx => h₂ _ ((mem_support_bind_iff _ _ _).2 ⟨a, by simp, hx⟩))⟩

private theorem ambPrimWords_simulateQ_bind_pure {ι₁ : Type} {S₁ : OracleSpec.{0, 0} ι₁}
    {qP wEx : ℕ} {α γ : Type}
    (so : QueryImpl S₁ (OracleComp (unifSpec + specAnsAt S_out ansOut))) {oa : OracleComp S₁ α}
    (h : AmbPrimWords s0Of ansOut w qWordsMax (simulateQ so oa) qP wEx) (g : α → γ) :
    AmbPrimWords s0Of ansOut w qWordsMax (simulateQ so (oa >>= fun r => pure (g r))) qP wEx := by
  rw [simulateQ_bind]
  exact ambPrimWords_mono (by bound_solve) (by bound_solve)
    (ambPrimWords_bind_add (qP₂ := 0) (wEx₂ := 0) h fun _ _ => by simp only [simulateQ_pure]; trivial)

private theorem apw_unif_iff {qP wEx : ℕ} {α : Type} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + S_out) α) :
    AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ (restrictAnsAt (spec := S_out) ansOut)
        ((liftM ((unifSpec + S_out).query (.inl u)) : OracleComp _ _) >>= mx)) qP wEx ↔
    ∀ r, AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ (restrictAnsAt (spec := S_out) ansOut) (mx r)) qP wEx := by
  rw [sim_restrict_inl]; simp only [AmbPrimWords, OracleComp.construct_query_bind]; exact Iff.rfl

private theorem apw_inr_iff {qP wEx : ℕ} {α : Type} (sq : S_out.Domain)
    (mx : S_out.Range sq → OracleComp (unifSpec + S_out) α) :
    AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ (restrictAnsAt (spec := S_out) ansOut)
        ((liftM ((unifSpec + S_out).query (.inr sq)) : OracleComp _ _) >>= mx)) qP wEx ↔
    match s0Of sq with
    | none => ∀ a : (specAnsAt S_out ansOut).Range sq,
        AmbPrimWords s0Of ansOut w qWordsMax
          (simulateQ (restrictAnsAt (spec := S_out) ansOut) (mx a.1)) qP wEx
    | some pa =>
        let qw := wordsFor w ((BitCodec.encode pa).length + 1)
        1 ≤ qP ∧ qw ≤ qWordsMax ∧ 2 * qw ≤ 514 + wEx ∧
        ∀ a : (specAnsAt S_out ansOut).Range sq,
          AmbPrimWords s0Of ansOut w qWordsMax
            (simulateQ (restrictAnsAt (spec := S_out) ansOut) (mx a.1))
            (qP - 1) (wEx - (2 * qw - 514)) := by
  rw [sim_restrict_inr]; simp only [AmbPrimWords, OracleComp.construct_query_bind]; exact Iff.rfl

end APWBase

/-- Lifting predicate ensuring `AE.liftComp` transports `SplitQWithin` (`bW ≤ 512`) to
`AmbPrimWords` whenever `258 + wEx / 2 ≤ qWordsMax`. -/
@[expose] def AmbEnvLiftWords {ιP ιA ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (w qWordsMax : ℕ) : Prop :=
  ∀ {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (Prim + W)) α),
    bW ≤ 512 → 258 + wEx / 2 ≤ qWordsMax →
    SplitQWithin w bPrim ansW bW
      (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X) qP wEx qG →
    AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := W)) (ansBudgetSum bAmb ansW) w qWordsMax
      (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (AE.liftComp W X)) qP wEx

/-- Lifting predicate ensuring `CE.liftCoin` transports `CoinQWithin` (`bW ≤ 512`) to
`AmbPrimWords` whenever `258 + wEx / 2 ≤ qWordsMax`. -/
@[expose] def CoinTopEnvLiftWords {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (w qWordsMax : ℕ) : Prop :=
  ∀ {α : Type} {bW qP wEx : ℕ} (X : OracleComp (unifSpec + Prim) α),
    bW ≤ 512 → 258 + wEx / 2 ≤ qWordsMax →
    CoinQWithin w bPrim bW (simulateQ (restrictAnsAt (spec := Prim) bPrim) X) qP wEx →
    AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X)) qP wEx

private theorem two_mul_wordsFor_le_primCallWords {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec Prim.Domain] (w : ℕ) (bPrim : Prim.Domain → ℕ) (pq : Prim.Domain) :
    2 * wordsFor w ((BitCodec.encode pq).length + 1) ≤ primCallWords w bPrim pq := by
  unfold primCallWords
  have := wordsFor_mono w (show (BitCodec.encode pq).length + 1 ≤
    (BitCodec.encode pq).length + bPrim pq + 1 by bound_solve)
  bound_solve

private theorem ambPrimWords_of_splitQWithin {ιP ιW : Type}
    {Prim : OracleSpec.{0, 0} ιP} {W : OracleSpec.{0, 0} ιW}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansW : W.Domain → ℕ} {w qWordsMax bW qP wEx qG : ℕ} {α : Type}
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    {Y : OracleComp (unifSpec + specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)) α}
    (hSplit : SplitQWithin w bPrim ansW bW Y qP wEx qG) :
    AmbPrimWords (s0OfSum (S₀ := Prim) (G := W)) (ansBudgetSum bPrim ansW) w qWordsMax Y qP wEx := by
  induction Y using OracleComp.inductionOn generalizing qP wEx qG with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [SplitQWithin, AmbPrimWords, OracleComp.construct_query_bind] at hSplit ⊢
      rcases q with _ | (pq | _)
      · exact fun v => ih v hqMax (hSplit v)
      · dsimp only [s0OfSum]; obtain ⟨hq0, hcw, hCont⟩ := hSplit
        have := two_mul_wordsFor_le_primCallWords w bPrim pq
        exact ⟨hq0, by omega, by omega,
          fun a => ambPrimWords_mono le_rfl (by omega) (ih a (by omega) (hCont a))⟩
      · dsimp only [s0OfSum]; exact fun a => ih a hqMax (hSplit.2 a)

theorem ambEnvLiftWords_l2Adv {ιP ιW₀ : Type} (Prim : OracleSpec.{0, 0} ιP)
    (W_leaf : OracleSpec.{0, 0} ιW₀)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) (w qWordsMax : ℕ) :
    AmbEnvLiftWords (Computational.Proofs.WordRAM.Link.BankedChainStep.ambEnv_l2Adv
      Prim W_leaf bPrim bChal) w qWordsMax :=
  fun _ hbW hqMax hSplit => ambPrimWords_of_splitQWithin hbW hqMax hSplit

theorem ambEnvLiftWords_l2Coin {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) (w qWordsMax : ℕ) :
    AmbEnvLiftWords (Computational.Proofs.WordRAM.Link.BankedChainStep.ambEnv_l2Coin Prim bPrim)
      w qWordsMax :=
  fun _ hbW hqMax hSplit => ambPrimWords_of_splitQWithin hbW hqMax hSplit

theorem coinTopEnvLiftWords_l2 {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) (w qWordsMax : ℕ) :
    CoinTopEnvLiftWords
      (Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l2 Prim bPrim)
      w qWordsMax := by
  intro _ _ qP wEx X hbW hqMax hCoin
  dsimp only [Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l2]
  generalize simulateQ (restrictAnsAt (spec := Prim) bPrim) X = Y at hCoin ⊢
  induction Y using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [CoinQWithin, AmbPrimWords, OracleComp.construct_query_bind] at hCoin ⊢
      rcases q with _ | pq
      · exact fun v => ih v hqMax (hCoin v)
      · dsimp only [s0OfId]; obtain ⟨hq0, hcw, hCont⟩ := hCoin
        have := two_mul_wordsFor_le_primCallWords w bPrim pq
        exact ⟨hq0, by omega, by omega,
          fun a => ambPrimWords_mono le_rfl (by omega) (ih a (by omega) (hCont a))⟩

theorem ambPrimWords_liftGameToPrim {ι₀ ιG : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (G : OracleSpec.{0, 0} ιG)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bS₀ : S₀.Domain → ℕ) (ansG : G.Domain → ℕ) (w qWordsMax : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
        (simulateQ (liftGameToPrim S₀ G) oa)) 0 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AmbPrimWords]
  | query_bind q _ ih =>
      rcases q with u | gq
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [liftGameToPrim]
        exact (apw_unif_iff u _).2 fun r => ih r
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [liftGameToPrim]
        exact (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := G)) (.inr gq) _).2 fun a => ih a.1

private theorem wEx_step_le_qWordsMax {wEx f qF qWordsMax : ℕ} (hIF : f + 1 ≤ qF)
    (hAll : 258 + qF * wEx / 2 ≤ qWordsMax) : 258 + wEx / 2 ≤ qWordsMax := by
  have := (Nat.le_mul_of_pos_left wEx (Nat.succ_pos f)).trans (Nat.mul_le_mul_right wEx hIF)
  bound_solve

section LoopAPW
variable {ι₀ ιP ιG ιOut : Type}
  {S₀ : OracleSpec.{0, 0} ι₀} {P_spec : OracleSpec.{0, 0} ιP}
  {G_in : OracleSpec.{0, 0} ιG} {S_out : OracleSpec.{0, 0} ιOut}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec P_spec.Domain] [BitCodec (Σ q : P_spec.Domain, P_spec.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
  {s0Of : S_out.Domain → Option S₀.Domain} {bS₀ : S₀.Domain → ℕ}
  {bP : P_spec.Domain → ℕ} {ansG_in : G_in.Domain → ℕ} {ansOut : S_out.Domain → ℕ}
  {w qWordsMax : ℕ}

private theorem apw_handleLoop_gen {n_in r qStep wStep qFin wFin : ℕ}
    {qPredIn : G_in.Domain → Prop} {Inv : ℕ → RAMSnapshot r → Prop}
    (run : OracleComp (unifSpec + (S₀ + G_in)) Bool → ℕ → RAMSnapshot r →
      OracleComp (unifSpec + S_out) Bool)
    (hPure : ∀ b fuel f_inv snap, Inv f_inv snap →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run (pure b) fuel snap)) qFin wFin)
    (hUnif : ∀ u mx fuel snap,
      run ((liftM ((unifSpec + (S₀ + G_in)).query (.inl u)) : OracleComp _ _) >>= mx) fuel snap =
        (liftM ((unifSpec + S_out).query (.inl u)) : OracleComp _ _) >>= fun v => run (mx v) fuel snap)
    (hPrim : ∀ pa mx fuel snap qP wEx,
      (let qw := wordsFor w ((BitCodec.encode pa).length + 1)
       1 ≤ qP ∧ qw ≤ qWordsMax ∧ 2 * qw ≤ 514 + wEx ∧
       ∀ a : S₀.Range pa, ShortAnsAt S₀ bS₀ pa a →
         AmbPrimWords s0Of ansOut w qWordsMax
           (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run (mx a) fuel snap))
           (qP - 1) (wEx - (2 * qw - 514))) →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (run ((liftM ((unifSpec + (S₀ + G_in)).query (.inr (.inl pa))) : OracleComp _ _) >>= mx)
            fuel snap)) qP wEx)
    (hZero : ∀ gq mx f_inv snap, Inv f_inv snap →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (run ((liftM ((unifSpec + (S₀ + G_in)).query (.inr (.inr gq))) : OracleComp _ _) >>= mx)
            0 snap)) qFin wFin)
    (hStep : ∀ gq mx q_rem w_rem fuel' f_inv' snap,
      fuel' ≤ f_inv' → Inv (f_inv' + 1) snap → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a → AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn (mx a)) →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
          (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a)) q_rem w_rem) →
      (∀ a snap', ShortAnsAt G_in ansG_in gq a → Inv f_inv' snap' →
        AmbPrimWords s0Of ansOut w qWordsMax
          (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run (mx a) fuel' snap'))
          (q_rem + fuel' * qStep + qFin) (w_rem + fuel' * wStep + wFin)) →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (run ((liftM ((unifSpec + (S₀ + G_in)).query (.inr (.inr gq))) : OracleComp _ _) >>= mx)
            (fuel' + 1) snap))
        (q_rem + (fuel' + 1) * qStep + qFin) (w_rem + (fuel' + 1) * wStep + wFin)) :
    ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem w_rem fuel f_inv : ℕ) (snap : RAMSnapshot r),
      fuel ≤ f_inv → AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa) q_rem w_rem →
      Inv f_inv snap →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run oa fuel snap))
        (q_rem + fuel * qStep + qFin) (w_rem + fuel * wStep + wFin) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ snap _ _ _ hInv; exact ambPrimWords_mono (by bound_solve) (by bound_solve) (hPure b _ _ snap hInv)
  | query_bind q mx ih =>
      intro q_rem w_rem fuel f_inv snap hLe hSh hAW hInv
      rcases q with u | (pa | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        rw [hUnif]; exact (apw_unif_iff u _).2 fun r =>
          ih r q_rem w_rem fuel f_inv snap hLe (hSh r) ((apw_unif_iff u mx).1 hAW r) hInv
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        obtain ⟨hq0, hqw, h2qw, rAW⟩ :=
          (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := G_in)) (.inl pa) mx).1 hAW
        refine hPrim pa mx fuel snap _ _ ⟨by omega, hqw, by omega, fun a hShA =>
          ambPrimWords_mono (by omega) (by omega) (ih a (q_rem - 1) _ fuel f_inv snap hLe
            (hSh a hShA) (rAW ⟨a, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in pa a).2 hShA⟩) hInv)⟩
      · rcases fuel with _ | fuel'
        · exact ambPrimWords_mono (by simp) (by simp) (hZero gq mx f_inv snap hInv)
        · obtain ⟨f_inv', rfl⟩ : ∃ f_inv', f_inv = f_inv' + 1 := ⟨f_inv - 1, by omega⟩
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
          have hAW' : ∀ a, ShortAnsAt G_in ansG_in gq a →
              AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
                (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a))
                q_rem w_rem := fun a hShA =>
            ((apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := G_in)) (.inr gq) mx).1 hAW)
              ⟨a, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq a).2 hShA⟩
          exact hStep gq mx q_rem w_rem fuel' f_inv' snap (by omega) hInv hqP hgqFit hShNext hAW'
            fun a snap' hShA hInv' =>
              ih a q_rem w_rem fuel' f_inv' snap' (by omega) (hShNext a hShA) (hAW' a hShA) hInv'

omit [BitCodec (Σ q : S₀.Domain, S₀.Range q)] in
private theorem apw_step_add {qP₁ wEx₁ q_rem w_rem fuel' qStep wStep qFin wFin : ℕ} {α β : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α}
    {k : α → OracleComp (unifSpec + specAnsAt S_out ansOut) β}
    (hq1 : qP₁ = qStep) (hw1 : wEx₁ = wStep)
    (h₁ : AmbPrimWords s0Of ansOut w qWordsMax t qP₁ wEx₁)
    (h₂ : ∀ x ∈ support t, AmbPrimWords s0Of ansOut w qWordsMax (k x)
      (q_rem + fuel' * qStep + qFin) (w_rem + fuel' * wStep + wFin)) :
    AmbPrimWords s0Of ansOut w qWordsMax (t >>= k)
      (q_rem + (fuel' + 1) * qStep + qFin) (w_rem + (fuel' + 1) * wStep + wFin) := by
  subst hq1; subst hw1
  exact ambPrimWords_mono (by rw [Nat.add_mul, Nat.one_mul]; bound_solve)
    (by rw [Nat.add_mul, Nat.one_mul]; bound_solve) (ambPrimWords_bind_add h₁ h₂)

end LoopAPW

section AdvStageAPW
variable {ιP ιA ιG ιW ιOut : Type}
  {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
  {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
  {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP} {w qWordsMax : ℕ}

private theorem ambHandleLoop_ambPrimWords (hLiftW : AmbEnvLiftWords AE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {r : ℕ} {hdlP : RAMProgram r} {tStep : G_in.Domain → ℕ}
    {game : MainSecurity.GameWireCodec G_in} {cAOut : MainSecurity.WireCodec Bool}
    {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + (Prim_amb + G_out)) Bool}
    {qFuel : ℕ} {Q_step : PhaseQSpec} {qFin wFin : ℕ} {Inv : ℕ → RAMSnapshot r → Prop}
    (hbS : Q_step.bPrimWords ≤ 512) (hqMaxS : 258 + qFuel * Q_step.wPrimExtra / 2 ≤ qWordsMax)
    (hLiftSupp : ∀ {α : Type} (X : OracleComp (unifSpec + (Prim + G_out)) α),
      support (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (AE.liftComp G_out X)) ⊆
      support (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ansG_out)) X))
    (hFinW : ∀ f_inv snap, Inv f_inv snap → ∀ b,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (cont (b, snap))) qFin wFin)
    (hStep : ∀ f_inv' snap, Inv (f_inv' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      ∃ Q S memOK,
        RAMPhaseHaltsStepAt (Prim + G_out) w hdlP (tStep gq) Q S (ansBudgetSum bPrim ansG_out) memOK
          (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧ Inv f_inv' snap')
          snap (game.encQ gq) ∧
        StagePhaseQBound Prim G_out w bPrim ansG_out hdlP (tStep gq) Q_step snap (game.encQ gq)) :
    ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem w_rem fuel f_inv : ℕ)
      (snap : RAMSnapshot r),
      fuel ≤ f_inv → f_inv ≤ qFuel →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_in)) (ansBudgetSum bAmb ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa) q_rem w_rem →
      Inv f_inv snap →
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont))
        (q_rem + fuel * Q_step.qPrim + qFin) (w_rem + fuel * Q_step.wPrimExtra + wFin) :=
  fun oa q_rem w_rem fuel f_inv snap hLe hInvF hSh hAW hInv =>
  apw_handleLoop_gen (Inv := fun f s => f ≤ qFuel ∧ Inv f s)
    (qStep := Q_step.qPrim) (wStep := Q_step.wPrimExtra) (qFin := qFin) (wFin := wFin)
    (fun oa fuel snap => ambHandleLoop AE.liftComp w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont)
    (fun b _ _ snap hI => by simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW _ snap hI.2 b)
    (fun _ _ _ _ => by simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfSum (S₀ := Prim_amb) (G := G_out)) (.inl pa) _).2
        ⟨h1, h2, h3, fun a => h4 a.1 ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2)⟩)
    (fun _ _ _ snap hI => by simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW _ snap hI.2 cAOut.defaultVal)
    (fun gq _ _ _ _ f_inv' snap _ ⟨hIF, hInv⟩ hqP hgqFit _ _ hRec => by
      obtain ⟨_, _, _, hHS, hQS⟩ := hStep f_inv' snap hInv gq hqP hgqFit
      simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      refine apw_step_add rfl rfl (hLiftW _ hbS (wEx_step_le_qWordsMax hIF hqMaxS) hQS) fun p hp => ?_
      obtain ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (hLiftSupp _ hp)
      exact hRec _ p.2 (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩)
    oa q_rem w_rem fuel f_inv snap hLe hSh hAW ⟨hInvF, hInv⟩

/-- **1-Stage `ambEval1` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem step1_ambPrimWords_restrictAnsAt {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    (hLiftW : AmbEnvLiftWords AE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    {qP_sub wEx_sub : ℕ}
    (hSubW : ∀ a : aIn,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_in)) (ansBudgetSum bAmb ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (sub.comp a))
        qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hLoop := ambHandleLoop_ambPrimWords hLiftW (hdlP := R.handleP)
    (tStep := stepFuel w R.tStep R.tStepK ws.game) (game := ws.game) (cAOut := ws.cAOut)
    (cont := fun (b, snap₁) => AE.liftComp G_out
      (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (qFuel := qFuel) (Q_step := Q_step) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := Inv)
    hbS (by bound_solve) (fun X => S.hLiftSupp.1 X)
    (fun f snap hInv b => by
      obtain ⟨_, _, hQF⟩ := S.hFin f snap hInv b
      exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by bound_solve) hQF) (fun p => ws.cOut.decodeOut p.1))
    (fun f' snap hInv gq hqP hgqFit => by
      obtain ⟨hHS, _, hQS⟩ := S.hStep f' snap hInv gq hqP hgqFit; exact ⟨_, _, _, hHS, hQS⟩)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out; dsimp only [ambEval1]; rw [simulateQ_bind]
  exact ambPrimWords_mono (by bound_solve) (by bound_solve)
    (ambPrimWords_bind_add (hLiftW _ hbI (by bound_solve) hQI) fun p₀ hp₀ =>
      hLoop (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub qFuel qFuel p₀.2 le_rfl le_rfl
        (sub.hShort _) (hSubW _) (support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)).2)

/-- **Shared-Fuel 2-Stage `ambEval2Shared` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem step2Shared_ambPrimWords_restrictAnsAt {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    (hLiftW : AmbEnvLiftWords AE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    {qP_sub wEx_sub : ℕ}
    (hSubW : ∀ a : aIn,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_in)) (ansBudgetSum bAmb ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (sub.comp a))
        qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_pre.qPrim + Q_res.qPrim + qFuel * Q_post.qPrim +
        Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hFinW : ∀ snap, InvFin snap → ∀ b : Bool,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap))) Q_fin.qPrim Q_fin.wPrimExtra :=
    fun snap hIF b => by
      dsimp only [ambPostCont]; obtain ⟨_, _, hQF⟩ := S.hFin snap hIF b
      exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by bound_solve) hQF) (fun r => ws.cOut.decodeOut r.1)
  have hCDFinW : ∀ f_cd fuel₁ snap, InvPre fuel₁ snap → ∀ b : Bool,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          ((AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap
            (ws.cAOut.encode b)) >>= fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := fun _ fuel₁ snap hIPre b => by
    obtain ⟨hHC, _, hQC⟩ := S.hCD fuel₁ snap hIPre b; rw [bind_assoc, simulateQ_bind]
    exact ambPrimWords_bind_add (hLiftW _ hbC (by bound_solve) hQC) fun p hp => by
      simp only [pure_bind, ambStage2Cont]
      exact hFinW p.2 (support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)) b
  have hPostLoop := ambHandleLoop_ambPrimWords hLiftW (hdlP := R.handlePostP)
    (tStep := stepFuel w R.tPost R.tPostK ws.game) (game := ws.game) (cAOut := ws.cAOut)
    (cont := ambPostCont AE.liftComp R w RAMMacros.none ws)
    (qFuel := qFuel) (Q_step := Q_post) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := InvPost)
    hbPo (by bound_solve) (fun X => S.hLiftSupp.1 X) (fun f snap hIP b => hFinW snap (S.hPostFin f snap hIP) b)
    (fun f' snap hIP gq hqP hgqFit => by
      obtain ⟨hHP, _, hQP0⟩ := S.hPost f' snap hIP gq hqP hgqFit; exact ⟨_, _, _, hHP, hQP0⟩)
  have hPreLoop := apw_handleLoop_gen (S_out := Prim_amb + G_out)
    (s0Of := s0OfSum (S₀ := Prim_amb) (G := G_out)) (bS₀ := bAmb) (ansG_in := ansG_in)
    (ansOut := ansBudgetSum bAmb ansG_out) (w := w) (qWordsMax := qWordsMax) (n_in := n_in)
    (qPredIn := qPredIn) (Inv := fun f s => f ≤ qFuel ∧ InvPre f s)
    (qStep := Q_pre.qPrim) (wStep := Q_pre.wPrimExtra)
    (qFin := Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
    (wFin := Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
    (fun oa fuel₁ snap => ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>=
      fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2)
    (fun b fuel₁ _ snap hI => by
      simp only [ambStage1LoopShared, OracleComp.construct_pure]
      exact ambPrimWords_mono (by bound_solve) (by bound_solve) (hCDFinW fuel₁ _ snap hI.2 b))
    (fun _ _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfSum (S₀ := Prim_amb) (G := G_out)) (.inl pa) _).2
        ⟨h1, h2, h3, fun a => h4 a.1 ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2)⟩)
    (fun _ _ _ snap hI => by
      simp only [ambStage1LoopShared, OracleComp.construct_query_bind]
      exact ambPrimWords_mono (by bound_solve) (by bound_solve) (hCDFinW 0 _ snap hI.2 ws.cAOut.defaultVal))
    (fun gq _ q_rem w_rem fuel₁' _ snap hLe ⟨hIF, hIPre⟩ hqP hgqFit hShNext hAW' hRec => by
      obtain ⟨hHPre, _, hQPre⟩ := S.hPre _ snap hIPre gq hqP hgqFit
      simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      refine apw_step_add rfl rfl (hLiftW _ hbPr (wEx_step_le_qWordsMax hIF (by bound_solve)) hQPre) fun p hp => ?_
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (S.hLiftSupp.1 _ hp)
      rcases p with ⟨_ | ⟨hd, _⟩, snap'⟩
      · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
        exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) ⟨by omega, hInv'⟩
      · cases hd
        · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
          exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩
        · obtain ⟨hHRes, _, hQRes⟩ := hPostP; rw [S.hIn2Enc] at hHRes hQRes
          simp only [pure_bind, ambStage2Cont, S.hIn2Enc]; rw [simulateQ_bind]
          have hB := ambPrimWords_bind_add (hLiftW _ hbR (by bound_solve) hQRes) fun pr hpr => by
            obtain ⟨hLen, hSig, hIPost₁⟩ :=
              support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
            have hShA := shortAnsAt_of_pair_encode_append hLen hSig
            exact hPostLoop _ q_rem w_rem fuel₁' qFuel pr.2 (by omega) le_rfl
              (hShNext _ hShA) (hAW' _ hShA) hIPost₁
          have hQPo := Nat.mul_le_mul_right Q_post.qPrim (by omega : fuel₁' ≤ qFuel)
          have hWPo := Nat.mul_le_mul_right Q_post.wPrimExtra (by omega : fuel₁' ≤ qFuel)
          exact ambPrimWords_mono (by bound_solve) (by bound_solve) hB)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out; dsimp only [ambEval2Shared]; rw [simulateQ_bind]
  exact ambPrimWords_mono (by bound_solve) (by bound_solve)
    (ambPrimWords_bind_add (hLiftW _ hbI (by bound_solve) hQI) fun p₀ hp₀ =>
      hPreLoop (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub qFuel qFuel p₀.2 le_rfl
        (sub.hShort _) (hSubW _)
        ⟨le_rfl, (support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)).2⟩)

end AdvStageAPW

section CoinStageAPW
variable {ιP ι₀ ιG : Type}
  {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  {CE : CoinTopEnv Prim bPrim S₀ bS₀} {w qWordsMax : ℕ}

private theorem support_restrictAnsAt_liftCoin_subset' (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {α : Type} (X : OracleComp (unifSpec + Prim) α) :
    support (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X)) ⊆
      support (simulateQ (restrictAnsAt (spec := Prim) bPrim) X) := by
  rw [CE.restrict_liftCoin_eq X]; generalize simulateQ (restrictAnsAt (spec := Prim) bPrim) X = Y
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih =>
      intro _ hz; rw [simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨r, _, hz'⟩ := hz; exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ih r hz'⟩

private theorem ambCoinHandleLoop_ambPrimWords (hLiftW : CoinTopEnvLiftWords CE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop} {r : ℕ}
    {hdlP : RAMProgram r} {tStep : G_in.Domain → ℕ}
    {game : MainSecurity.GameWireCodec G_in} {cAOut : MainSecurity.WireCodec Bool}
    {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + S₀) Bool}
    {qFuel : ℕ} {Q_step : CoinPhaseQSpec} {qFin wFin : ℕ} {Inv : ℕ → RAMSnapshot r → Prop}
    (hbS : Q_step.bPrimWords ≤ 512) (hqMaxS : 258 + qFuel * Q_step.wPrimExtra / 2 ≤ qWordsMax)
    (hFinW : ∀ fuel snap, Inv fuel snap → ∀ b,
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (cont (b, snap))) qFin wFin)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      ∃ Q S memOK,
        RAMPhaseHaltsStepAt Prim w hdlP (tStep gq) Q S bPrim memOK
          (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧ Inv fuel' snap')
          snap (game.encQ gq) ∧
        CoinPhaseQBound Prim w bPrim hdlP (tStep gq) Q_step snap (game.encQ gq)) :
    ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem w_rem fuel : ℕ) (snap : RAMSnapshot r),
      fuel ≤ qFuel → AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa) q_rem w_rem →
      Inv fuel snap →
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont))
        (q_rem + fuel * Q_step.qPrim + qFin) (w_rem + fuel * Q_step.wPrimExtra + wFin) :=
  fun oa q_rem w_rem fuel snap hFLe hSh hAW hInv =>
  apw_handleLoop_gen (s0Of := s0OfId (S₀ := S₀)) (Inv := fun f s => f ≤ qFuel ∧ Inv f s)
    (qStep := Q_step.qPrim) (wStep := Q_step.wPrimExtra) (qFin := qFin) (wFin := wFin)
    (fun oa fuel snap => ambCoinHandleLoop CE.liftCoin w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont)
    (fun b _ _ snap hI => by simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW _ snap hI.2 b)
    (fun _ _ _ _ => by simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfId (S₀ := S₀)) pa _).2 ⟨h1, h2, h3, fun a => h4 a.1 a.2⟩)
    (fun _ _ _ snap hI => by simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW _ snap hI.2 cAOut.defaultVal)
    (fun gq _ _ _ _ _ snap _ ⟨hIF, hInv⟩ hqP hgqFit _ _ hRec => by
      obtain ⟨_, _, _, hHS, hQS⟩ := hStep _ snap hInv gq hgqFit hqP
      simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      refine apw_step_add rfl rfl (hLiftW _ hbS (wEx_step_le_qWordsMax hIF hqMaxS) hQS) fun p hp => ?_
      obtain ⟨hLen, hSig, hInv'⟩ :=
        support_restrictAnsAt_evalRAMPhase_of_halts hHS p (support_restrictAnsAt_liftCoin_subset' CE _ hp)
      exact hRec _ p.2 (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩)
    oa q_rem w_rem fuel fuel snap le_rfl hSh hAW ⟨hFLe, hInv⟩

/-- **1-Stage `ambCoinEval1` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem coin1_ambPrimWords_restrictAnsAt {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    (hLiftW : CoinTopEnvLiftWords CE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx, AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in Prim T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec} {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ()))
      qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hLoop := ambCoinHandleLoop_ambPrimWords hLiftW (hdlP := R.handleP)
    (tStep := stepFuel w R.tStep R.tStepK ws.game) (game := ws.game) (cAOut := ws.cAOut)
    (cont := fun (b, snap₁) => CE.liftCoin
      (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (qFuel := qFuel) (Q_step := Q_step) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := Inv o)
    hbS (by bound_solve)
    (fun fuel snap hInv b => by
      dsimp only; rw [S.hAOutEnc b]; obtain ⟨_, _, hQF⟩ := S.hFin o fuel snap hInv b
      exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by bound_solve) hQF) (fun p => ws.cOut.decodeOut p.1))
    (fun fuel' snap hInv gq hgqFit hqP => by
      obtain ⟨hHS, _, hQS⟩ := S.hStep o fuel' snap hInv gq hgqFit hqP; exact ⟨_, _, _, hHS, hQS⟩)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc; dsimp only [ambCoinEval1]; rw [simulateQ_bind]
  exact ambPrimWords_mono (by bound_solve) (by bound_solve)
    (ambPrimWords_bind_add (hLiftW _ hbI (by bound_solve) hQI) fun p₀ hp₀ =>
      hLoop _ qP_sub wEx_sub qFuel p₀.2 le_rfl ((sub o).hShort ()) hSubW
        (support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_subset' CE _ hp₀)))

/-- **2-Stage `ambCoinEval2` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem coin2_ambPrimWords_restrictAnsAt {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    (hLiftW : CoinTopEnvLiftWords CE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx, AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ()))
      qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
      (qP_sub + (Q_init.qPrim + qFuel₁ * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim +
        Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hFinW : ∀ snap, InvFin o snap → ∀ b : Bool,
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap
            (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        Q_fin.qPrim Q_fin.wPrimExtra := fun snap hIF b => by
    rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]; obtain ⟨_, _, hQF⟩ := S.hFin o snap hIF b
    exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by bound_solve) hQF) (fun p => ws.cOut.decodeOut p.1)
  have hCDFinW : ∀ fuel₁ snap, InvPre o fuel₁ snap → ∀ b : Bool,
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD snap
            (ws.cAOut.encode b)) >>= fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := fun fuel₁ snap hIPre b => by
    rw [S.hAOutEnc b]; obtain ⟨hHC, _, hQC⟩ := S.hCD o fuel₁ snap hIPre b; rw [bind_assoc, simulateQ_bind]
    exact ambPrimWords_bind_add (hLiftW _ hbC (by bound_solve) hQC) fun p hp => by
      simp only [pure_bind, ambCoinEval2Cont]
      exact hFinW p.2 (support_restrictAnsAt_evalRAMPhase_of_halts hHC p
        (support_restrictAnsAt_liftCoin_subset' CE _ hp)) b
  have hPostLoop := ambCoinHandleLoop_ambPrimWords hLiftW (hdlP := R.handlePostP)
    (tStep := stepFuel w R.tPost R.tPostK ws.game) (game := ws.game) (cAOut := ws.cAOut)
    (cont := fun (b, snap₂) => CE.liftCoin
      (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂
        (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (qFuel := qFuel₂) (Q_step := Q_post) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := InvPost o)
    hbPo (by bound_solve) (fun fuel₂ snap hIP b => hFinW snap (S.hPostFin o fuel₂ snap hIP) b)
    (fun fuel₂' snap hIP gq hgqFit hqP => by
      obtain ⟨hHP, _, hQP0⟩ := S.hPost o fuel₂' snap hIP gq hgqFit hqP; exact ⟨_, _, _, hHP, hQP0⟩)
  have hPreLoop := apw_handleLoop_gen (S_out := S₀) (s0Of := s0OfId (S₀ := S₀))
    (bS₀ := bS₀) (ansG_in := ansG_in) (ansOut := bS₀) (w := w) (qWordsMax := qWordsMax) (n_in := n_in)
    (qPredIn := qPredIn) (Inv := fun f s => f ≤ qFuel₁ ∧ InvPre o f s)
    (qStep := Q_pre.qPrim) (wStep := Q_pre.wPrimExtra)
    (qFin := Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
    (wFin := Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
    (fun oa fuel₁ snap => ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>=
      ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂)
    (fun b _ _ snap hI => by
      simp only [ambCoinStage1Loop, OracleComp.construct_pure]
      exact ambPrimWords_mono (by bound_solve) (by bound_solve) (hCDFinW _ snap hI.2 b))
    (fun _ _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfId (S₀ := S₀)) pa _).2 ⟨h1, h2, h3, fun a => h4 a.1 a.2⟩)
    (fun _ _ _ snap hI => by
      simp only [ambCoinStage1Loop, OracleComp.construct_query_bind]
      exact ambPrimWords_mono (by bound_solve) (by bound_solve) (hCDFinW _ snap hI.2 ws.cAOut.defaultVal))
    (fun gq _ q_rem w_rem _ _ snap _ ⟨hIF, hIPre⟩ hqP hgqFit hShNext hAW' hRec => by
      obtain ⟨hHPre, _, hQPre⟩ := S.hPre o _ snap hIPre gq hgqFit hqP
      simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      refine apw_step_add rfl rfl (hLiftW _ hbPr (wEx_step_le_qWordsMax hIF (by bound_solve)) hQPre) fun p hp => ?_
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p
        (support_restrictAnsAt_liftCoin_subset' CE _ hp)
      rcases p with ⟨_ | ⟨hd, _⟩, snap'⟩
      · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
        exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) ⟨by omega, hInv'⟩
      · cases hd
        · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
          exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩
        · obtain ⟨hHRes, _, hQRes⟩ := hPostP
          simp only [pure_bind, ambCoinEval2Cont]; rw [simulateQ_bind]
          have hB := ambPrimWords_bind_add (hLiftW _ hbR (by bound_solve) hQRes) fun pr hpr => by
            obtain ⟨hLen, hSig, hIPost₁⟩ :=
              support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr
                (support_restrictAnsAt_liftCoin_subset' CE _ hpr)
            have hShA := shortAnsAt_of_pair_encode_append hLen hSig
            exact hPostLoop _ q_rem w_rem qFuel₂ pr.2 le_rfl (hShNext _ hShA) (hAW' _ hShA) hIPost₁
          exact ambPrimWords_mono (by bound_solve) (by bound_solve) hB)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc; dsimp only [ambCoinEval2]; rw [simulateQ_bind]
  exact ambPrimWords_mono (by bound_solve) (by bound_solve)
    (ambPrimWords_bind_add (hLiftW _ hbI (by bound_solve) hQI) fun p₀ hp₀ =>
      hPreLoop _ qP_sub wEx_sub qFuel₁ qFuel₁ p₀.2 le_rfl ((sub o).hShort ()) hSubW
        ⟨le_rfl, support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀
          (support_restrictAnsAt_liftCoin_subset' CE _ hp₀)⟩)

end CoinStageAPW

/-- `capInrChal` preserves `AmbPrimWords` (replacing halted challenger branches by `pure false`). -/
theorem ambPrimWords_capInrChal {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {bChal : W_leaf.Domain → ℕ} {w qWordsMax qP wEx : ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (h : AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf)) (ansBudgetSum bS₀ bChal) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) X) qP wEx) :
    AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf)) (ansBudgetSum bS₀ bChal) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (capInrChal q_chal X)) qP wEx := by
  induction X using OracleComp.inductionOn generalizing q_chal qP wEx with
  | pure _ => dsimp only [capInrChal]; simp only [OracleComp.construct_pure, simulateQ_pure]; trivial
  | query_bind q mx ih =>
      rcases q with u | (pa | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind]
        exact (apw_unif_iff u _).2 fun r => ih r q_chal ((apw_unif_iff u mx).1 h r)
      · simp only [capInrChal, OracleComp.construct_query_bind]
        obtain ⟨h1, h2, h3, h4⟩ := (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inl pa) mx).1 h
        exact (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inl pa) _).2
          ⟨h1, h2, h3, fun a => ih a.1 q_chal (h4 a)⟩
      · rcases q_chal with _ | q'
        · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_pure]; trivial
        · simp only [capInrChal, OracleComp.construct_query_bind]
          exact (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inr wq) _).2 fun a =>
            ih a.1 q' ((apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inr wq) mx).1 h a)

private theorem compGuardBudget_of_ambPrimWords_gen {ι₀ ιOut : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    (clsP isScanned : S_out.Domain → Bool)
    (hCls : ∀ sq, match s0Of sq with
      | none => clsP sq = false
      | some pa => clsP sq = true ∧ (BitCodec.encode sq).length ≤ (BitCodec.encode pa).length + 1)
    {w qWordsMax qP wEx : ℕ} (hw : 0 < w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α}
    (h : AmbPrimWords s0Of ansOut w qWordsMax t qP wEx) :
    CompGuardBudget clsP isScanned (w * qWordsMax) w t (2885 * qP + 3 * wEx) := by
  induction t using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [AmbPrimWords, CompGuardBudget, OracleComp.construct_query_bind] at h ⊢
      rcases q with _ | sq
      · exact fun v => ih v (h v)
      · have hc := hCls sq
        cases hS : s0Of sq with
        | none => simp only [hS] at h hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact fun a => ih a (h a)
        | some pa =>
            simp only [hS] at h hc; simp only [hc.1, ↓reduceIte]
            obtain ⟨hq0, hqw, h2qw, hCont⟩ := h
            have hLenLe : (BitCodec.encode pa).length + 1 ≤ w * qWordsMax := by
              unfold wordsFor at hqw; simp only [show ¬ w = 0 by omega, ↓reduceIte] at hqw
              have := Nat.div_add_mod ((BitCodec.encode pa).length + 1 + w - 1) w
              have := Nat.mod_lt ((BitCodec.encode pa).length + 1 + w - 1) hw
              have := Nat.mul_le_mul_left w hqw; omega
            have hWfLe := wordsFor_mono w hc.2
            have hStepLe : guardStepCost isScanned w sq ≤
                2885 + 3 * (2 * wordsFor w ((BitCodec.encode pa).length + 1) - 514) := by
              unfold guardStepCost; split_ifs <;> omega
            exact ⟨hc.2.trans hLenLe, by omega, fun a => compGuardBudget_mono (by omega) (ih a (hCont a))⟩

theorem compGuardBudget_of_ambPrimWords_adv {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (isScanned : (S₀ + W_leaf).Domain → Bool)
    {w qWordsMax qP wEx : ℕ} (hw : 0 < w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) α}
    (h : AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf)) (ansBudgetSum bS₀ bChal) w qWordsMax t qP wEx) :
    CompGuardBudget (clsPredTwoSum 0) isScanned (w * qWordsMax) w t (2885 * qP + 3 * wEx) :=
  compGuardBudget_of_ambPrimWords_gen (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf))
    (clsPredTwoSum 0) isScanned
    (fun q => match q with
      | .inl pa => ⟨rfl, by change (false :: BitCodec.encode pa).length ≤ _; simp⟩
      | .inr _ => rfl) hw h

theorem compGuardBudget_of_ambPrimWords_coin {ι₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ} (isScanned : S₀.Domain → Bool)
    {w qWordsMax qP wEx : ℕ} (hw : 0 < w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt S₀ bS₀) α}
    (h : AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax t qP wEx) :
    CompGuardBudget (clsPredOne 0) isScanned (w * qWordsMax) w t (2885 * qP + 3 * wEx) :=
  compGuardBudget_of_ambPrimWords_gen (clsPredOne 0) isScanned
    (fun _ => by dsimp only [s0OfId]; exact ⟨rfl, Nat.le_succ _⟩) hw h

end AmbPrimWordsPropagation

/-! ## §4. Universal Guard Fit & Time-Slack Closer -/

section GuardBudgetArithmetic

@[expose] def guardQWordsMax (ℓ qep qInst n : ℕ) : ℕ :=
  258 + 32 * sessionCostSum ℓ qep qInst + 3 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))

@[expose] def guardQLenMax (w ℓ qep qInst n : ℕ) : ℕ :=
  w * guardQWordsMax ℓ qep qInst n

@[expose] def guardChainB0 (ℓ qep qInst n B_exec : ℕ) : ℕ :=
  B_exec + (2885 * (3 * sessionCostSum ℓ qep qInst) +
    3 * (192 * sessionCostSum ℓ qep qInst + 32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))))

private theorem wordsFor_mul_add_le {w M R : ℕ} (hw : 0 < w) :
    wordsFor w (w * M + R) ≤ M + wordsFor w R := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
  rw [show w * M + R + w - 1 = (R + w - 1) + M * w by rw [Nat.mul_comm w M]; omega,
    Nat.add_mul_div_right _ _ hw]; omega

/-- **Universal Guard Fit & Slack Theorem (`chainGuard_fits_and_slack_le`):**
discharges `qWordsMax` phase sufficiency, `26 * ℓ + 20000 < 2 ^ w`, `hAbortFit` across all
`o < 15 * bankSz w`, and `guardChainB0 + abortOnceCost ≤ 16384 * C_S + 150 * X + 2 ^ 21`. -/
theorem chainGuard_fits_and_slack_le {w ℓ qep q qInst T_base n B_exec : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hBExec : B_exec ≤ 6800 * sessionCostSum ℓ qep qInst +
      25 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))) :
    let K_q := guardQWordsMax ℓ qep qInst n
    let qLen := guardQLenMax w ℓ qep qInst n
    (∀ {c_map qF n_red : ℕ}, c_map ≤ sessionCostSum ℓ qep qInst →
      qF ≤ q + 2 → n_red ≤ sessionIOBound ℓ qep n →
      258 + (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) / 2 ≤ K_q) ∧
    26 * ℓ + 20000 < 2 ^ w ∧
    (∀ o < 15 * bankSz w,
      Fits w (3 * qLen + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLen + 9 * ℓ + 2 ^ 23 + 8))) ∧
    guardChainB0 ℓ qep qInst n B_exec + abortOnceCost w ℓ qLen ≤
      16384 * sessionCostSum ℓ qep qInst +
        150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21 := by
  intro K_q qLen; obtain ⟨hw64, hw192⟩ := hWin; have hw0 : 0 < w := by omega
  have hTHParts : 1572864 * sessionCostSum ℓ qep qInst +
      16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 ≤
      sessionTimeH ℓ qep qInst T_base n := by
    unfold sessionTimeH sessionStepTimeMax sessionPrimCap ramTime linkOverhead ramTimeK ramQueryIOK ramTime0
    dsimp only; rw [show qInst + 2 + 1 = qInst + 3 by omega]
    generalize sessionCostSum ℓ qep qInst = C_S
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X; clear * -; omega
  have hBankPow : 16 * bankSz w = 2 ^ w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add, show 4 + (w - 4) = w by omega]
  have hTHLtBank : sessionTimeH ℓ qep qInst T_base n < bankSz w := by
    have hPowW : (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) < 2 ^ w :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hW)
    have h1 : 16 * sessionTimeH ℓ qep qInst T_base n < 16 * bankSz w := by
      rw [hBankPow]
      exact lt_trans
        (lt_of_lt_of_le (by omega : 16 * sessionTimeH ℓ qep qInst T_base n <
            16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1)
          (Nat.le_mul_of_pos_right _ (by omega)))
        hPowW
    omega
  clear hW
  have hWfQLen : wordsFor w qLen = K_q := by
    unfold wordsFor qLen guardQLenMax; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    rw [show w * K_q + w - 1 = (w - 1) + K_q * w by rw [Nat.mul_comm w K_q]; omega,
      Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have h64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hWf3 : wordsFor w (3 * qLen + 9 * ℓ + 2 ^ 23 + 8) ≤ 3 * K_q + 300000 := by
    rw [show 3 * qLen + 9 * ℓ + 2 ^ 23 + 8 = w * (3 * K_q) + (9 * ℓ + 2 ^ 23 + 8) by
      dsimp only [qLen, K_q]; unfold guardQLenMax; ring]
    have h1 := wordsFor_mul_add_le (w := w) (M := 3 * K_q) (R := 9 * ℓ + 2 ^ 23 + 8) hw0
    have h2 := wordsFor_le_div64_add_two hw64 (9 * ℓ + 2 ^ 23 + 8)
    have hDivLt : (9 * ℓ + 2 ^ 23 + 8) / 64 < 299998 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64), h23]; omega
    exact h1.trans (Nat.add_le_add_left (h2.trans (by omega)) _)
  have hCSBig : 900000000 ≤ sessionCostSum ℓ qep qInst := by
    have hR : 102404096 * (qInst + 3) ^ 2 ≤ ratchetCostBudgetA (qInst + 2) (qep + 1) := by
      unfold ratchetCostBudgetA
      rw [show 102404096 * (qInst + 3) ^ 2 = 2 ^ 12 * (qInst + 2 + 1) ^ 2 * 25001 by ring]
      exact Nat.mul_le_mul_left _
        (by unfold maxForwardJumps; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) 25000)
    have hA : 1024 * (qInst + 3) ^ 2 ≤ ratchetFsAdapterBudgetA (qInst + 2) (qep + 1) := by
      unfold ratchetFsAdapterBudgetA
      rw [show 1024 * (qInst + 3) ^ 2 = 2 ^ 10 * (qInst + 2 + 1) ^ 2 by ring]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have hCSPos : 102405120 * (qInst + 3) ^ 2 ≤ sessionCostSum ℓ qep qInst := by
      rw [show 102405120 * (qInst + 3) ^ 2 = 102404096 * (qInst + 3) ^ 2 + 1024 * (qInst + 3) ^ 2 by ring]
      unfold sessionCostSum
      exact (Nat.add_le_add hR hA).trans
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have hMul9 := Nat.mul_le_mul_left 102405120 (show 9 ≤ (qInst + 3) ^ 2 by nlinarith)
    exact le_trans (by norm_num) (hMul9.trans hCSPos)
  have hW3 : 3 * qLen ≤ 576 * K_q := by
    dsimp only [qLen, K_q]; unfold guardQLenMax
    rw [show 3 * (w * guardQWordsMax ℓ qep qInst n) = (3 * w) * guardQWordsMax ℓ qep qInst n by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨fun {c_map qF n_red} hc hqF hnR => ?_, lt_of_lt_of_le (by rw [h64]; omega)
      (Nat.pow_le_pow_right (by decide) hw64), fun o ho => ?_, ?_⟩
  · have hMul := Nat.mul_le_mul (show qF + 1 ≤ qInst + 3 by omega)
      (show n_red + 1 ≤ sessionIOBound ℓ qep n + 1 by omega)
    dsimp only [K_q]; unfold guardQWordsMax
    generalize sessionCostSum ℓ qep qInst = C_S at hc ⊢
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X at hMul ⊢
    clear * - hc hMul; omega
  · dsimp only [K_q] at hW3 hWf3; unfold guardQWordsMax at hW3 hWf3
    unfold Fits; rw [← hBankPow, h23]; rw [h23] at hWf3
    generalize sessionCostSum ℓ qep qInst = C_S at hTHParts hCSBig hW3 hWf3 ⊢
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X at hTHParts hW3 hWf3 ⊢
    clear * - hℓ hTHParts hTHLtBank ho hCSBig hW3 hWf3; omega
  · unfold abortOnceCost guardChainB0; rw [hWfQLen, h21]
    dsimp only [K_q] at hWf3 ⊢; unfold guardQWordsMax at hWf3 ⊢
    generalize sessionCostSum ℓ qep qInst = C_S at hBExec hWf3 ⊢
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X at hBExec hWf3 ⊢
    clear * - hBExec hWf3; omega

end GuardBudgetArithmetic

end Computational.Proofs.WordRAM.Session.SessChainGuardBridge
