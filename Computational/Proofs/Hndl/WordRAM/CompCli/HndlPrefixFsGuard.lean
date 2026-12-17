/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import smDefaultResp appears in public theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import emb8, proj8, s0..s7, shiftLift8 appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import PureExec appears in public theorems
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose -- proof-setup: allow-public-import flatPrefixQBufOK2 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessHonestAns appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import ramRunHaltsFlat, RAMPhaseHaltsFlat appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst -- proof-setup: allow-public-import MPrimSessHonestBoth appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight appears in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Hardware Query-Site Forward-Secrecy Guard for Stage-2 Prefix Wrapper (`HndlPrefixFsGuard`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).

Rewrites every `.query ptr len outR outLen` instruction of a `RAMProgram r` into a jump to a
70-instruction per-query trampoline (`fsGuardTrampoline`) using fresh scratch registers `s0..s7`:
* `s6`: per-`handlePostP` call flag (`0` → `1` on the first `SessGA` query; a second `SessGA`
  query jumps to the 2-instruction `[]` abort stub `fsGuardAbortStub`).
* `s7`: persistent across Stage-2 `handlePostP` calls (`0` at Stage-2 entry; set to `1`
  whenever a `SessGA.corr P` oracle answer has bit 3 = `1`, i.e., `ans = some st`).
* When `s7 = 1` and the wrapped program attempts a non-`corr` `SessGA` query (`bit 0 = 1`,
  `bit 1 = 0`), the trampoline synthesizes `BitCodec.encode ⟨q, none⟩ = BitCodec.encode q ++ [false]`
  in-place into `mem[outR..]` and `regs[outLen] := len + 1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep ShortAnsAt ansBudgetSum natFieldBits natToBits packBits ramInstrBits
  ramLoad ramProgramBits ramStep ramStepWithin restrictAnsAt supportAnsAt unpackWords wordsFor
  writeWords)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open Computational.Proofs.Hndl.CompCli.Defs (smDefaultResp)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (advHaltSitesAux_append
  advHaltSitesAux_len_shift advQuerySitesAux_append advQuerySitesAux_len_shift emb8 emb8_injective
  getD_unpackWords packBits_getD_lt_two_pow proj8Data s0 s1 s2 s3 s4 s5 s6 s7 shiftLift8
  shiftLift8_haltSites_len shiftLift8_instrSum_le shiftLift8_length shiftLift8_querySites_len
  shiftLiftInstr8 testBit_packBits_getD)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec pureExec_bin
  pureExec_branch_eq pureExec_branch_lt pureExec_const pureExec_jump pureExec_runPureSeq
  pureSeqOK pureSeqStep pureSeqStepOK runPureSeq)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (sessNoneDflt
  sessNoneDflt_honest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length packBits_mem_lt
  unpackWords_length writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. Universal Word-Width Data Invariant (`RAMDataFits`) -/

section RamDataFits

/-- Every register and memory cell fits in `w` bits (`< 2 ^ w`). -/
@[expose] def RAMDataFits {r : ℕ} (w : ℕ) (d : RAMData r) : Prop :=
  (∀ i : Fin r, Fits w (d.regs i)) ∧ (∀ a : ℕ, Fits w (d.mem a))

theorem ramDataFits_empty {r w : ℕ} :
    RAMDataFits w (RAMSnapshot.empty r).data :=
  ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩

theorem ramDataFits_set {r w : ℕ} {d : RAMData r} (h : RAMDataFits w d) (i : Fin r) {v : ℕ}
    (hv : Fits w v) : RAMDataFits w (d.set i v) := by
  refine ⟨fun j => ?_, h.2⟩
  dsimp only [RAMData.set]
  by_cases hj : j = i
  · subst hj; simpa using hv
  · simp [Function.update, hj, h.1 j]

theorem ramDataFits_writeWords {r w : ℕ} {regs : Fin r → ℕ} {mem : ℕ → ℕ}
    (hR : ∀ i, Fits w (regs i)) (hM : ∀ a, Fits w (mem a))
    (base : ℕ) {ws : List ℕ} (hW : ∀ u ∈ ws, Fits w u) :
    RAMDataFits w ⟨regs, writeWords mem base ws⟩ := by
  refine ⟨hR, fun a => ?_⟩
  dsimp only
  by_cases ha : base ≤ a ∧ a < base + ws.length
  · have hj : a - base < ws.length := by omega
    rw [show a = base + (a - base) by omega, writeWords_in mem base ws (a - base) hj]
    exact hW _ (List.getElem_mem hj)
  · rw [writeWords_out mem base ws a (by omega)]
    exact hM a

theorem ramDataFits_ramLoad {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (hD : RAMDataFits w snap.data) (hLoad : ramLoad w snap bs = some c) :
    RAMDataFits w c.data := by
  unfold ramLoad at hLoad; dsimp only at hLoad
  split_ifs at hLoad with hFit
  cases hLoad
  refine ramDataFits_writeWords hD.1 hD.2 0 fun u hu => ?_
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hFit.1
  · exact packBits_mem_lt bs hu

private def ramStepFits {r : ℕ} (w : ℕ) : RAMStep r → Prop
  | .fault => True
  | .halt _ c' => RAMDataFits w c'.data
  | .next c' => RAMDataFits w c'.data

theorem ramDataFits_ramStepWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c : RAMCfg r}
    (hD : RAMDataFits w c.data) :
    ∀ {st : RAMStep r},
      st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) →
      match st with
      | .fault => True
      | .halt _ c' => RAMDataFits w c'.data
      | .next c' => RAMDataFits w c'.data := by
  intro st hst
  have hPure : ∀ {st0 : RAMStep r} {x : RAMStep r},
      x ∈ support (simulateQ (restrictAnsAt (spec := W) ansW) (pure st0)) → x = st0 := fun h => by
    simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using h
  have hCheck : ∀ {st0 : RAMStep r}, ramStepFits w st0 →
      st ∈ supportAnsAt (spec := W) ansW
        (match st0 with
          | .next c' => if c'.time ≤ maxTime then pure (.next c') else pure .fault
          | .halt out c' => if c'.time ≤ maxTime then pure (.halt out c') else pure .fault
          | .fault => pure .fault) →
      ramStepFits w st := by
    intro st0 h0 hfin
    cases st0 with
    | fault => rw [hPure hfin]; trivial
    | halt _ _ | next _ =>
        dsimp only at h0 hfin; split_ifs at hfin <;> (rw [hPure hfin]; first | exact h0 | trivial)
  unfold ramStepWithin at hst
  cases hpc : p[c.pc]? with
  | none => rw [hpc] at hst; rw [hPure hst]; trivial
  | some ins =>
      rw [hpc] at hst; dsimp only at hst
      split_ifs at hst with hPre
      · simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
        obtain ⟨st0, hst0, hFin⟩ := hst
        refine hCheck ?_ hFin
        cases ins with
        | const d v | bin _ d _ _ =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 with hf <;> (rw [hPure hst0]; first | exact ramDataFits_set hD d hf | trivial)
        | copy d s => simp only [ramStep, hpc] at hst0; rw [hPure hst0]; exact ramDataFits_set hD d (hD.1 s)
        | load d a => simp only [ramStep, hpc] at hst0; rw [hPure hst0]; exact ramDataFits_set hD d (hD.2 (c.data.regs a))
        | store a s =>
            simp only [ramStep, hpc] at hst0; rw [hPure hst0]
            refine ⟨hD.1, fun x => ?_⟩
            by_cases hx : x = c.data.regs a
            · subst hx; simpa using hD.1 s
            · simp [Function.update, hx, hD.2 x]
        | jump _ | branch _ _ => simp only [ramStep, hpc] at hst0; rw [hPure hst0]; exact hD
        | rand d _ =>
            simp only [ramStep, hpc, simulateQ_bind, mem_support_bind_iff] at hst0
            obtain ⟨_, _, hv⟩ := hst0
            split_ifs at hv with hf <;> (rw [hPure hv]; first | exact ramDataFits_set hD d hf | trivial)
        | query ptr len outR outLen =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 with hFA
            · cases hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none => rw [hDec] at hst0; rw [hPure hst0]; trivial
              | some _ =>
                  rw [hDec] at hst0; simp only [simulateQ_bind, mem_support_bind_iff] at hst0
                  obtain ⟨_, _, hans⟩ := hst0
                  split_ifs at hans with hFB <;> rw [hPure hans]
                  · exact ramDataFits_set
                      (ramDataFits_writeWords hD.1 hD.2 (c.data.regs outR) (fun _ hu => packBits_mem_lt _ hu))
                      outLen hFB.1
                  · trivial
            · rw [hPure hst0]; trivial
        | «macro» _ _ _ _ _ =>
            simp only [ramStep, hpc, RAMMacros.none] at hst0
            split_ifs at hst0 <;> (rw [hPure hst0]; trivial)
        | halt _ _ =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 <;> (rw [hPure hst0]; first | exact hD | trivial)
      · rw [hPure hst]; trivial

/-- Any `PureExec` trace preserves `RAMDataFits w`. -/
theorem ramDataFits_of_pureExec {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ c₁ : RAMCfg r} (h : PureExec w T S memOK p k c₀ c₁) (hD : RAMDataFits w c₀.data) :
    RAMDataFits w c₁.data := by
  induction h with
  | refl _ => exact hD
  | step _ _ _ _ _ hDet _ ih =>
      exact ih (ramDataFits_ramStepWithin (W := SessGA 0) (ansW := fun _ => 0) hD
        (st := .next _) (by rw [hDet (W := SessGA 0)]; simp [supportAnsAt]))

end RamDataFits

/-! ## §2. Word-Copy + Tail-Bit Clear & Query/Answer Bit Classification -/

section BitPackingAndClassification

/-- Helper: `wordsFor w L = (L - 1) / w + 1` whenever `0 < w` and `1 ≤ L`. -/
theorem wordsFor_eq_sub_div_succ {w L : ℕ} (hw : 0 < w) (hL : 1 ≤ L) :
    wordsFor w L = (L - 1) / w + 1 := by
  unfold wordsFor
  simp only [Nat.ne_of_gt hw, ↓reduceIte]
  rw [show L + w - 1 = (L - 1) + w by omega, Nat.add_div_right _ hw]

private theorem div_pos_of_mod_zero {w L : ℕ} (hL : 1 ≤ L) (hMod : L % w = 0) : 1 ≤ L / w := by
  have hDM := Nat.div_add_mod L w
  rcases Nat.eq_zero_or_pos (L / w) with h0 | hPos
  · rw [h0, Nat.mul_zero, hMod] at hDM; omega
  · exact hPos

private theorem sub_one_div_eq {w L : ℕ} (hw : 0 < w) (hL : 1 ≤ L) :
    (L - 1) / w = if L % w = 0 then L / w - 1 else L / w := by
  have hDM := Nat.div_add_mod L w
  have hModLt := Nat.mod_lt L hw
  split_ifs with hMod
  · have hq := div_pos_of_mod_zero hL hMod
    have hL1 : L - 1 = w * (L / w - 1) + (w - 1) := by
      have : w * (L / w) = w * (L / w - 1) + w := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
      omega
    rw [hL1, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega : w - 1 < w), Nat.add_zero]
  · rw [show L - 1 = w * (L / w) + (L % w - 1) by omega, Nat.mul_add_div hw,
      Nat.div_eq_of_lt (by omega : L % w - 1 < w), Nat.add_zero]

/-- `wordsFor w (L + 1)` splits cleanly by `L % w = 0`. -/
theorem wordsFor_succ_eq {w L : ℕ} (hw : 0 < w) (hL : 1 ≤ L) :
    wordsFor w (L + 1) = if L % w = 0 then wordsFor w L + 1 else wordsFor w L := by
  rw [wordsFor_eq_sub_div_succ hw (by omega : 1 ≤ L + 1), wordsFor_eq_sub_div_succ hw hL,
    Nat.add_sub_cancel, sub_one_div_eq hw hL]
  split_ifs with hMod
  · have := div_pos_of_mod_zero hL hMod; omega
  · rfl

/-- Copying `mem[ptr .. ptr + nw - 1]` to `mem[outR .. outR + nw - 1]` and zeroing bit `L % w`
(and higher bits of word `nw - 1`, or word `nw` when `L % w = 0`) produces the **exact** memory
state `writeWords mem outR (packBits w (unpackWords w mem ptr L ++ [false]))`. -/
theorem writeWords_copy_and_clear_eq_packBits_append_false {w ptr outR L : ℕ}
    (hw : 0 < w) (hL : 1 ≤ L) {mem : ℕ → ℕ} (hMemFits : ∀ a, Fits w (mem a)) :
    let nw := wordsFor w L
    let mem₁ : ℕ → ℕ := fun a =>
      if outR ≤ a ∧ a < outR + nw then mem (ptr + (a - outR)) else mem a
    let mem₂ : ℕ → ℕ :=
      if L % w = 0 then Function.update mem₁ (outR + nw) 0
      else Function.update mem₁ (outR + nw - 1) (mem₁ (outR + nw - 1) &&& ((1 <<< (L % w)) - 1))
    mem₂ = writeWords mem outR (packBits w (unpackWords w mem ptr L ++ [false])) := by
  intro nw mem₁ mem₂
  let bs := unpackWords w mem ptr L
  let ws := packBits w (bs ++ [false])
  have hBsLen : bs.length = L := unpackWords_length hw mem ptr L
  have hWsLen : ws.length = if L % w = 0 then nw + 1 else nw := by
    dsimp only [ws]
    rw [packBits_length hw, List.length_append, hBsLen, List.length_singleton]
    exact wordsFor_succ_eq hw hL
  have hNwDef : nw = (L - 1) / w + 1 := wordsFor_eq_sub_div_succ hw hL
  have hNwPos : 1 ≤ nw := by rw [hNwDef]; exact Nat.succ_pos _
  have hDM := Nat.div_add_mod L w
  have hSubDiv := sub_one_div_eq hw hL
  have hGetBit : ∀ pos, (bs ++ [false]).getD pos false =
      if pos < L then (mem (ptr + pos / w)).testBit (pos % w) else false := fun pos => by
    by_cases hlt : pos < L
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : pos < bs.length),
        ← List.getD_eq_getElem?_getD]
      simpa [hlt] using getD_unpackWords hw mem ptr L pos hlt
    · simp only [hlt, ↓reduceIte]
      by_cases heq : pos = L
      · rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : bs.length ≤ L)]
        simp [hBsLen]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hBsLen]; omega)]; rfl
  have hWsBit : ∀ k j, j < w →
      (ws.getD k 0).testBit j =
        if w * k + j < L then (mem (ptr + k)).testBit j else false := fun k j hj => by
    have hDiv : (w * k + j) / w = k := by
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hMod : (w * k + j) % w = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hT := testBit_packBits_getD hw (bs ++ [false]) (w * k + j)
    rw [hDiv, hMod] at hT
    rw [hT, hGetBit (w * k + j), hDiv, hMod]
  have hWsHi : ∀ k j, w ≤ j → (ws.getD k 0).testBit j = false := fun k j hj =>
    Nat.testBit_lt_two_pow ((packBits_getD_lt_two_pow hw (bs ++ [false]) k).trans_le
      (Nat.pow_le_pow_right (by decide) hj))
  have hPackWord : ∀ k < nw,
      ws.getD k 0 =
        if L % w ≠ 0 ∧ k = nw - 1 then
          mem (ptr + k) &&& ((1 <<< (L % w)) - 1)
        else mem (ptr + k) := fun k hk => by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w
    · rw [hWsBit k j hj]
      by_cases hLast : L % w ≠ 0 ∧ k = nw - 1
      · rcases hLast with ⟨hModNe, rfl⟩
        have hNwEq : nw - 1 = L / w := by simp [hModNe] at hSubDiv; omega
        simp only [hModNe, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [hNwEq, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        by_cases hjr : j < L % w <;> simp [show (w * (L / w) + j < L) ↔ j < L % w by omega, hjr]
      · simp only [hLast, ↓reduceIte]
        have hkLe : k + 1 ≤ L / w := by
          by_cases hMod0 : L % w = 0
          · have := div_pos_of_mod_zero hL hMod0; simp [hMod0] at hSubDiv; omega
          · simp [hMod0] at hSubDiv; omega
        have hMul := Nat.mul_le_mul_left w hkLe
        rw [Nat.mul_add, Nat.mul_one] at hMul
        simp [show w * k + j < L by omega]
    · have hjGe := Nat.le_of_not_lt hj
      have hM0 : (mem (ptr + k)).testBit j = false :=
        Nat.testBit_lt_two_pow ((hMemFits (ptr + k)).trans_le (Nat.pow_le_pow_right (by decide) hjGe))
      rw [hWsHi k j hjGe]
      split_ifs
      · rw [Nat.testBit_and, hM0, Bool.false_and]
      · exact hM0.symm
  have hPackLast : L % w = 0 → ws.getD nw 0 = 0 := fun hMod0 => by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
    by_cases hj : j < w
    · have := div_pos_of_mod_zero hL hMod0
      have hNwEq : nw = L / w := by simp [hMod0] at hSubDiv; omega
      rw [hWsBit nw j hj]
      simp only [show ¬ w * nw + j < L by rw [hNwEq]; omega, ↓reduceIte]
    · exact hWsHi nw j (Nat.le_of_not_lt hj)
  funext a
  change mem₂ a = if outR ≤ a ∧ a < outR + ws.length then ws.getD (a - outR) 0 else mem a
  dsimp only [mem₂]
  by_cases hMod0 : L % w = 0 <;> simp only [hMod0, ↓reduceIte] at hWsLen ⊢
  · by_cases ha : a = outR + nw
    · subst ha
      simpa [show outR ≤ outR + nw ∧ outR + nw < outR + ws.length by omega] using (hPackLast hMod0).symm
    · rw [Function.update_of_ne ha]; dsimp only [mem₁]
      by_cases hIn : outR ≤ a ∧ a < outR + nw
      · have hPW := hPackWord (a - outR) (by omega)
        simp only [hMod0, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hPW
        simpa [hIn, show outR ≤ a ∧ a < outR + ws.length by omega] using hPW.symm
      · simp [hIn, show ¬ (outR ≤ a ∧ a < outR + ws.length) by omega]
  · by_cases ha : a = outR + nw - 1
    · subst ha
      have hPW := hPackWord (nw - 1) (by omega)
      simp only [hMod0, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hPW
      simpa [mem₁, show outR ≤ outR + nw - 1 ∧ outR + nw - 1 < outR + ws.length by omega,
        show outR ≤ outR + nw - 1 ∧ outR + nw - 1 < outR + nw by omega,
        show outR + nw - 1 - outR = nw - 1 by omega] using hPW.symm
    · rw [Function.update_of_ne ha]; dsimp only [mem₁]
      by_cases hIn : outR ≤ a ∧ a < outR + nw
      · have hPW := hPackWord (a - outR) (by omega)
        simp only [show a - outR ≠ nw - 1 by omega, and_false, ↓reduceIte] at hPW
        simpa [hIn, show outR ≤ a ∧ a < outR + ws.length by omega] using hPW.symm
      · simp [hIn, show ¬ (outR ≤ a ∧ a < outR + ws.length) by omega]

private theorem nat_and_two_pow_eq (n k : ℕ) :
    (n &&& 2 ^ k) = if n.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hik : k = i
  · subst hik; cases h : n.testBit k <;> simp
  · have hne : decide (k = i) = false := decide_eq_false hik
    rw [hne, Bool.and_false]
    split_ifs <;> simp [hik]

/-- Bit 0 of `mem[ptr]` equals `0` iff the first bit of `unpackWords w mem ptr L` is `false`. -/
theorem mem_and_one_eq_of_unpackWords_cons {w L : ℕ} (hw : 0 < w) {mem : ℕ → ℕ} {ptr : ℕ}
    {b : Bool} {tl : List Bool}
    (hU : unpackWords w mem ptr L = b :: tl) :
    (mem ptr &&& 1) = if b then 1 else 0 := by
  have hLen : L = (b :: tl).length := hU ▸ (unpackWords_length hw mem ptr L).symm
  have h0 := getD_unpackWords hw mem ptr L 0 (by simp [hLen])
  rw [hU] at h0
  simp only [List.getD_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
  simpa [h0] using nat_and_two_pow_eq (mem ptr) 0

/-- Bit 1 of `mem[ptr]` equals `2` iff the second bit of `unpackWords w mem ptr L` is `true`
(assuming `2 ≤ w`). -/
theorem mem_and_two_eq_of_unpackWords_cons2 {w L : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {ptr : ℕ}
    {b0 b1 : Bool} {tl : List Bool}
    (hU : unpackWords w mem ptr L = b0 :: b1 :: tl) :
    (mem ptr &&& 2) = if b1 then 2 else 0 := by
  have hw0 : 0 < w := by omega
  have hLen : L = (b0 :: b1 :: tl).length := hU ▸ (unpackWords_length hw0 mem ptr L).symm
  have h1 := getD_unpackWords hw0 mem ptr L 1 (by simp [hLen])
  rw [hU] at h1
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.div_eq_of_lt (by omega : 1 < w),
    Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < w)] at h1
  simpa [h1] using nat_and_two_pow_eq (mem ptr) 1

/-- For `q = .inr (.inr P)` (`SessGA.corr P`) and any answer `ans`, bit 3 of word 0 of
`packBits w (BitCodec.encode ⟨q, ans⟩)` equals `8` iff `ans.isSome = true` (`4 ≤ w`). -/
theorem sess_corr_resp_and_eight_eq {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw : 4 ≤ w)
    (P : Party) (ans : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inr (.inr P))) :
    let bits := BitCodec.encode (⟨.inr (.inr P), ans⟩ :
      Σ q : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q)
    ((packBits w bits).getD 0 0 &&& 8) = if ans.isSome then 8 else 0 := by
  intro bits
  obtain ⟨bP, hEq⟩ : ∃ bP : Bool, bits = true :: true :: bP ::
      BitCodec.encode (α := Option (GhostState Bytes)) ans := by
    cases P <;> exact ⟨_, rfl⟩
  have hBit3 : ((packBits w bits).getD 0 0).testBit 3 = ans.isSome := by
    have hT := testBit_packBits_getD (by omega : 0 < w) bits 3
    rw [Nat.div_eq_of_lt (by omega : 3 < w), Nat.mod_eq_of_lt (by omega : 3 < w)] at hT
    rw [hT, hEq]; cases ans <;> rfl
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, nat_and_two_pow_eq, hBit3]

/-- For any non-`corr` `SessGA ℓ` query `sq = .inl sqL`, `smDefaultResp (.inl sqL) = none`
encodes in `BitCodec` as `BitCodec.encode (.inr (.inl sqL)) ++ [false]`. -/
theorem encode_mprimSess_nonCorr_none {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (sqL : _root_.Sum (_root_.Sum (_root_.Sum (Party × Plain ℓ × Option (BitVec 512))
      (Party × Plain ℓ × Plain ℓ × Option (BitVec 512))) (Party × Bytes)) (Party × Bytes)) :
    BitCodec.encode
        (⟨.inr (.inl sqL), smDefaultResp (St := GhostState Bytes) (.inl sqL)⟩ :
          Σ q : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q) =
      BitCodec.encode (.inr (.inl sqL) : (MPrimGA ℓ Pt + SessGA ℓ).Domain) ++ [false] := by
  rcases sqL with ((_ | _) | _) | _ <;> rfl

/-- `smDefaultResp (.inl sqL)` satisfies `ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansW` whenever
`1 ≤ nAns`. -/
theorem shortAnsAt_mprimSess_nonCorr_none {Pt : Type} [BitCodec Pt] {ℓ nAns : ℕ} (hn : 1 ≤ nAns)
    (sqL : _root_.Sum (_root_.Sum (_root_.Sum (Party × Plain ℓ × Option (BitVec 512))
      (Party × Plain ℓ × Plain ℓ × Option (BitVec 512))) (Party × Bytes)) (Party × Bytes)) :
    ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (.inr (.inl sqL)) (smDefaultResp (St := GhostState Bytes) (.inl sqL)) := by
  rw [shortAnsAt_sum_inr_iff]
  have hSumSm : (fun _ : (SessGA ℓ).Domain => nAns) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => nAns) (fun _ => nAns)) (fun _ => nAns)) (fun _ => nAns)) (fun _ => nAns) := by
    funext x; rcases x with (((_ | _) | _) | _) | _ <;> rfl
  rw [hSumSm]
  rcases sqL with ((_ | _) | _) | _ <;>
    simp only [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff,
      smDefaultResp, encode_option_none_len] <;> exact hn

/-- `smDefaultResp (.inl sqL)` satisfies `MPrimSessHonestBoth ℓ` for every non-`corr` `SessGA ℓ`
query. -/
theorem mprimSessHonestBoth_nonCorr_none {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (sqL : _root_.Sum (_root_.Sum (_root_.Sum (Party × Plain ℓ × Option (BitVec 512))
      (Party × Plain ℓ × Plain ℓ × Option (BitVec 512))) (Party × Bytes)) (Party × Bytes)) :
    MPrimSessHonestBoth (Pt := Pt) ℓ (.inr (.inl sqL))
      (smDefaultResp (St := GhostState Bytes) (.inl sqL)) := by
  have hEq : smDefaultResp (St := GhostState Bytes) (.inl sqL) = sessNoneDflt ℓ (.inl sqL) := by
    rcases sqL with ((_ | _) | _) | _ <;> rfl
  rw [hEq]; exact sessNoneDflt_honest ℓ (.inl sqL)

end BitPackingAndClassification

/-! ## §3. Program Definitions & Static Bounds (`wrapSessFsGuard`) -/

section ProgramDefs

/-- Fixed stride (70 instructions) of each per-query FS-guard trampoline. -/
@[expose] def fsTrampStride : ℕ := 70

/-- 12-instruction Stage-1 prologue: intercepts `.inl (.inl .revealDhSecrets)` (`mem[0] == 12`,
`mem[1] == 884`) to `revDhPC`, forwarding all other queries to PC `12`. Never touches `s7`. -/
@[expose] def hndlPrefixPrePrologue {r : ℕ} (revDhPC : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 0,
    .load s1 s0,
    .const s2 1,
    .load s3 s2,
    .bin .and s4 s3 s2,
    .branch (.eq s4 s2) 12,
    .const s4 12,
    .branch (.eq s1 s4) 9,
    .jump 12,
    .const s4 884,
    .branch (.eq s3 s4) revDhPC,
    .jump 12 ]

@[simp] theorem hndlPrefixPrePrologue_length {r : ℕ} (revDhPC : ℕ) :
    (hndlPrefixPrePrologue (r := r) revDhPC).length = 12 := rfl

theorem hndlPrefixPrePrologue_querySites {r : ℕ} (revDhPC pc : ℕ) :
    (advQuerySitesAux pc (hndlPrefixPrePrologue (r := r) revDhPC)).length = 0 := rfl

theorem hndlPrefixPrePrologue_haltSites {r : ℕ} (revDhPC pc : ℕ) :
    (advHaltSitesAux pc (hndlPrefixPrePrologue (r := r) revDhPC)).length = 0 := rfl

/-- 13-instruction Stage-2 prologue: resets per-call `s6 := 0` (preserving persistent `s7`),
intercepts `.inl (.inl .revealDhSecrets)` to `revDhPC`, and forwards all other queries to PC `13`. -/
@[expose] def hndlPrefixPostPrologue {r : ℕ} (revDhPC : ℕ) : RAMProgram (r + 8) :=
  [ .const s6 0,
    .const s0 0,
    .load s1 s0,
    .const s2 1,
    .load s3 s2,
    .bin .and s4 s3 s2,
    .branch (.eq s4 s2) 13,
    .const s4 12,
    .branch (.eq s1 s4) 10,
    .jump 13,
    .const s4 884,
    .branch (.eq s3 s4) revDhPC,
    .jump 13 ]

@[simp] theorem hndlPrefixPostPrologue_length {r : ℕ} (revDhPC : ℕ) :
    (hndlPrefixPostPrologue (r := r) revDhPC).length = 13 := rfl

theorem hndlPrefixPostPrologue_querySites {r : ℕ} (revDhPC pc : ℕ) :
    (advQuerySitesAux pc (hndlPrefixPostPrologue (r := r) revDhPC)).length = 0 := rfl

theorem hndlPrefixPostPrologue_haltSites {r : ℕ} (revDhPC pc : ℕ) :
    (advHaltSitesAux pc (hndlPrefixPostPrologue (r := r) revDhPC)).length = 0 := rfl

/-- Shared 2-instruction Catch-C abort stub (`[]` output, 0 queries, 1 halt site). -/
@[expose] def fsGuardAbortStub {r : ℕ} : RAMProgram (r + 8) :=
  [ .const s0 0,
    .halt s0 s0 ]

@[simp] theorem fsGuardAbortStub_length {r : ℕ} :
    (fsGuardAbortStub (r := r)).length = 2 := rfl

theorem fsGuardAbortStub_querySites {r : ℕ} (pc : ℕ) :
    (advQuerySitesAux pc (fsGuardAbortStub (r := r))).length = 0 := rfl

theorem fsGuardAbortStub_haltSites {r : ℕ} (pc : ℕ) :
    (advHaltSitesAux pc (fsGuardAbortStub (r := r))).length = 1 := rfl

/-- 70-instruction per-query FS-guard trampoline at `base` returning to `retPC`. -/
@[expose] def fsGuardTrampoline {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) : RAMProgram (r + 8) :=
  let p' := emb8 ptr
  let l' := emb8 len
  let o' := emb8 outR
  let ol' := emb8 outLen
  [ -- Dispatch (0..12)
    .load s0 p',
    .const s1 1,
    .bin .and s2 s0 s1,
    .const s3 0,
    .branch (.eq s2 s3) (base + 13),
    .branch (.eq s6 s3) (base + 7),
    .jump abortPC,
    .const s6 1,
    .const s1 2,
    .bin .and s2 s0 s1,
    .branch (.eq s2 s1) (base + 68),
    .branch (.eq s7 s3) (base + 13),
    .jump (base + 24),
    -- Oracle query + corr bit-3 check (13..23)
    .query p' l' o' ol',
    .const s1 2,
    .branch (.eq s2 s1) (base + 17),
    .jump retPC,
    .load s0 s5,
    .const s1 8,
    .bin .and s2 s0 s1,
    .branch (.eq s2 s1) (base + 22),
    .jump retPC,
    .const s7 1,
    .jump retPC,
    -- None-synthesizer setup (24..29)
    .const s1 1,
    .bin .sub s2 l' s1,
    .const s4 w,
    .bin .div s2 s2 s4,
    .bin .add s2 s2 s1,
    .branch (.lt p' o') (base + 40),
    -- Forward copy (30..39): outR ≤ ptr
    .copy s4 p',
    .copy s5 o',
    .branch (.lt s3 s2) (base + 34),
    .jump (base + 52),
    .load s0 s4,
    .store s5 s0,
    .bin .add s4 s4 s1,
    .bin .add s5 s5 s1,
    .bin .add s3 s3 s1,
    .jump (base + 32),
    -- Backward copy (40..51): ptr < outR
    .copy s3 s2,
    .bin .add s4 p' s2,
    .bin .add s5 o' s2,
    .const s0 0,
    .branch (.lt s0 s3) (base + 46),
    .jump (base + 52),
    .bin .sub s4 s4 s1,
    .bin .sub s5 s5 s1,
    .load s0 s4,
    .store s5 s0,
    .bin .sub s3 s3 s1,
    .jump (base + 43),
    -- Tail-bit fixup & ol' := L + 1 (52..67)
    .const s4 w,
    .bin .mod s3 l' s4,
    .const s0 0,
    .branch (.eq s3 s0) (base + 64),
    .bin .shiftLeft s4 s1 s3,
    .bin .sub s4 s4 s1,
    .bin .add s5 o' s2,
    .bin .sub s5 s5 s1,
    .load s0 s5,
    .bin .and s0 s0 s4,
    .store s5 s0,
    .jump (base + 66),
    .bin .add s5 o' s2,
    .store s5 s0,
    .bin .add ol' l' s1,
    .jump retPC,
    -- SessGA.corr pre-query `outR` snapshot into `s5` (68..69)
    .copy s5 o',
    .jump (base + 13) ]

@[simp] theorem fsGuardTrampoline_length {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) :
    (fsGuardTrampoline w abortPC base retPC ptr len outR outLen).length = fsTrampStride := rfl

theorem fsGuardTrampoline_querySites {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) (pc : ℕ) :
    (advQuerySitesAux pc (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)).length = 1 := rfl

theorem fsGuardTrampoline_haltSites {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) (pc : ℕ) :
    (advHaltSitesAux pc (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)).length = 0 := rfl

/-- Count of `.query` instructions in a `RAMProgram r`. -/
@[expose] def qCountAux {r : ℕ} : List (RAMInstr r) → ℕ
  | [] => 0
  | .query _ _ _ _ :: rest => qCountAux rest + 1
  | _ :: rest => qCountAux rest

theorem qCountAux_eq_advQuerySitesAux {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), qCountAux xs = (advQuerySitesAux pc xs).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := qCountAux_eq_advQuerySitesAux (pc + 1) rest
      cases i <;> simp [qCountAux, advQuerySitesAux, ih]

/-- Body rewriter: shifts jump/branch targets by `shift`, replaces the `qIdx`-th `.query` with
`.jump (trampBase + fsTrampStride * qIdx)`, and lifts all other instructions via `shiftLiftInstr8`. -/
@[expose] def fsGuardBodyAux {r : ℕ} (shift trampBase : ℕ) :
    ℕ → List (RAMInstr r) → RAMProgram (r + 8)
  | _, [] => []
  | qIdx, ins :: rest =>
      match ins with
      | .query _ _ _ _ =>
          .jump (trampBase + fsTrampStride * qIdx) ::
            fsGuardBodyAux shift trampBase (qIdx + 1) rest
      | i =>
          shiftLiftInstr8 shift i :: fsGuardBodyAux shift trampBase qIdx rest

@[simp] theorem fsGuardBodyAux_length {r : ℕ} (shift trampBase : ℕ) :
    ∀ (qIdx : ℕ) (xs : List (RAMInstr r)),
      (fsGuardBodyAux shift trampBase qIdx xs).length = xs.length
  | _, [] => rfl
  | qIdx, i :: rest => by cases i <;> simp [fsGuardBodyAux, fsGuardBodyAux_length]

theorem fsGuardBodyAux_querySites {r : ℕ} (shift trampBase : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc (fsGuardBodyAux shift trampBase qIdx xs)).length = 0
  | _, _, [] => rfl
  | pc, qIdx, i :: rest => by
      cases i <;> simp [fsGuardBodyAux, shiftLiftInstr8, advQuerySitesAux, fsGuardBodyAux_querySites]

theorem fsGuardBodyAux_haltSites {r : ℕ} (shift trampBase : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc (fsGuardBodyAux shift trampBase qIdx xs)).length =
        (advHaltSitesAux pc xs).length
  | _, _, [] => rfl
  | pc, qIdx, i :: rest => by
      cases i <;> simp [fsGuardBodyAux, shiftLiftInstr8, advHaltSitesAux, fsGuardBodyAux_haltSites]

/-- Emit one 70-instruction `fsGuardTrampoline` per `.query` instruction in `xs`. -/
@[expose] def fsGuardTrampsAux {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ℕ → ℕ → List (RAMInstr r) → RAMProgram (r + 8)
  | _, _, [] => []
  | pc, qIdx, ins :: rest =>
      match ins with
      | .query ptr len outR outLen =>
          fsGuardTrampoline w abortPC (trampBase + fsTrampStride * qIdx) (shift + pc + 1)
            ptr len outR outLen ++
            fsGuardTrampsAux w abortPC trampBase shift (pc + 1) (qIdx + 1) rest
      | _ =>
          fsGuardTrampsAux w abortPC trampBase shift (pc + 1) qIdx rest

theorem fsGuardTrampsAux_length {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs).length =
        fsTrampStride * qCountAux xs
  | _, _, [] => rfl
  | pc, qIdx, i :: rest => by
      cases i with
      | query _ _ _ _ =>
          simp only [fsGuardTrampsAux, List.length_append, fsGuardTrampoline_length, qCountAux]
          rw [fsGuardTrampsAux_length w abortPC trampBase shift (pc + 1) (qIdx + 1) rest,
            Nat.mul_add, Nat.mul_one]; omega
      | _ =>
          simp only [fsGuardTrampsAux, qCountAux]
          exact fsGuardTrampsAux_length w abortPC trampBase shift (pc + 1) qIdx rest

theorem fsGuardTrampsAux_querySites {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc0 pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc0 (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs)).length =
        qCountAux xs
  | _, _, _, [] => rfl
  | pc0, pc, qIdx, i :: rest => by
      cases i with
      | query _ _ _ _ =>
          simp only [fsGuardTrampsAux, qCountAux]
          rw [advQuerySitesAux_append, fsGuardTrampoline_querySites, fsGuardTrampsAux_querySites]
          omega
      | _ =>
          simpa [fsGuardTrampsAux, qCountAux] using
            fsGuardTrampsAux_querySites w abortPC trampBase shift pc0 (pc + 1) qIdx rest

theorem fsGuardTrampsAux_haltSites {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc0 pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc0 (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs)).length = 0
  | _, _, _, [] => rfl
  | pc0, pc, qIdx, i :: rest => by
      cases i with
      | query _ _ _ _ =>
          simp only [fsGuardTrampsAux]
          rw [advHaltSitesAux_append, fsGuardTrampoline_haltSites, fsGuardTrampsAux_haltSites]
      | _ =>
          simpa [fsGuardTrampsAux] using
            fsGuardTrampsAux_haltSites w abortPC trampBase shift pc0 (pc + 1) qIdx rest

/-- Complete wrapped Stage-2 `handlePostP` program:
13-instr prologue + `fsGuardBodyAux` + `shiftLift8 revDhPC postRev` + 2-instr abort stub +
per-query 70-instr `fsGuardTrampsAux`. -/
@[expose] def wrapSessFsGuardProg {r : ℕ} (w : ℕ) (p₀ postRev : RAMProgram r) : RAMProgram (r + 8) :=
  let revDhPC := 13 + p₀.length
  let abortPC := revDhPC + postRev.length
  let trampBase := abortPC + 2
  hndlPrefixPostPrologue revDhPC ++
    fsGuardBodyAux 13 trampBase 0 p₀ ++
    shiftLift8 revDhPC postRev ++
    fsGuardAbortStub ++
    fsGuardTrampsAux w abortPC trampBase 13 0 0 p₀

theorem wrapSessFsGuardProg_length {r : ℕ} (w : ℕ) (p₀ postRev : RAMProgram r) :
    (wrapSessFsGuardProg w p₀ postRev).length =
      15 + p₀.length + postRev.length + fsTrampStride * qCountAux p₀ := by
  unfold wrapSessFsGuardProg
  simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
    shiftLift8_length, fsGuardAbortStub_length, fsGuardTrampsAux_length]
  omega

/-- Index lookup inside `fsGuardBodyAux`. -/
theorem fsGuardBodyAux_getElem? {r : ℕ} (shift trampBase : ℕ) :
    ∀ (qIdx : ℕ) (xs : List (RAMInstr r)) (k : ℕ),
      k < xs.length →
      (fsGuardBodyAux shift trampBase qIdx xs)[k]? =
        match xs[k]? with
        | some (.query _ _ _ _) =>
            some (.jump (trampBase + fsTrampStride * (qIdx + qCountAux (xs.take k))))
        | some ins => some (shiftLiftInstr8 shift ins)
        | none => none
  | _, [], _, hk => by simp at hk
  | qIdx, i :: rest, 0, _ => by cases i <;> simp [fsGuardBodyAux, qCountAux]
  | qIdx, i :: rest, k + 1, hk => by
      have hk' : k < rest.length := by simp at hk; omega
      cases i with
      | query _ _ _ _ =>
          simp only [fsGuardBodyAux, List.getElem?_cons_succ, List.take_succ_cons, qCountAux]
          rw [fsGuardBodyAux_getElem? shift trampBase (qIdx + 1) rest k hk']
          cases h : rest[k]? with
          | none => rfl
          | some ins => cases ins <;> simp [Nat.add_assoc, Nat.add_comm]
      | _ =>
          simp only [fsGuardBodyAux, List.getElem?_cons_succ, List.take_succ_cons, qCountAux]
          exact fsGuardBodyAux_getElem? shift trampBase qIdx rest k hk'

/-- Index lookup inside `fsGuardTrampsAux`. -/
theorem fsGuardTrampsAux_getElem? {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)) (k : ℕ)
      {ptr len outR outLen : Fin r} (j : ℕ),
      xs[k]? = some (.query ptr len outR outLen) →
      j < fsTrampStride →
      (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs)[fsTrampStride * qCountAux (xs.take k) + j]? =
        (fsGuardTrampoline w abortPC
          (trampBase + fsTrampStride * (qIdx + qCountAux (xs.take k)))
          (shift + (pc + k) + 1) ptr len outR outLen)[j]?
  | _, _, [], _, _, _, _, _, _, h, _ => by simp at h
  | pc, qIdx, i :: rest, 0, ptr, len, outR, outLen, j, h, hj => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [fsGuardTrampsAux, List.take_zero, qCountAux, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [List.getElem?_append_left (by simp [hj])]
  | pc, qIdx, i :: rest, k + 1, ptr, len, outR, outLen, j, h, hj => by
      simp only [List.getElem?_cons_succ] at h
      cases i with
      | query _ _ _ _ =>
          simp only [fsGuardTrampsAux, List.take_succ_cons, qCountAux]
          rw [show fsTrampStride * (qCountAux (rest.take k) + 1) + j =
                fsTrampStride + (fsTrampStride * qCountAux (rest.take k) + j) by
              rw [Nat.mul_add, Nat.mul_one]; omega,
            List.getElem?_append_right (by simp)]
          simp only [fsGuardTrampoline_length, Nat.add_sub_cancel_left]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            fsGuardTrampsAux_getElem? w abortPC trampBase shift (pc + 1) (qIdx + 1) rest k j h hj
      | _ =>
          simp only [fsGuardTrampsAux, List.take_succ_cons, qCountAux]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            fsGuardTrampsAux_getElem? w abortPC trampBase shift (pc + 1) qIdx rest k j h hj

/-! ### Tight Relocation-Bit Bounds -/

private theorem natToBits_len_le_22 (n off : ℕ) (hoff : off < 2 ^ 22) :
    (natToBits (n + off)).length ≤ (natToBits n).length + 23 := by
  have hLen : ∀ k m, m < 2 ^ k → (natToBits m).length ≤ k := by
    intro k; induction k with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; simp [natToBits]
    | succ k ih =>
        intro m hm; cases m with
        | zero => simp [natToBits]
        | succ _ =>
            simp only [natToBits, List.length_cons]
            exact Nat.succ_le_succ (ih _ (by rw [Nat.pow_succ] at hm; omega))
  have hPow : ∀ m, m < 2 ^ (natToBits m).length := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
        cases m with
        | zero => simp [natToBits]
        | succ _ =>
            simp only [natToBits, List.length_cons, Nat.pow_succ]
            have := ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide : 1 < 2)); omega
  refine hLen ((natToBits n).length + 23) (n + off) ?_
  have hn := hPow n
  have hMul := Nat.le_mul_of_pos_left (2 ^ 22) (Nat.one_le_pow (natToBits n).length 2 (by decide))
  rw [Nat.pow_add, show (2 : ℕ) ^ 23 = 2 * 2 ^ 22 by decide]; omega

private theorem shiftLift8_instrSum_le22_fg {r : ℕ} {off : ℕ} (hoff : off < 2 ^ 22)
    (p : RAMProgram r) :
    ((shiftLift8 off p).map ramInstrBits).sum ≤ (p.map ramInstrBits).sum + 46 * p.length := by
  induction p with
  | nil => simp [shiftLift8]
  | cons i rest ih =>
      simp only [shiftLift8, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have hAdd : ∀ t, natFieldBits (t + off) ≤ natFieldBits t + 46 := fun t => by
        unfold natFieldBits; have := natToBits_len_le_22 t off hoff; omega
      have hi : ramInstrBits (shiftLiftInstr8 off i) ≤ ramInstrBits i + 46 := by
        cases i with
        | jump t => dsimp only [shiftLiftInstr8, ramInstrBits]; have := hAdd t; omega
        | branch c t =>
            cases c <;>
              (dsimp only [shiftLiftInstr8, RamGadgets.liftCond8, ramInstrBits, emb8]
               have := hAdd t; omega)
        | _ => dsimp only [shiftLiftInstr8, ramInstrBits, emb8]; omega
      omega

private theorem natFieldBits_le_46_of_lt22 {x : ℕ} (hx : x < 2 ^ 22) : natFieldBits x ≤ 46 :=
  (natFieldBits_le_of_lt_pow (k := 22) hx).trans (by decide)

private theorem natFieldBits_le_20_of_lt512 {x : ℕ} (hx : x < 512) : natFieldBits x ≤ 20 :=
  (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)

private def instrSmall22 {r : ℕ} : RAMInstr r → Prop
  | .const _ v => v < 2 ^ 22
  | .jump t | .branch _ t => t < 2 ^ 22
  | .macro m _ _ _ _ => m < 512
  | _ => True

private def allSmall22 {r : ℕ} : RAMProgram r → Prop
  | [] => True
  | ins :: tl => instrSmall22 ins ∧ allSmall22 tl

private theorem ramInstrBits_le_120 {r : ℕ} (hr : r ≤ 256) {ins : RAMInstr r}
    (hs : instrSmall22 ins) : ramInstrBits ins ≤ 120 := by
  have hR : ∀ x : Fin r, natFieldBits x.val ≤ 20 := fun x => natFieldBits_le_20_of_lt512 (by omega)
  cases ins with
  | const d v =>
      dsimp only [ramInstrBits, instrSmall22] at hs ⊢
      have := hR d; have := natFieldBits_le_46_of_lt22 hs; omega
  | jump t =>
      dsimp only [ramInstrBits, instrSmall22] at hs ⊢
      have := natFieldBits_le_46_of_lt22 hs; omega
  | branch c t =>
      cases c with
      | eq i j | lt i j =>
          dsimp only [ramInstrBits, instrSmall22] at hs ⊢
          have := hR i; have := hR j; have := natFieldBits_le_46_of_lt22 hs; omega
  | «macro» m p l o n =>
      dsimp only [ramInstrBits, instrSmall22] at hs ⊢
      have := natFieldBits_le_20_of_lt512 hs
      have := hR p; have := hR l; have := hR o; have := hR n; omega
  | copy d s | load d s | store d s | rand d s | halt d s =>
      dsimp only [ramInstrBits]; have := hR d; have := hR s; omega
  | bin _ d i j =>
      dsimp only [ramInstrBits]; have := hR d; have := hR i; have := hR j; omega
  | query p l o n =>
      dsimp only [ramInstrBits]; have := hR p; have := hR l; have := hR o; have := hR n; omega

private theorem instrSum_le_120_of_allSmall22 {r : ℕ} (hr : r ≤ 256) :
    ∀ (p : RAMProgram r), allSmall22 p → (p.map ramInstrBits).sum ≤ 120 * p.length
  | [], _ => by simp
  | ins :: tl, ⟨h1, h2⟩ => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := ramInstrBits_le_120 hr h1
      have hb := instrSum_le_120_of_allSmall22 hr tl h2
      omega

theorem hndlPrefixPrePrologue_instrSum_le {r : ℕ} (hr : r ≤ 248) {revDhPC : ℕ}
    (hRev : revDhPC < 2 ^ 22) :
    ((hndlPrefixPrePrologue (r := r) revDhPC).map ramInstrBits).sum ≤ 2400 := by
  have hSum := instrSum_le_120_of_allSmall22 (by omega) (hndlPrefixPrePrologue (r := r) revDhPC)
    (by simp only [hndlPrefixPrePrologue, allSmall22, instrSmall22, and_true, true_and]; repeat' (apply And.intro) <;> omega)
  rw [hndlPrefixPrePrologue_length] at hSum; omega

theorem hndlPrefixPostPrologue_instrSum_le {r : ℕ} (hr : r ≤ 248) {revDhPC : ℕ}
    (hRev : revDhPC < 2 ^ 22) :
    ((hndlPrefixPostPrologue (r := r) revDhPC).map ramInstrBits).sum ≤ 2600 := by
  have hSum := instrSum_le_120_of_allSmall22 (by omega) (hndlPrefixPostPrologue (r := r) revDhPC)
    (by simp only [hndlPrefixPostPrologue, allSmall22, instrSmall22, and_true, true_and]; repeat' (apply And.intro) <;> omega)
  rw [hndlPrefixPostPrologue_length] at hSum; omega

private theorem fsGuardTrampoline_instrSum_le {r : ℕ} (hr : r ≤ 248) {w abortPC base retPC : ℕ}
    (hw : w ≤ 192) (hAb : abortPC < 2 ^ 22) (hBase : base + 70 < 2 ^ 22) (hRet : retPC < 2 ^ 22)
    (ptr len outR outLen : Fin r) :
    ((fsGuardTrampoline w abortPC base retPC ptr len outR outLen).map ramInstrBits).sum ≤
      70 * 120 := by
  have hSum := instrSum_le_120_of_allSmall22 (by omega)
    (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)
    (by simp only [fsGuardTrampoline, allSmall22, instrSmall22, and_true, true_and]; repeat' (apply And.intro) <;> omega)
  rw [fsGuardTrampoline_length] at hSum; dsimp only [fsTrampStride] at hSum; omega

private theorem fsGuardBodyAux_instrSum_le {r : ℕ} {shift trampBase : ℕ} (hShift : shift < 128) :
    ∀ (qIdx : ℕ) (xs : List (RAMInstr r)),
      trampBase + fsTrampStride * (qIdx + qCountAux xs) < 2 ^ 22 →
      ((fsGuardBodyAux shift trampBase qIdx xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + 16 * xs.length + 50 * qCountAux xs
  | _, [], _ => by simp [fsGuardBodyAux, qCountAux]
  | qIdx, ins :: rest, hLt => by
      have hi := RamGadgets.shiftLiftInstr8_bits_le (r := r) hShift ins
      cases ins with
      | query _ _ _ _ =>
          simp only [fsGuardBodyAux, List.map_cons, List.sum_cons, List.length_cons, qCountAux] at hLt ⊢
          have hJ : ramInstrBits (RAMInstr.jump (r := r + 8) (trampBase + fsTrampStride * qIdx)) ≤ 50 := by
            dsimp only [ramInstrBits]
            have := natFieldBits_le_46_of_lt22 (x := trampBase + fsTrampStride * qIdx)
              (by dsimp [fsTrampStride] at hLt ⊢; omega)
            omega
          have ih := fsGuardBodyAux_instrSum_le (shift := shift) (trampBase := trampBase) hShift
            (qIdx + 1) rest (by dsimp [fsTrampStride] at hLt ⊢; omega)
          omega
      | _ =>
          simp only [fsGuardBodyAux, List.map_cons, List.sum_cons, List.length_cons, qCountAux] at hLt ⊢
          have ih := fsGuardBodyAux_instrSum_le (shift := shift) (trampBase := trampBase) hShift
            qIdx rest hLt
          omega

private theorem fsGuardTrampsAux_instrSum_le {r : ℕ} (hr : r ≤ 248) {w abortPC trampBase shift : ℕ}
    (hw : w ≤ 192) (hAb : abortPC < 2 ^ 22) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      shift + pc + xs.length + 1 < 2 ^ 22 →
      trampBase + fsTrampStride * (qIdx + qCountAux xs) < 2 ^ 22 →
      ((fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs).map ramInstrBits).sum ≤
        8400 * qCountAux xs
  | _, _, [], _, _ => by simp [fsGuardTrampsAux, qCountAux]
  | pc, qIdx, ins :: rest, hRet, hTr => by
      cases ins with
      | query ptr len outR outLen =>
          simp only [fsGuardTrampsAux, List.map_append, List.sum_append, qCountAux] at hTr ⊢
          have h1 := fsGuardTrampoline_instrSum_le (base := trampBase + fsTrampStride * qIdx)
            (retPC := shift + pc + 1) hr hw hAb
            (by dsimp [fsTrampStride] at hTr ⊢; omega) (by simp at hRet; omega) ptr len outR outLen
          have ih := fsGuardTrampsAux_instrSum_le (w := w) (abortPC := abortPC)
            (trampBase := trampBase) (shift := shift) hr hw hAb (pc + 1) (qIdx + 1) rest
            (by simp at hRet; omega) (by dsimp [fsTrampStride] at hTr ⊢; omega)
          dsimp only [fsTrampStride] at h1 ⊢; omega
      | _ =>
          simp only [fsGuardTrampsAux, qCountAux] at hTr ⊢
          exact fsGuardTrampsAux_instrSum_le (w := w) (abortPC := abortPC)
            (trampBase := trampBase) (shift := shift) hr hw hAb (pc + 1) qIdx rest
            (by simp at hRet; omega) hTr

/-- Tight `relocPhaseBitsTight` bound for `wrapSessFsGuardProg w p₀ postRev`. -/
theorem relocPhaseBitsTight_wrapSessFsGuardProg_le {r : ℕ} (hr : r ≤ 248) {w : ℕ} (hw : w ≤ 192)
    (p₀ postRev : RAMProgram r)
    (hp0Len : p₀.length ≤ 2320000) (hqCap : qCountAux p₀ ≤ 2012)
    (hpRevLen : postRev.length ≤ 2000)
    (hpRevQ : (advQuerySitesAux 0 postRev).length = 0)
    (hpRevH : (advHaltSitesAux 0 postRev).length = 1)
    (hpRevBits : (postRev.map ramInstrBits).sum ≤ 1300000) :
    relocPhaseBitsTight (wrapSessFsGuardProg w p₀ postRev) ≤
      relocPhaseBitsTight p₀ + 16 * p₀.length + 40000 * qCountAux p₀ + 2350000 := by
  let revDhPC := 13 + p₀.length
  let abortPC := revDhPC + postRev.length
  let trampBase := abortPC + 2
  have hRevLt : revDhPC < 2 ^ 22 := by dsimp [revDhPC]; omega
  have hAbLt : abortPC < 2 ^ 22 := by dsimp [abortPC, revDhPC]; omega
  have hTotLt : trampBase + fsTrampStride * (0 + qCountAux p₀) < 2 ^ 22 := by
    dsimp [trampBase, abortPC, revDhPC, fsTrampStride]; omega
  have hPreB := hndlPrefixPostPrologue_instrSum_le hr hRevLt
  have hBodyB := fsGuardBodyAux_instrSum_le (shift := 13) (trampBase := trampBase) (by decide) 0 p₀ hTotLt
  have hRevB := shiftLift8_instrSum_le22_fg hRevLt postRev
  have hAbB : ((fsGuardAbortStub (r := r)).map ramInstrBits).sum ≤ 100 := by
    have := natFieldBits_le_20_of_lt512 (x := r) (by omega)
    have := natFieldBits_le_20_of_lt512 (x := 0) (by decide)
    simp [fsGuardAbortStub, ramInstrBits, s0]; omega
  have hTrB := fsGuardTrampsAux_instrSum_le (shift := 13) hr hw hAbLt 0 0 p₀ (by omega) hTotLt
  have hQ : (advQuerySitesAux 0 (wrapSessFsGuardProg w p₀ postRev)).length =
      (advQuerySitesAux 0 p₀).length := by
    unfold wrapSessFsGuardProg
    rw [advQuerySitesAux_append, advQuerySitesAux_append, advQuerySitesAux_append,
      advQuerySitesAux_append, hndlPrefixPostPrologue_querySites,
      advQuerySitesAux_len_shift _ 0 (fsGuardBodyAux _ _ _ _), fsGuardBodyAux_querySites,
      advQuerySitesAux_len_shift _ 0 (shiftLift8 _ _), shiftLift8_querySites_len, hpRevQ,
      advQuerySitesAux_len_shift _ 0 fsGuardAbortStub, fsGuardAbortStub_querySites,
      advQuerySitesAux_len_shift _ 0 (fsGuardTrampsAux _ _ _ _ _ _ _),
      fsGuardTrampsAux_querySites, qCountAux_eq_advQuerySitesAux 0 p₀]
    omega
  have hH : (advHaltSitesAux 0 (wrapSessFsGuardProg w p₀ postRev)).length =
      (advHaltSitesAux 0 p₀).length + 2 := by
    unfold wrapSessFsGuardProg
    rw [advHaltSitesAux_append, advHaltSitesAux_append, advHaltSitesAux_append,
      advHaltSitesAux_append, hndlPrefixPostPrologue_haltSites,
      advHaltSitesAux_len_shift _ 0 (fsGuardBodyAux _ _ _ _), fsGuardBodyAux_haltSites,
      advHaltSitesAux_len_shift _ 0 (shiftLift8 _ _), shiftLift8_haltSites_len, hpRevH,
      advHaltSitesAux_len_shift _ 0 fsGuardAbortStub, fsGuardAbortStub_haltSites,
      advHaltSitesAux_len_shift _ 0 (fsGuardTrampsAux _ _ _ _ _ _ _), fsGuardTrampsAux_haltSites]
    omega
  have hr8 := natFieldBits_le_20_of_lt512 (x := r + 8) (by omega)
  have hLenF : natFieldBits (wrapSessFsGuardProg w p₀ postRev).length ≤ 46 :=
    natFieldBits_le_46_of_lt22 (by rw [wrapSessFsGuardProg_length]; dsimp [fsTrampStride]; omega)
  unfold relocPhaseBitsTight ramProgramBits
  rw [hQ, hH, wrapSessFsGuardProg_length]
  have hMapSum : ((wrapSessFsGuardProg w p₀ postRev).map ramInstrBits).sum =
      ((hndlPrefixPostPrologue (r := r) revDhPC).map ramInstrBits).sum +
      ((fsGuardBodyAux 13 trampBase 0 p₀).map ramInstrBits).sum +
      ((shiftLift8 revDhPC postRev).map ramInstrBits).sum +
      ((fsGuardAbortStub (r := r)).map ramInstrBits).sum +
      ((fsGuardTrampsAux w abortPC trampBase 13 0 0 p₀).map ramInstrBits).sum := by
    unfold wrapSessFsGuardProg
    simp only [List.map_append, List.sum_append, revDhPC, abortPC, trampBase]
  rw [hMapSum]
  rw [wrapSessFsGuardProg_length] at hLenF
  dsimp only [fsTrampStride] at hLenF ⊢
  clear * - hPreB hBodyB hRevB hAbB hTrB hpRevLen hpRevBits hr8 hLenF
  omega

/-- Tight `relocPhaseBitsTight` bound for the 12-instr Stage-1 wrapper
`hndlPrefixPrePrologue ++ shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev`. -/
theorem relocPhaseBitsTight_wrapPre_le {r : ℕ} (hr : r ≤ 248)
    (p₀ preRev : RAMProgram r) (hp0Len : p₀.length ≤ 2320000)
    (hpRevLen : preRev.length ≤ 2000)
    (hpRevQ : (advQuerySitesAux 0 preRev).length = 0)
    (hpRevH : (advHaltSitesAux 0 preRev).length = 1)
    (hpRevBits : (preRev.map ramInstrBits).sum ≤ 1300000) :
    relocPhaseBitsTight (hndlPrefixPrePrologue (12 + p₀.length) ++
        shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev) ≤
      relocPhaseBitsTight p₀ + 16 * p₀.length + 2350000 := by
  have hr8 := natFieldBits_le_20_of_lt512 (x := r + 8) (by omega)
  have hOff22 : 12 + p₀.length < 2 ^ 22 := by omega
  have hLenF := natFieldBits_le_46_of_lt22 (x := 12 + p₀.length + preRev.length) (by omega)
  have hPreB := hndlPrefixPrePrologue_instrSum_le hr hOff22
  have hSum0 := shiftLift8_instrSum_le (off := 12) (by decide) p₀
  have hSumRev := shiftLift8_instrSum_le22_fg hOff22 preRev
  have hQ : (advQuerySitesAux 0 (hndlPrefixPrePrologue (12 + p₀.length) ++
      shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev)).length =
      (advQuerySitesAux 0 p₀).length := by
    rw [advQuerySitesAux_append, advQuerySitesAux_append, hndlPrefixPrePrologue_querySites,
      advQuerySitesAux_len_shift _ 0 (shiftLift8 12 p₀), shiftLift8_querySites_len,
      advQuerySitesAux_len_shift _ 0 (shiftLift8 (12 + p₀.length) preRev),
      shiftLift8_querySites_len, hpRevQ]
    omega
  have hH : (advHaltSitesAux 0 (hndlPrefixPrePrologue (12 + p₀.length) ++
      shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev)).length =
      (advHaltSitesAux 0 p₀).length + 1 := by
    rw [advHaltSitesAux_append, advHaltSitesAux_append, hndlPrefixPrePrologue_haltSites,
      advHaltSitesAux_len_shift _ 0 (shiftLift8 12 p₀), shiftLift8_haltSites_len,
      advHaltSitesAux_len_shift _ 0 (shiftLift8 (12 + p₀.length) preRev),
      shiftLift8_haltSites_len, hpRevH]
    omega
  unfold relocPhaseBitsTight ramProgramBits
  simp only [List.length_append, hndlPrefixPrePrologue_length, shiftLift8_length,
    List.map_append, List.sum_append]
  rw [hQ, hH]; omega

end ProgramDefs

/-! ## §4. Pure Execution of Copy Loops & None-Synthesizer (`fsGuard_noneSynth_exec`) -/

section PureExecTramp

private theorem s0_val {r : ℕ} : (s0 (r := r)).val = r := rfl
private theorem s1_val {r : ℕ} : (s1 (r := r)).val = r + 1 := rfl
private theorem s2_val {r : ℕ} : (s2 (r := r)).val = r + 2 := rfl
private theorem s3_val {r : ℕ} : (s3 (r := r)).val = r + 3 := rfl
private theorem s4_val {r : ℕ} : (s4 (r := r)).val = r + 4 := rfl
private theorem s5_val {r : ℕ} : (s5 (r := r)).val = r + 5 := rfl
private theorem s6_val {r : ℕ} : (s6 (r := r)).val = r + 6 := rfl
private theorem s7_val {r : ℕ} : (s7 (r := r)).val = r + 7 := rfl
private theorem emb8_val_ne_add {r : ℕ} (x : Fin r) (k : ℕ) : (emb8 x).val ≠ r + k := by dsimp [emb8]; omega
private theorem add_ne_emb8_val {r : ℕ} (x : Fin r) (k : ℕ) : r + k ≠ (emb8 x).val := by dsimp [emb8]; omega
private theorem emb8_val_ne_r {r : ℕ} (x : Fin r) : (emb8 x).val ≠ r := by dsimp [emb8]; omega
private theorem r_ne_emb8_val {r : ℕ} (x : Fin r) : r ≠ (emb8 x).val := by dsimp [emb8]; omega

private def pureSeqDst {r : ℕ} : RAMInstr r → Option (Fin r)
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => some d
  | _ => none

private theorem runPureSeq_reg_of_val_ne {r : ℕ} : ∀ (code : List (RAMInstr r)) (c : RAMCfg r) (d : Fin r),
    (∀ ins ∈ code, ∀ dst, pureSeqDst ins = some dst → dst.val ≠ d.val) →
    (runPureSeq code c).data.regs d = c.data.regs d
  | [], _, _, _ => rfl
  | ins :: rest, c, d, h => by
      have hRest := runPureSeq_reg_of_val_ne rest (pureSeqStep ins c) d (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have hHead := h ins List.mem_cons_self
      rw [runPureSeq, hRest]
      cases ins <;> simp only [pureSeqStep, pureSeqDst, RAMData.set] at hHead ⊢
      all_goals first | rfl | exact Function.update_of_ne (fun heq => hHead _ rfl (congrArg Fin.val heq.symm)) _ _

private theorem runPureSeq_meta {r w : ℕ} {tchCap : Finset ℕ} :
    ∀ (code : List (RAMInstr r)) (c : RAMCfg r), pureSeqOK w tchCap code c →
      (runPureSeq code c).pc = c.pc + code.length ∧
      (runPureSeq code c).time = c.time + code.length ∧
      (runPureSeq code c).queries = c.queries
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | ins :: rest, c, ⟨h1OK, hRestOK⟩ => by
      obtain ⟨hpc, ht, hq⟩ := runPureSeq_meta rest (pureSeqStep ins c) hRestOK
      have h1 : (pureSeqStep ins c).pc = c.pc + 1 ∧ (pureSeqStep ins c).time = c.time + 1 ∧
          (pureSeqStep ins c).queries = c.queries := by
        cases ins <;> first | exact ⟨rfl, rfl, rfl⟩ | exact False.elim h1OK
      rw [runPureSeq, hpc, ht, hq, h1.1, h1.2.1, h1.2.2]
      exact ⟨by simp; omega, by simp; omega, rfl⟩

private theorem fetch_tramp_slice {r w abortPC base retPC : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (off : ℕ) (code : List (RAMInstr (r + 8))) (hLen : off + code.length ≤ fsTrampStride)
    (hEq : ((fsGuardTrampoline w abortPC base retPC ptr len outR outLen).drop off).take code.length = code) :
    ∀ j < code.length, p[(base + off) + j]? = code[j]? := fun j hj => by
  rw [Nat.add_assoc, hTramp (off + j) (by omega), ← hEq, List.getElem?_take]
  simp [hj, List.getElem?_drop]

private theorem fg_set_ne {r : ℕ} {d : RAMData r} {i j : Fin r} {v : ℕ} (h : j.val ≠ i.val) :
    (d.set i v).regs j = d.regs j := by
  simp [RAMData.set, Function.update_of_ne (fun heq => h (congrArg Fin.val heq))]

private theorem fg_set_self {r : ℕ} {d : RAMData r} {i : Fin r} {v : ℕ} :
    (d.set i v).regs i = v := by simp [RAMData.set]

local macro "fg_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [pureSeqStepOK, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, Fin.ext_iff,
    s0_val, s1_val, s2_val, s3_val, s4_val, s5_val, s6_val, s7_val,
    emb8_val_ne_add, add_ne_emb8_val, emb8_val_ne_r, r_ne_emb8_val,
    Nat.add_left_cancel_iff, Nat.add_eq_left, Nat.left_eq_add, $ts,*])

local macro "fg_simpa" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "using" e:term : tactic =>
  `(tactic| simpa [pureSeqStepOK, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, Fin.ext_iff,
    s0_val, s1_val, s2_val, s3_val, s4_val, s5_val, s6_val, s7_val,
    emb8_val_ne_add, add_ne_emb8_val, emb8_val_ne_r, r_ne_emb8_val,
    Nat.add_left_cancel_iff, Nat.add_eq_left, Nat.left_eq_add, $ts,*] using $e)

/-- Forward copy loop (`+32..+39`) executing `rem = nw - i` iterations when `outR ≤ ptr`. -/
private theorem fsGuard_fwdLoop_exec {r w abortPC base retPC T S : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)} {memOK : Finset ℕ → Prop}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (nw ptrV outV : ℕ) (hLe : outV ≤ ptrV)
    (hFitPtr : Fits w (ptrV + nw)) (hFitOut : Fits w (outV + nw)) (hFitNw : Fits w nw)
    (mem₀ : ℕ → ℕ) (tchCap : Finset ℕ) (hTchS : tchCap.card ≤ S) (hTchOK : memOK tchCap)
    (hTchPtr : Finset.Ico ptrV (ptrV + nw) ⊆ tchCap) (hTchOut : Finset.Ico outV (outV + nw) ⊆ tchCap) :
    ∀ (rem i : ℕ) (c : RAMCfg (r + 8)),
      i + rem = nw → c.pc = base + 32 →
      c.data.regs s1 = 1 → c.data.regs s2 = nw → c.data.regs s3 = i →
      c.data.regs s4 = ptrV + i → c.data.regs s5 = outV + i →
      c.data.mem = (fun a => if outV ≤ a ∧ a < outV + i then mem₀ (ptrV + (a - outV)) else mem₀ a) →
      c.touched ⊆ tchCap → c.time + 7 * rem + 2 ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (7 * rem + 2) c c' ∧
        c'.pc = base + 52 ∧ c'.time = c.time + 7 * rem + 2 ∧ c'.queries = c.queries ∧
        c'.touched ⊆ tchCap ∧ (∀ x : Fin r, c'.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
        c'.data.regs s1 = 1 ∧ c'.data.regs s2 = nw ∧
        c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7 ∧
        c'.data.mem = (fun a => if outV ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a)
  | 0, i, c, hSum, hpc, hs1, hs2, hs3, _, _, hMem, hTch, hTime => by
      obtain rfl : i = nw := by omega
      have hS0 := (Finset.card_le_card hTch).trans hTchS
      have hM0 := hMemSub _ _ hTch hTchOK
      have e1 := pureExec_branch_lt (w := w) (T := T) (p := p) (c := c) (i := s3) (j := s2) (t := base + 34)
        (by rw [hpc]; exact hTramp 32 (by decide)) (by omega) hS0 hM0
      have e1' : PureExec w T S memOK p 1 c { c with pc := base + 33, time := c.time + 1 } := by
        simpa [hs3, hs2, hpc, Nat.add_assoc] using e1
      exact ⟨_, e1'.trans (pureExec_jump (w := w) (T := T) (p := p) (hTramp 33 (by decide)) (by omega) hS0 hM0),
        rfl, rfl, rfl, hTch, fun _ => rfl, hs1, hs2, rfl, rfl, hMem⟩
  | rem + 1, i, c, hSum, hpc, hs1, hs2, hs3, hs4, hs5, hMem, hTch, hTime => by
      have hS0 := (Finset.card_le_card hTch).trans hTchS
      have hM0 := hMemSub _ _ hTch hTchOK
      let c1 : RAMCfg (r + 8) := { c with pc := base + 34, time := c.time + 1 }
      have e1 := pureExec_branch_lt (w := w) (T := T) (p := p) (c := c) (i := s3) (j := s2) (t := base + 34)
        (by rw [hpc]; exact hTramp 32 (by decide)) (by omega) hS0 hM0
      have e1' : PureExec w T S memOK p 1 c c1 := by simpa [c1, hs3, hs2, show i < nw by omega] using e1
      let body : List (RAMInstr (r + 8)) :=
        [.load s0 s4, .store s5 s0, .bin .add s4 s4 s1, .bin .add s5 s5 s1, .bin .add s3 s3 s1]
      have hPtrMem : ptrV + i ∈ tchCap := hTchPtr (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hOutMem : outV + i ∈ tchCap := hTchOut (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hBodyOK : pureSeqOK w tchCap body c1 :=
        ⟨by fg_simpa [c1, hs4] using hPtrMem, by fg_simpa [c1, hs5] using hOutMem,
         by fg_simp [c1, hs4, hs1]; exact lt_of_le_of_lt (by omega : ptrV + i + 1 ≤ ptrV + nw) hFitPtr,
         by fg_simp [c1, hs5, hs1]; exact lt_of_le_of_lt (by omega : outV + i + 1 ≤ outV + nw) hFitOut,
         by fg_simp [c1, hs3, hs1]; exact lt_of_le_of_lt (by omega : i + 1 ≤ nw) hFitNw, trivial⟩
      have eBody := pureExec_runPureSeq (T := T) hMemSub hTchS hTchOK body c1
        (fetch_tramp_slice hTramp 34 body (by simp [body, fsTrampStride]) rfl) hTch (by dsimp [c1, body]; omega) hBodyOK
      let c2 := runPureSeq body c1
      have hMeta := runPureSeq_meta body c1 hBodyOK
      have hTch2 : c2.touched ⊆ tchCap :=
        Finset.insert_subset (by fg_simpa [c1, hs5] using hOutMem)
          (Finset.insert_subset (by fg_simpa [c1, hs4] using hPtrMem) hTch)
      have hStep := (e1'.trans eBody).trans (pureExec_jump (w := w) (T := T) (p := p) (c := c2)
        (by rw [show c2.pc = base + 39 by dsimp [c2, c1, body] at hMeta ⊢; omega]; exact hTramp 39 (by decide))
        (by dsimp [c2, c1, body] at hMeta ⊢; omega)
        ((Finset.card_le_card hTch2).trans hTchS) (hMemSub _ _ hTch2 hTchOK))
      have hUnch : ∀ d : Fin (r + 8), d.val ≠ r ∧ d.val ≠ r + 3 ∧ d.val ≠ r + 4 ∧ d.val ≠ r + 5 →
          c2.data.regs d = c.data.regs d := fun d h =>
        runPureSeq_reg_of_val_ne body c1 d (by
          intro ins hins dst hdst; simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl | rfl | rfl | rfl <;> simp [pureSeqDst] at hdst <;>
            subst hdst <;> dsimp [s0, s3, s4, s5] <;> omega)
      have hMemNext : Function.update c.data.mem (outV + i) (c.data.mem (ptrV + i)) =
          (fun a => if outV ≤ a ∧ a < outV + (i + 1) then mem₀ (ptrV + (a - outV)) else mem₀ a) := by
        funext a; by_cases ha : a = outV + i
        · subst ha; rw [Function.update_self, hMem]; dsimp only; split_ifs <;> first | omega | simp
        · rw [Function.update_of_ne ha, hMem]; dsimp only; split_ifs <;> first | rfl | omega
      obtain ⟨c', hRest, hpc', ht', hq', hTch', hEmb', hs1', hs2', hs6', hs7', hMem'⟩ :=
        fsGuard_fwdLoop_exec (T := T) hTramp hMemSub nw ptrV outV hLe hFitPtr hFitOut hFitNw mem₀ tchCap
          hTchS hTchOK hTchPtr hTchOut rem (i + 1) { c2 with pc := base + 32, time := c2.time + 1 }
          (by omega) rfl
          ((hUnch s1 (by dsimp [s1]; omega)).trans hs1) ((hUnch s2 (by dsimp [s2]; omega)).trans hs2)
          (by fg_simp [c2, body, c1, hs3, hs1])
          (by fg_simp [c2, body, c1, hs4, hs1]; omega)
          (by fg_simp [c2, body, c1, hs5, hs1]; omega)
          (by fg_simpa [c2, body, c1, hs4, hs5] using hMemNext)
          hTch2 (by dsimp [c2, c1, body] at hMeta ⊢; omega)
      exact ⟨c', (show 1 + body.length + 1 + (7 * rem + 2) = 7 * (rem + 1) + 2 by dsimp [body]; omega) ▸
          hStep.trans hRest, hpc', by dsimp [c2, c1, body] at hMeta ht' ⊢; omega, hq'.trans hMeta.2.2, hTch',
        fun x => (hEmb' x).trans (hUnch (emb8 x) (by dsimp [emb8]; omega)), hs1', hs2',
        hs6'.trans (hUnch s6 (by dsimp [s6]; omega)), hs7'.trans (hUnch s7 (by dsimp [s7]; omega)), hMem'⟩

/-- Backward copy loop (`+43..+51`) executing `i` iterations when `ptrV < outV`. -/
private theorem fsGuard_bwdLoop_exec {r w abortPC base retPC T S : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)} {memOK : Finset ℕ → Prop}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw : 0 < w) (nw ptrV outV : ℕ) (hLt : ptrV < outV)
    (hFitPtr : Fits w (ptrV + nw)) (hFitOut : Fits w (outV + nw)) (hFitNw : Fits w nw)
    (mem₀ : ℕ → ℕ) (tchCap : Finset ℕ) (hTchS : tchCap.card ≤ S) (hTchOK : memOK tchCap)
    (hTchPtr : Finset.Ico ptrV (ptrV + nw) ⊆ tchCap) (hTchOut : Finset.Ico outV (outV + nw) ⊆ tchCap) :
    ∀ (i : ℕ) (c : RAMCfg (r + 8)),
      i ≤ nw → c.pc = base + 43 →
      c.data.regs s1 = 1 → c.data.regs s2 = nw → c.data.regs s3 = i →
      c.data.regs s4 = ptrV + i → c.data.regs s5 = outV + i →
      c.data.mem = (fun a => if outV + i ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a) →
      c.touched ⊆ tchCap → c.time + 8 * i + 3 ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (8 * i + 3) c c' ∧
        c'.pc = base + 52 ∧ c'.time = c.time + 8 * i + 3 ∧ c'.queries = c.queries ∧
        c'.touched ⊆ tchCap ∧ (∀ x : Fin r, c'.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
        c'.data.regs s1 = 1 ∧ c'.data.regs s2 = nw ∧
        c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7 ∧
        c'.data.mem = (fun a => if outV ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a)
  | 0, c, _, hpc, hs1, hs2, hs3, _, _, hMem, hTch, hTime => by
      have hS0 := (Finset.card_le_card hTch).trans hTchS
      have hM0 := hMemSub _ _ hTch hTchOK
      have e2 := (pureExec_const (w := w) (T := T) (p := p) (c := c)
        (by rw [hpc]; exact hTramp 43 (by decide)) (Nat.two_pow_pos w) (by omega) hS0 hM0).trans
        (pureExec_branch_lt (w := w) (T := T) (p := p)
          (by dsimp only; rw [hpc, show base + 43 + 1 = base + 44 by omega]; exact hTramp 44 (by decide))
          (by dsimp only; omega) hS0 hM0)
      have e2' : PureExec w T S memOK p 2 c { c with pc := base + 45, data := c.data.set s0 0, time := c.time + 2 } := by
        fg_simpa [hs3, hpc] using e2
      exact ⟨_, e2'.trans (pureExec_jump (w := w) (T := T) (p := p) (hTramp 45 (by decide)) (by dsimp; omega) hS0 hM0),
        rfl, rfl, rfl, hTch, fun x => fg_set_ne (by dsimp [emb8, s0]; omega),
        (fg_set_ne (by dsimp [s1, s0]; omega)).trans hs1, (fg_set_ne (by dsimp [s2, s0]; omega)).trans hs2,
        fg_set_ne (by dsimp [s6, s0]; omega), fg_set_ne (by dsimp [s7, s0]; omega), by simpa using hMem⟩
  | i + 1, c, hiLe, hpc, hs1, hs2, hs3, hs4, hs5, hMem, hTch, hTime => by
      have hS0 := (Finset.card_le_card hTch).trans hTchS
      have hM0 := hMemSub _ _ hTch hTchOK
      have e2 := (pureExec_const (w := w) (T := T) (p := p) (c := c)
        (by rw [hpc]; exact hTramp 43 (by decide)) (Nat.two_pow_pos w) (by omega) hS0 hM0).trans
        (pureExec_branch_lt (w := w) (T := T) (p := p)
          (by dsimp only; rw [hpc, show base + 43 + 1 = base + 44 by omega]; exact hTramp 44 (by decide))
          (by dsimp only; omega) hS0 hM0)
      let c1 : RAMCfg (r + 8) := { c with pc := base + 46, data := c.data.set s0 0, time := c.time + 2 }
      have e2' : PureExec w T S memOK p 2 c c1 := by fg_simpa [c1, hs3] using e2
      let body : List (RAMInstr (r + 8)) :=
        [.bin .sub s4 s4 s1, .bin .sub s5 s5 s1, .load s0 s4, .store s5 s0, .bin .sub s3 s3 s1]
      have hPtrMem : ptrV + i ∈ tchCap := hTchPtr (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hOutMem : outV + i ∈ tchCap := hTchOut (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hBodyOK : pureSeqOK w tchCap body c1 :=
        ⟨by fg_simp [c1, hs4, hs1]; exact lt_of_le_of_lt (by omega : ptrV + i ≤ ptrV + nw) hFitPtr,
         by fg_simp [c1, hs5, hs1]; exact lt_of_le_of_lt (by omega : outV + i ≤ outV + nw) hFitOut,
         by fg_simpa [c1, hs4, hs1] using hPtrMem,
         by fg_simpa [c1, hs5, hs1] using hOutMem,
         by fg_simp [c1, hs3, hs1]; exact lt_of_le_of_lt (by omega : i ≤ nw) hFitNw, trivial⟩
      have eBody := pureExec_runPureSeq (T := T) hMemSub hTchS hTchOK body c1
        (fetch_tramp_slice hTramp 46 body (by simp [body, fsTrampStride]) rfl) hTch (by dsimp [c1, body]; omega) hBodyOK
      let c2 := runPureSeq body c1
      have hMeta := runPureSeq_meta body c1 hBodyOK
      have hTch2 : c2.touched ⊆ tchCap :=
        Finset.insert_subset (by fg_simpa [c1, hs5, hs1] using hOutMem)
          (Finset.insert_subset (by fg_simpa [c1, hs4, hs1] using hPtrMem) hTch)
      have hStep := (e2'.trans eBody).trans (pureExec_jump (w := w) (T := T) (p := p) (c := c2)
        (by rw [show c2.pc = base + 51 by dsimp [c2, c1, body] at hMeta ⊢; omega]; exact hTramp 51 (by decide))
        (by dsimp [c2, c1, body] at hMeta ⊢; omega)
        ((Finset.card_le_card hTch2).trans hTchS) (hMemSub _ _ hTch2 hTchOK))
      have hUnch : ∀ d : Fin (r + 8), d.val ≠ r ∧ d.val ≠ r + 3 ∧ d.val ≠ r + 4 ∧ d.val ≠ r + 5 →
          c2.data.regs d = c.data.regs d := fun d h =>
        (runPureSeq_reg_of_val_ne body c1 d (by
          intro ins hins dst hdst; simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl | rfl | rfl | rfl <;> simp [pureSeqDst] at hdst <;>
            subst hdst <;> dsimp [s0, s3, s4, s5] <;> omega)).trans (fg_set_ne h.1)
      have hMemNext : Function.update c.data.mem (outV + i) (c.data.mem (ptrV + i)) =
          (fun a => if outV + i ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a) := by
        funext a; by_cases ha : a = outV + i
        · subst ha; rw [Function.update_self, hMem]; dsimp only; split_ifs <;> first | omega | simp
        · rw [Function.update_of_ne ha, hMem]; dsimp only; split_ifs <;> first | rfl | omega
      obtain ⟨c', hRest, hpc', ht', hq', hTch', hEmb', hs1', hs2', hs6', hs7', hMem'⟩ :=
        fsGuard_bwdLoop_exec (T := T) hTramp hMemSub hw nw ptrV outV hLt hFitPtr hFitOut hFitNw mem₀ tchCap
          hTchS hTchOK hTchPtr hTchOut i { c2 with pc := base + 43, time := c2.time + 1 }
          (by omega) rfl
          ((hUnch s1 (by dsimp [s1]; omega)).trans hs1) ((hUnch s2 (by dsimp [s2]; omega)).trans hs2)
          (by fg_simp [c2, body, c1, hs3, hs1])
          (by fg_simp [c2, body, c1, hs4, hs1])
          (by fg_simp [c2, body, c1, hs5, hs1])
          (by fg_simpa [c2, body, c1, hs4, hs5, hs1] using hMemNext)
          hTch2 (by dsimp [c2, c1, body] at hMeta ⊢; omega)
      exact ⟨c', (show 2 + body.length + 1 + (8 * i + 3) = 8 * (i + 1) + 3 by dsimp [body]; omega) ▸
          hStep.trans hRest, hpc', by dsimp [c2, c1, body] at hMeta ht' ⊢; omega, hq'.trans hMeta.2.2, hTch',
        fun x => (hEmb' x).trans (hUnch (emb8 x) (by dsimp [emb8]; omega)), hs1', hs2',
        hs6'.trans (hUnch s6 (by dsimp [s6]; omega)), hs7'.trans (hUnch s7 (by dsimp [s7]; omega)), hMem'⟩

/-- Full `PureExec` of the `none`-synthesizer (`base + 24 .. retPC`), producing the exact
`RAMSnapshot` (modulo `proj8`) that `.query` would produce on answer `none`, touching only
addresses in `c.touched ∪ Ico ptr (ptr + nw) ∪ Ico outR (outR + ws.length)` and taking at most
`8 * nw + 26` steps from `base + 24`. -/
theorem fsGuard_noneSynth_exec {r w abortPC base retPC T S : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)} {memOK : Finset ℕ → Prop}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192)
    {c : RAMCfg (r + 8)} (hpc : c.pc = base + 24) (hs3 : c.data.regs s3 = 0)
    (hDFits : RAMDataFits w c.data) (hLPos : 1 ≤ c.data.regs (emb8 len))
    (hFitPtr : Fits w (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))))
    (hFitLen1 : Fits w (c.data.regs (emb8 len) + 1))
    (hFitOut : Fits w (c.data.regs (emb8 outR) + wordsFor w (c.data.regs (emb8 len) + 1)))
    (hTchCapS : (c.touched ∪ Finset.Ico (c.data.regs (emb8 ptr))
        (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))) ∪
      Finset.Ico (c.data.regs (emb8 outR))
        (c.data.regs (emb8 outR) + wordsFor w (c.data.regs (emb8 len) + 1))).card ≤ S)
    (hTchCapOK : memOK (c.touched ∪ Finset.Ico (c.data.regs (emb8 ptr))
        (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))) ∪
      Finset.Ico (c.data.regs (emb8 outR))
        (c.data.regs (emb8 outR) + wordsFor w (c.data.regs (emb8 len) + 1))))
    (hTime : c.time + 8 * wordsFor w (c.data.regs (emb8 len)) + 26 ≤ T) :
    let L := c.data.regs (emb8 len)
    let ptrV := c.data.regs (emb8 ptr)
    let outV := c.data.regs (emb8 outR)
    let nw := wordsFor w L
    let ws := packBits w (unpackWords w c.data.mem ptrV L ++ [false])
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 8 * nw + 26 ∧ PureExec w T S memOK p steps c c' ∧
      c'.pc = retPC ∧ c'.time = c.time + steps ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) ∧
      proj8Data c'.data = (⟨(proj8Data c.data).regs, writeWords c.data.mem outV ws⟩ : RAMData r).set outLen (L + 1) ∧
      c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c'.data := by
  intro L ptrV outV nw ws
  change c.time + 8 * nw + 26 ≤ T at hTime
  have hw0 : 0 < w := by omega
  have hWsLen : ws.length = wordsFor w (L + 1) := by
    dsimp only [ws]; rw [packBits_length hw0, List.length_append, unpackWords_length hw0]; rfl
  have hWsSucc := wordsFor_succ_eq hw0 hLPos
  have hNwEq : (L - 1) / w + 1 = nw := (wordsFor_eq_sub_div_succ hw0 hLPos).symm
  have hNwPos : 1 ≤ nw := by rw [← hNwEq]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hNwLeWs : nw ≤ ws.length := by rw [hWsLen]; dsimp only [nw, L]; rw [hWsSucc]; split_ifs <;> omega
  have hFitW : Fits w w := (by omega : w < 2 ^ 64).trans_le (Nat.pow_le_pow_right (by decide) hwLo)
  have hFit1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hFitL : Fits w L := hDFits.1 (emb8 len)
  have hFitNw : Fits w nw := lt_of_le_of_lt (by rw [← hNwEq]; have := Nat.div_le_self (L - 1) w; omega) hFitL
  have hFitOutNw : Fits w (outV + nw) := lt_of_le_of_lt (Nat.add_le_add_left (hWsLen ▸ hNwLeWs) outV) hFitOut
  let tchCap := c.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length)
  have hTchCapS' : tchCap.card ≤ S := by simpa only [tchCap, hWsLen] using hTchCapS
  have hTchCapOK' : memOK tchCap := by simpa only [tchCap, hWsLen] using hTchCapOK
  have hTch0 : c.touched ⊆ tchCap := Finset.subset_union_left.trans Finset.subset_union_left
  have hTchPtr : Finset.Ico ptrV (ptrV + nw) ⊆ tchCap := Finset.subset_union_right.trans Finset.subset_union_left
  have hTchOut : Finset.Ico outV (outV + nw) ⊆ tchCap :=
    (Finset.Ico_subset_Ico_right (by omega : outV + nw ≤ outV + ws.length)).trans Finset.subset_union_right
  have hS0 := (Finset.card_le_card hTch0).trans hTchCapS'
  have hM0 := hMemSub _ _ hTch0 hTchCapOK'
  -- Phase 1: Setup (+24..+28, 5 instrs)
  let setupCode : List (RAMInstr (r + 8)) :=
    [.const s1 1, .bin .sub s2 (emb8 len) s1, .const s4 w, .bin .div s2 s2 s4, .bin .add s2 s2 s1]
  have hSetupOK : pureSeqOK w tchCap setupCode c :=
    ⟨hFit1, by fg_simp []; exact lt_of_le_of_lt (Nat.sub_le _ _) hFitL, hFitW,
     by fg_simp []; exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hFitL,
     by fg_simp []; exact hNwEq.symm ▸ hFitNw, trivial⟩
  have eSetup := pureExec_runPureSeq (T := T) hMemSub hTchCapS' hTchCapOK' setupCode c
    (by rw [hpc]; exact fetch_tramp_slice hTramp 24 setupCode (by simp [setupCode, fsTrampStride]) rfl)
    hTch0 (by dsimp [setupCode]; omega) hSetupOK
  let c29 := runPureSeq setupCode c
  have h29Unch : ∀ d : Fin (r + 8), d.val ≠ r + 1 ∧ d.val ≠ r + 2 ∧ d.val ≠ r + 4 → c29.data.regs d = c.data.regs d :=
    fun d h => runPureSeq_reg_of_val_ne setupCode c d (by
      intro ins hins dst hdst; simp only [setupCode, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl <;> simp [pureSeqDst] at hdst <;>
        subst hdst <;> dsimp [s1, s2, s4] <;> omega)
  have hc29_emb : ∀ x : Fin r, c29.data.regs (emb8 x) = c.data.regs (emb8 x) := fun x => h29Unch (emb8 x) (by dsimp [emb8]; omega)
  have hc29_s1 : c29.data.regs s1 = 1 := by fg_simp [c29, setupCode]
  have hc29_s2 : c29.data.regs s2 = nw := by fg_simp [c29, setupCode, L, hNwEq]
  have hc29_s3 : c29.data.regs s3 = 0 := (h29Unch s3 (by dsimp [s3]; omega)).trans hs3
  have hc29_s6 : c29.data.regs s6 = c.data.regs s6 := h29Unch s6 (by dsimp [s6]; omega)
  have hc29_s7 : c29.data.regs s7 = c.data.regs s7 := h29Unch s7 (by dsimp [s7]; omega)
  have hc29_pc : c29.pc = base + 29 := by have := (runPureSeq_meta setupCode c hSetupOK).1; dsimp [c29, setupCode] at this ⊢; omega
  have hc29_t : c29.time = c.time + 5 := (runPureSeq_meta setupCode c hSetupOK).2.1
  have eBr := eSetup.trans (pureExec_branch_lt (w := w) (T := T) (p := p) (c := c29)
    (by rw [hc29_pc]; exact hTramp 29 (by decide)) (by omega) hS0 hM0)
  -- Phase 2: Copy loop (`cMid` at `base + 52` with `mem₁`)
  let mem₁ : ℕ → ℕ := fun a => if outV ≤ a ∧ a < outV + nw then c.data.mem (ptrV + (a - outV)) else c.data.mem a
  have hCopy : ∃ (kCopy : ℕ) (cMid : RAMCfg (r + 8)),
      kCopy ≤ 8 * nw + 12 ∧ PureExec w T S memOK p kCopy c cMid ∧
      cMid.pc = base + 52 ∧ cMid.time = c.time + kCopy ∧ cMid.queries = c.queries ∧
      cMid.touched ⊆ tchCap ∧ (∀ x : Fin r, cMid.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
      cMid.data.regs s1 = 1 ∧ cMid.data.regs s2 = nw ∧
      cMid.data.regs s6 = c.data.regs s6 ∧ cMid.data.regs s7 = c.data.regs s7 ∧ cMid.data.mem = mem₁ := by
    by_cases hLtPO : ptrV < outV
    · let c40 : RAMCfg (r + 8) := { c29 with pc := base + 40, time := c.time + 6 }
      have e40 : PureExec w T S memOK p 6 c c40 := by
        simpa only [c40, setupCode, List.length_cons, List.length_nil, Nat.add_assoc,
          hc29_emb ptr, hc29_emb outR, show c.data.regs (emb8 ptr) < c.data.regs (emb8 outR) from hLtPO,
          ↓reduceIte, hc29_t] using eBr
      let bPre : List (RAMInstr (r + 8)) := [.copy s3 s2, .bin .add s4 (emb8 ptr) s2, .bin .add s5 (emb8 outR) s2]
      have hbPreOK : pureSeqOK w tchCap bPre c40 :=
        ⟨trivial, by fg_simpa [c40, hc29_emb ptr, hc29_s2] using hFitPtr,
         by fg_simpa [c40, hc29_emb outR, hc29_s2, outV] using hFitOutNw, trivial⟩
      have ebPre := e40.trans (pureExec_runPureSeq (T := T) hMemSub hTchCapS' hTchCapOK' bPre c40
        (fetch_tramp_slice hTramp 40 bPre (by simp [bPre, fsTrampStride]) rfl) hTch0 (by dsimp [c40, bPre]; omega) hbPreOK)
      have hbUnch : ∀ d : Fin (r + 8), d.val ≠ r + 3 ∧ d.val ≠ r + 4 ∧ d.val ≠ r + 5 →
          (runPureSeq bPre c40).data.regs d = c29.data.regs d := fun d h =>
        runPureSeq_reg_of_val_ne bPre c40 d (by
          intro ins hins dst hdst; simp only [bPre, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl | rfl <;> simp [pureSeqDst] at hdst <;> subst hdst <;> dsimp [s3, s4, s5] <;> omega)
      obtain ⟨cMid, hLoop, hpcM, htM, hqM, hTchM, hEmbM, hs1M, hs2M, hs6M, hs7M, hMemM⟩ :=
        fsGuard_bwdLoop_exec (T := T) hTramp hMemSub hw0 nw ptrV outV hLtPO hFitPtr hFitOutNw hFitNw
          c.data.mem tchCap hTchCapS' hTchCapOK' hTchPtr hTchOut nw (runPureSeq bPre c40) le_rfl rfl
          ((hbUnch s1 (by dsimp [s1]; omega)).trans hc29_s1) ((hbUnch s2 (by dsimp [s2]; omega)).trans hc29_s2)
          (by fg_simp [bPre, c40, hc29_s2])
          (by fg_simp [bPre, c40, hc29_emb ptr, hc29_s2, ptrV])
          (by fg_simp [bPre, c40, hc29_emb outR, hc29_s2, outV])
          (by funext a; fg_simp [bPre, c40, c29, setupCode, show ¬ (outV + nw ≤ a ∧ a < outV + nw) by omega])
          hTch0 (by dsimp [bPre, runPureSeq, pureSeqStep, c40]; omega)
      exact ⟨9 + (8 * nw + 3), cMid, by omega, ebPre.trans hLoop, hpcM,
        by dsimp [bPre, runPureSeq, pureSeqStep, c40] at htM; omega, hqM, hTchM,
        fun x => (hEmbM x).trans ((hbUnch (emb8 x) (by dsimp [emb8]; omega)).trans (hc29_emb x)),
        hs1M, hs2M, hs6M.trans ((hbUnch s6 (by dsimp [s6]; omega)).trans hc29_s6),
        hs7M.trans ((hbUnch s7 (by dsimp [s7]; omega)).trans hc29_s7), hMemM⟩
    · have hLeOP := Nat.le_of_not_lt hLtPO
      let c30 : RAMCfg (r + 8) := { c29 with pc := base + 30, time := c.time + 6 }
      have e30 : PureExec w T S memOK p 6 c c30 := by
        simpa only [c30, setupCode, List.length_cons, List.length_nil, Nat.add_assoc,
          hc29_emb ptr, hc29_emb outR, show ¬ (c.data.regs (emb8 ptr) < c.data.regs (emb8 outR)) from hLtPO,
          ↓reduceIte, hc29_pc, hc29_t] using eBr
      let fPre : List (RAMInstr (r + 8)) := [.copy s4 (emb8 ptr), .copy s5 (emb8 outR)]
      have efPre := e30.trans (pureExec_runPureSeq (T := T) hMemSub hTchCapS' hTchCapOK' fPre c30
        (fetch_tramp_slice hTramp 30 fPre (by simp [fPre, fsTrampStride]) rfl) hTch0 (by dsimp [c30, fPre]; omega) ⟨trivial, trivial, trivial⟩)
      have hfUnch : ∀ d : Fin (r + 8), d.val ≠ r + 4 ∧ d.val ≠ r + 5 →
          (runPureSeq fPre c30).data.regs d = c29.data.regs d := fun d h =>
        runPureSeq_reg_of_val_ne fPre c30 d (by
          intro ins hins dst hdst; simp only [fPre, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl <;> simp [pureSeqDst] at hdst <;> subst hdst <;> dsimp [s4, s5] <;> omega)
      obtain ⟨cMid, hLoop, hpcM, htM, hqM, hTchM, hEmbM, hs1M, hs2M, hs6M, hs7M, hMemM⟩ :=
        fsGuard_fwdLoop_exec (T := T) hTramp hMemSub nw ptrV outV hLeOP hFitPtr hFitOutNw hFitNw
          c.data.mem tchCap hTchCapS' hTchCapOK' hTchPtr hTchOut nw 0 (runPureSeq fPre c30) (by omega) rfl
          ((hfUnch s1 (by dsimp [s1]; omega)).trans hc29_s1) ((hfUnch s2 (by dsimp [s2]; omega)).trans hc29_s2)
          ((hfUnch s3 (by dsimp [s3]; omega)).trans hc29_s3)
          (by fg_simp [fPre, c30, hc29_emb ptr, ptrV])
          (by fg_simp [fPre, c30, hc29_emb outR, outV])
          (by funext a; fg_simp [fPre, c30, c29, setupCode])
          hTch0 (by dsimp [fPre, runPureSeq, pureSeqStep, c30]; omega)
      exact ⟨8 + (7 * nw + 2), cMid, by omega, efPre.trans hLoop, hpcM,
        by dsimp [fPre, runPureSeq, pureSeqStep, c30] at htM; omega, hqM, hTchM,
        fun x => (hEmbM x).trans ((hfUnch (emb8 x) (by dsimp [emb8]; omega)).trans (hc29_emb x)),
        hs1M, hs2M, hs6M.trans ((hfUnch s6 (by dsimp [s6]; omega)).trans hc29_s6),
        hs7M.trans ((hfUnch s7 (by dsimp [s7]; omega)).trans hc29_s7), hMemM⟩
  obtain ⟨kCopy, cMid, hkCopy, hExecMid, hpcM, htM, hqM, hTchM, hEmbM, hs1M, hs2M, hs6M, hs7M, hMemM⟩ := hCopy
  have hModFit : Fits w (L % w) := (Nat.mod_lt L hw0).trans hFitW
  -- Phase 3: Tail-bit fixup (`base + 52 .. base + 66`) -> unified `c66` at `base + 66`
  let tailPre : List (RAMInstr (r + 8)) := [.const s4 w, .bin .mod s3 (emb8 len) s4, .const s0 0]
  have hTailPreOK : pureSeqOK w tchCap tailPre cMid :=
    ⟨hFitW, by fg_simp [hEmbM len, L, hModFit], Nat.two_pow_pos w, trivial⟩
  have eTailPre := hExecMid.trans (pureExec_runPureSeq (T := T) hMemSub hTchCapS' hTchCapOK' tailPre cMid
    (by rw [hpcM]; exact fetch_tramp_slice hTramp 52 tailPre (by simp [tailPre, fsTrampStride]) rfl)
    hTchM (by dsimp [tailPre]; omega) hTailPreOK)
  let c55 := runPureSeq tailPre cMid
  have h55Unch : ∀ d : Fin (r + 8), d.val ≠ r ∧ d.val ≠ r + 3 ∧ d.val ≠ r + 4 → c55.data.regs d = cMid.data.regs d :=
    fun d h => runPureSeq_reg_of_val_ne tailPre cMid d (by
      intro ins hins dst hdst; simp only [tailPre, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl <;> simp [pureSeqDst] at hdst <;> subst hdst <;> dsimp [s0, s3, s4] <;> omega)
  have hc55_mem : c55.data.mem = cMid.data.mem := rfl
  have hS55 := (Finset.card_le_card hTchM).trans hTchCapS'
  have hM55 := hMemSub _ _ hTchM hTchCapOK'
  have hc55_pc : c55.pc = base + 55 := by have := (runPureSeq_meta tailPre cMid hTailPreOK).1; dsimp [c55, tailPre] at this ⊢; omega
  have hc55_t : c55.time = c.time + kCopy + 3 := by have := (runPureSeq_meta tailPre cMid hTailPreOK).2.1; dsimp [c55, tailPre] at this ⊢; omega
  have eBrTail := eTailPre.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (c := c55)
    (by rw [hc55_pc]; exact hTramp 55 (by decide)) (by omega) hS55 hM55)
  have hMemEqFinal := writeWords_copy_and_clear_eq_packBits_append_false (ptr := ptrV) (outR := outV) hw0 hLPos hDFits.2
  have hc55_emb : ∀ x : Fin r, c55.data.regs (emb8 x) = c.data.regs (emb8 x) := fun x =>
    (h55Unch (emb8 x) (by dsimp [emb8]; omega)).trans (hEmbM x)
  have hc55_s0 : c55.data.regs s0 = 0 := fg_set_self
  have hc55_s1 : c55.data.regs s1 = 1 := (h55Unch s1 (by dsimp [s1]; omega)).trans hs1M
  have hc55_s2 : c55.data.regs s2 = nw := (h55Unch s2 (by dsimp [s2]; omega)).trans hs2M
  have hc55_s3 : c55.data.regs s3 = L % w := by fg_simp [c55, tailPre, hEmbM len, L]
  have hc55_s6 : c55.data.regs s6 = c.data.regs s6 := (h55Unch s6 (by dsimp [s6]; omega)).trans hs6M
  have hc55_s7 : c55.data.regs s7 = c.data.regs s7 := (h55Unch s7 (by dsimp [s7]; omega)).trans hs7M
  have hTail : ∃ (kTail : ℕ) (c66 : RAMCfg (r + 8)),
      kTail ≤ 8 * nw + 24 ∧ PureExec w T S memOK p kTail c c66 ∧
      c66.pc = base + 66 ∧ c66.time = c.time + kTail ∧ c66.queries = c.queries ∧
      c66.touched ⊆ tchCap ∧ (∀ x : Fin r, c66.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
      c66.data.regs s1 = 1 ∧ c66.data.regs s6 = c.data.regs s6 ∧ c66.data.regs s7 = c.data.regs s7 ∧
      c66.data.mem = writeWords c.data.mem outV ws := by
    by_cases hMod0 : L % w = 0
    · let c64 : RAMCfg (r + 8) := { c55 with pc := base + 64, time := c55.time + 1 }
      have e64 : PureExec w T S memOK p (kCopy + 4) c c64 := by
        simpa only [c64, tailPre, List.length_cons, List.length_nil, Nat.add_assoc,
          hc55_s3, hc55_s0, hMod0, ↓reduceIte] using eBrTail
      let zCode : List (RAMInstr (r + 8)) := [.bin .add s5 (emb8 outR) s2, .store s5 s0]
      have hOutNwMem : outV + nw ∈ tchCap :=
        Finset.subset_union_right (Finset.mem_Ico.2 ⟨by omega, by
          rw [hWsLen]; dsimp only [nw, L]; rw [hWsSucc]; simp [show c.data.regs (emb8 len) % w = 0 from hMod0]⟩)
      have hzOK : pureSeqOK w tchCap zCode c64 :=
        ⟨by fg_simp [c64, hc55_emb outR, hc55_s2, outV, hFitOutNw],
         by fg_simp [c64, hc55_emb outR, hc55_s2, outV, hOutNwMem], trivial⟩
      have ez := e64.trans (pureExec_runPureSeq (T := T) hMemSub hTchCapS' hTchCapOK' zCode c64
        (fetch_tramp_slice hTramp 64 zCode (by simp [zCode, fsTrampStride]) rfl) hTchM (by dsimp [c64, zCode]; omega) hzOK)
      have hzUnch : ∀ d : Fin (r + 8), d.val ≠ r + 5 → (runPureSeq zCode c64).data.regs d = c55.data.regs d :=
        fun d h => runPureSeq_reg_of_val_ne zCode c64 d (by
          intro ins hins dst hdst; simp only [zCode, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl
          · simp [pureSeqDst] at hdst; subst hdst; dsimp [s5]; omega
          · simp [pureSeqDst] at hdst)
      refine ⟨kCopy + 6, runPureSeq zCode c64, by omega, ez, rfl,
        by have := (runPureSeq_meta zCode c64 hzOK).2.1; dsimp [c64, zCode] at this ⊢; omega, hqM,
        Finset.insert_subset (by fg_simp [c64, hc55_emb outR, hc55_s2, outV, hOutNwMem]) hTchM,
        fun x => (hzUnch (emb8 x) (by dsimp [emb8]; omega)).trans (hc55_emb x),
        (hzUnch s1 (by dsimp [s1]; omega)).trans hc55_s1, (hzUnch s6 (by dsimp [s6]; omega)).trans hc55_s6,
        (hzUnch s7 (by dsimp [s7]; omega)).trans hc55_s7, ?_⟩
      fg_simp [zCode, c64, hc55_mem, hc55_emb outR, hc55_s2, hc55_s0]
      change Function.update cMid.data.mem (outV + nw) 0 = _
      rw [hMemM]; simpa [hMod0, mem₁, ws, L, ptrV, outV, nw] using hMemEqFinal
    · have hModLt : L % w < w := Nat.mod_lt L hw0
      have hFitShift : Fits w (1 <<< (L % w)) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hModLt
      have hFitMask : Fits w ((1 <<< (L % w)) - 1) := lt_of_le_of_lt (Nat.sub_le _ _) hFitShift
      have hFitAnd : Fits w (cMid.data.mem (outV + nw - 1) &&& ((1 <<< (L % w)) - 1)) :=
        lt_of_le_of_lt Nat.and_le_right hFitMask
      have hLastMem : outV + nw - 1 ∈ tchCap := hTchOut (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      let c56 : RAMCfg (r + 8) := { c55 with pc := base + 56, time := c55.time + 1 }
      have e56 : PureExec w T S memOK p (kCopy + 4) c c56 := by
        simpa only [c56, tailPre, List.length_cons, List.length_nil, Nat.add_assoc,
          hc55_s3, hc55_s0, hMod0, ↓reduceIte, hc55_pc] using eBrTail
      let mCode : List (RAMInstr (r + 8)) :=
        [.bin .shiftLeft s4 s1 s3, .bin .sub s4 s4 s1, .bin .add s5 (emb8 outR) s2,
         .bin .sub s5 s5 s1, .load s0 s5, .bin .and s0 s0 s4, .store s5 s0]
      have hmOK : pureSeqOK w tchCap mCode c56 :=
        ⟨by fg_simp [c56, hc55_s1, hc55_s3, hFitShift],
         by fg_simp [c56, hc55_s1, hc55_s3, hFitMask],
         by fg_simp [c56, hc55_emb outR, hc55_s2, outV, hFitOutNw],
         by fg_simp [c56, hc55_emb outR, hc55_s1, hc55_s2]; exact lt_of_le_of_lt (Nat.sub_le _ _) hFitOutNw,
         by fg_simp [c56, hc55_emb outR, hc55_s1, hc55_s2, outV, hLastMem],
         by fg_simp [c56, hc55_mem, hc55_emb outR, hc55_s1, hc55_s2, hc55_s3, outV, hFitAnd],
         by fg_simp [c56, hc55_emb outR, hc55_s1, hc55_s2, outV, hLastMem], trivial⟩
      have em := e56.trans (pureExec_runPureSeq (T := T) hMemSub hTchCapS' hTchCapOK' mCode c56
        (fetch_tramp_slice hTramp 56 mCode (by simp [mCode, fsTrampStride]) rfl) hTchM (by dsimp [c56, mCode]; omega) hmOK)
      let c63 := runPureSeq mCode c56
      have hmMeta := runPureSeq_meta mCode c56 hmOK
      have hmUnch : ∀ d : Fin (r + 8), d.val ≠ r ∧ d.val ≠ r + 4 ∧ d.val ≠ r + 5 → c63.data.regs d = c55.data.regs d :=
        fun d h => runPureSeq_reg_of_val_ne mCode c56 d (by
          intro ins hins dst hdst; simp only [mCode, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pureSeqDst] at hdst <;>
            subst hdst <;> dsimp [s0, s4, s5] <;> omega)
      have hTch63 : c63.touched ⊆ tchCap :=
        Finset.insert_subset (by fg_simp [c56, hc55_emb outR, hc55_s1, hc55_s2, outV, hLastMem])
          (Finset.insert_subset (by fg_simp [c56, hc55_emb outR, hc55_s1, hc55_s2, outV, hLastMem]) hTchM)
      have ej := em.trans (pureExec_jump (w := w) (T := T) (p := p) (c := c63)
        (by rw [show c63.pc = base + 63 by dsimp [c63, c56, mCode] at hmMeta ⊢; omega]; exact hTramp 63 (by decide))
        (by dsimp [c63, c56, mCode] at hmMeta ⊢; omega)
        ((Finset.card_le_card hTch63).trans hTchCapS') (hMemSub _ _ hTch63 hTchCapOK'))
      refine ⟨kCopy + 12, _, by omega, ej, rfl,
        by dsimp [c63, c56, mCode] at hmMeta ⊢; omega, hqM, hTch63,
        fun x => (hmUnch (emb8 x) (by dsimp [emb8]; omega)).trans (hc55_emb x),
        (hmUnch s1 (by dsimp [s1]; omega)).trans hc55_s1, (hmUnch s6 (by dsimp [s6]; omega)).trans hc55_s6,
        (hmUnch s7 (by dsimp [s7]; omega)).trans hc55_s7, ?_⟩
      fg_simp [c63, mCode, c56, hc55_mem, hc55_emb outR, hc55_s1, hc55_s2, hc55_s3]
      change Function.update cMid.data.mem (outV + nw - 1) (cMid.data.mem (outV + nw - 1) &&& ((1 <<< (L % w)) - 1)) = _
      rw [hMemM]; simpa [hMod0, mem₁, ws, L, ptrV, outV, nw] using hMemEqFinal
  -- Phase 4: Shared epilogue (+66: `ol' := len + 1`, +67: `jump retPC`) + `ramDataFits_of_pureExec`
  obtain ⟨kTail, c66, hkTail, hExec66, hpc66, ht66, hq66, hTch66, hEmb66, hs1_66, hs6_66, hs7_66, hMem66⟩ := hTail
  have hS66 := (Finset.card_le_card hTch66).trans hTchCapS'
  have hM66 := hMemSub _ _ hTch66 hTchCapOK'
  have eAll := (hExec66.trans (pureExec_bin (w := w) (T := T) (p := p) (c := c66)
    (by rw [hpc66]; exact hTramp 66 (by decide))
    (by dsimp [RAMBinOp.eval]; rw [hEmb66 len, hs1_66]; exact hFitLen1) (by omega) hS66 hM66)).trans
    (pureExec_jump (w := w) (T := T) (p := p)
      (by dsimp only; rw [hpc66, show base + 66 + 1 = base + 67 by omega]; exact hTramp 67 (by decide))
      (by dsimp only; omega) hS66 hM66)
  refine ⟨kTail + 2, _, by omega, eAll, rfl, by dsimp only; omega, hq66, hTch66, ?_,
    (fg_set_ne (by dsimp [emb8, s6]; omega)).trans hs6_66,
    (fg_set_ne (by dsimp [emb8, s7]; omega)).trans hs7_66, ramDataFits_of_pureExec eAll hDFits⟩
  dsimp only [proj8Data, RAMData.set]; congr 1
  funext j; by_cases hj : j = outLen
  · subst hj; simp [RAMBinOp.eval, hEmb66 len, hs1_66, L]
  · simp [hj, show emb8 j ≠ emb8 outLen from fun h => hj (emb8_injective h), hEmb66 j]

end PureExecTramp

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard
