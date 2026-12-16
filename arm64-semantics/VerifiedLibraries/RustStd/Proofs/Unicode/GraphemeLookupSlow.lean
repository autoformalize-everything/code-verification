/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Unicode.SkipSearch
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Unicode.GraphemeLookupSlowV4

/-!
# `core::unicode::unicode_data::grapheme_extend::lookup_slow` ProofLib V4 Proof

Placement-generic ProofLib V4 verification of
`core::unicode::unicode_data::grapheme_extend::lookup_slow`
(`rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom`)
against `graphemeLookupModel`, exporting both `coreUnicodeGraphemeLookupSlow_atom_ok` and
the `@[fn_spec]` symbol wrapper `coreUnicodeGraphemeLookupSlow_sym_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.SkipSearch

private abbrev graphemeRunsAtom : ObjDataAtom :=
  rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom

private abbrev graphemeOffsAtom : ObjDataAtom :=
  rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom

private theorem grapheme_runs_len : graphemeRunsAtom.bytes.length = 132 := by decide +kernel
private theorem grapheme_offs_len : graphemeOffsAtom.bytes.length = 767 := by decide +kernel
private theorem grapheme_mid_cp : runCp graphemeRunsAtom.bytes 16 = 0x10eab := by decide +kernel

private def graphemeEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 0 => pl.atomAddr graphemeRunsAtom.id
    | 1 => pl.atomAddr graphemeOffsAtom.id
    | _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem grapheme_mid_val :
    bvInsertBits 16 16 0xeab#32 1#32 = 0x10eab#32 := by
  decide

private theorem val_ite_w64 (b : Bool) (x y : BitVec 64) :
    (if b = true then Val.int W.w64 x else Val.int W.w64 y) =
    Val.int W.w64 (if b = true then x else y) := by
  cases b <;> rfl

private theorem val_ite_w32 (b : Bool) (x y : BitVec 32) :
    (if b = true then Val.int W.w32 x else Val.int W.w32 y) =
    Val.int W.w32 (if b = true then x else y) := by
  cases b <;> rfl

private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem grapheme_ult_mid_iff (c : BitVec 32) :
    BitVec.ult c 0x10eab#32 = decide (c.toNat < runCp graphemeRunsAtom.bytes 16) := by
  rw [grapheme_mid_cp]
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]

/-- Atom-level ProofLib V4 proof of `core::unicode::unicode_data::grapheme_extend::lookup_slow`. -/
theorem coreUnicodeGraphemeLookupSlow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom pl)
    (hruns : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom pl)
    (hoffs : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr
        rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom.id)
      (coreUnicodeGraphemeLookupSlowSpec c) := by
  have hrunsBytes : ctx ⊢ ptsTo (pl.atomAddr graphemeRunsAtom.id) .discarded graphemeRunsAtom.bytes :=
    Entails.trans hruns (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
  have hoffsBytes : ctx ⊢ ptsTo (pl.atomAddr graphemeOffsAtom.id) .discarded graphemeOffsAtom.bytes :=
    Entails.trans hoffs (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
  have hLower := graphemeLookupSlow_lower_l2 (onExit := onExit) pl ctx (graphemeEnvCtx pl) hcode rfl rfl
  refine lookupSlow_fnSpecAt_of_v4 rfl rfl hrunsBytes hoffsBytes hLower ?_
  intro tp a0 ab hx0 hc
  have ⟨_, _, hoff_lt, hstep_t, hlast_cp⟩ :=
    validSkipRuns_sound graphemeRunsAtom.bytes graphemeOffsAtom.bytes graphemeTable_valid
  have hn : graphemeRunsAtom.bytes.length / 4 = 33 := by rw [grapheme_runs_len]
  have hmono := strictMono_of_step (n := 33) (f := runCp graphemeRunsAtom.bytes)
    (fun i hi => (hstep_t i (by omega)).1)
  obtain ⟨k, hk_def⟩ : ∃ k, k = findRunIdxAux graphemeRunsAtom.bytes c.toNat 33 0 := ⟨_, rfl⟩
  have ⟨hprev0, hcur_opt, _⟩ := findRunIdxAux_bounds graphemeRunsAtom.bytes c.toNat 33 0
  rw [← hk_def] at hprev0 hcur_opt
  have hprev : ∀ j, j < k → runCp graphemeRunsAtom.bytes j ≤ c.toNat :=
    fun j hj => hprev0 j (Nat.zero_le j) hj
  have hk_lt : k < 33 := by
    rw [hk_def]
    exact findRunIdxAux_lt_of_last (by omega) (by rw [hn] at hlast_cp; omega)
  have hcur : c.toNat < runCp graphemeRunsAtom.bytes k := hcur_opt (by omega)
  obtain ⟨lo0, hlo0_def⟩ : ∃ lo0, lo0 = if c.toNat < runCp graphemeRunsAtom.bytes 16 then 0 else 16 := ⟨_, rfl⟩
  have hlo0_b : lo0 ≤ k ∧ k ≤ lo0 + 16 := by
    have := bsearch_step hmono hk_lt hprev hcur (Nat.zero_le k) (by omega : k ≤ 0 + 32) (by omega : 0 + 16 < 33)
    simpa [← hlo0_def] using this
  have hlo0_le : lo0 ≤ 16 := by rw [hlo0_def]; split <;> omega
  have hlo0_mod : lo0 % 16 = 0 := by rw [hlo0_def]; split <;> omega
  obtain ⟨lo1, hlo1_def⟩ : ∃ lo1, lo1 = if c.toNat < runCp graphemeRunsAtom.bytes (lo0 + 8) then lo0 else lo0 + 8 := ⟨_, rfl⟩
  have hlo1_b : lo1 ≤ k ∧ k ≤ lo1 + 8 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo0_b.1 hlo0_b.2 (by omega : lo0 + 8 < 33)
    simpa [← hlo1_def] using this
  have hlo1_le : lo1 ≤ 24 := by rw [hlo1_def]; split <;> omega
  have hlo1_mod : lo1 % 8 = 0 := by rw [hlo1_def]; split <;> omega
  obtain ⟨lo2, hlo2_def⟩ : ∃ lo2, lo2 = if c.toNat < runCp graphemeRunsAtom.bytes (lo1 + 4) then lo1 else lo1 + 4 := ⟨_, rfl⟩
  have hlo2_b : lo2 ≤ k ∧ k ≤ lo2 + 4 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo1_b.1 hlo1_b.2 (by omega : lo1 + 4 < 33)
    simpa [← hlo2_def] using this
  have hlo2_le : lo2 ≤ 28 := by rw [hlo2_def]; split <;> omega
  have hlo2_mod : lo2 % 4 = 0 := by rw [hlo2_def]; split <;> omega
  obtain ⟨lo3, hlo3_def⟩ : ∃ lo3, lo3 = if c.toNat < runCp graphemeRunsAtom.bytes (lo2 + 2) then lo2 else lo2 + 2 := ⟨_, rfl⟩
  have hlo3_b : lo3 ≤ k ∧ k ≤ lo3 + 2 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo2_b.1 hlo2_b.2 (by omega : lo2 + 2 < 33)
    simpa [← hlo3_def] using this
  have hlo3_le : lo3 ≤ 30 := by rw [hlo3_def]; split <;> omega
  obtain ⟨lo4, hlo4_def⟩ : ∃ lo4, lo4 = if c.toNat < runCp graphemeRunsAtom.bytes (lo3 + 1) then lo3 else lo3 + 1 := ⟨_, rfl⟩
  have hlo4_b : lo4 ≤ k ∧ k ≤ lo4 + 1 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo3_b.1 hlo3_b.2 (by omega : lo3 + 1 < 33)
    simpa [← hlo4_def] using this
  have hlo4_le : lo4 ≤ 31 := by rw [hlo4_def]; split <;> omega
  obtain ⟨lo5, hlo5_def⟩ : ∃ lo5, lo5 = if c.toNat < runCp graphemeRunsAtom.bytes (lo4 + 1) then lo4 else lo4 + 1 := ⟨_, rfl⟩
  have hlo5_b : lo5 ≤ k ∧ k ≤ lo5 + 1 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo4_b.1 hlo4_b.2 (by omega : lo4 + 1 < 33)
    simpa [← hlo5_def] using this
  have hlo5_le : lo5 ≤ 32 := by rw [hlo5_def]; split <;> omega
  have hfin : lo5 + (if runCp graphemeRunsAtom.bytes lo5 ≤ c.toNat then 1 else 0) = k :=
    bsearch_finish hprev hcur hlo5_b.1 hlo5_b.2
  have hsel0 : (if BitVec.ult (a0.truncate 32) 0x10eab#32 = true then 0#64 else 0x10#64) =
      BitVec.ofNat 64 lo0 := by
    rw [hx0, grapheme_ult_mid_iff, hlo0_def]
    by_cases h : c.toNat < runCp graphemeRunsAtom.bytes 16
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hor1 : BitVec.ofNat 64 lo0 ||| 8#64 = BitVec.ofNat 64 (lo0 + 8) :=
    bv64_or_pow2_eq_add (Or.inr (Or.inr rfl)) hlo0_mod (by omega)
  have hsel1 :
      (if BitVec.ult (c <<< 11) (runWord graphemeRunsAtom.bytes (lo0 + 8) <<< 11) = true
       then BitVec.ofNat 64 lo0 else BitVec.ofNat 64 (lo0 + 8)) = BitVec.ofNat 64 lo1 := by
    have := bsearch_step_select_ofNat_eq (c := c) (w := runWord graphemeRunsAtom.bytes (lo0 + 8))
      (lo := lo0) (step := 8) hc (by omega)
    rw [hlo1_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hor2 : BitVec.ofNat 64 lo1 ||| 4#64 = BitVec.ofNat 64 (lo1 + 4) :=
    bv64_or_pow2_eq_add (Or.inr (Or.inl rfl)) hlo1_mod (by omega)
  have hsel2 :
      (if BitVec.ult (c <<< 11) (runWord graphemeRunsAtom.bytes (lo1 + 4) <<< 11) = true
       then BitVec.ofNat 64 lo1 else BitVec.ofNat 64 (lo1 + 4)) = BitVec.ofNat 64 lo2 := by
    have := bsearch_step_select_ofNat_eq (c := c) (w := runWord graphemeRunsAtom.bytes (lo1 + 4))
      (lo := lo1) (step := 4) hc (by omega)
    rw [hlo2_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hor3 : BitVec.ofNat 64 lo2 ||| 2#64 = BitVec.ofNat 64 (lo2 + 2) :=
    bv64_or_pow2_eq_add (Or.inl rfl) hlo2_mod (by omega)
  have hsel3 :
      (if BitVec.ult (c <<< 11) (runWord graphemeRunsAtom.bytes (lo2 + 2) <<< 11) = true
       then BitVec.ofNat 64 lo2 else BitVec.ofNat 64 (lo2 + 2)) = BitVec.ofNat 64 lo3 := by
    have := bsearch_step_select_ofNat_eq (c := c) (w := runWord graphemeRunsAtom.bytes (lo2 + 2))
      (lo := lo2) (step := 2) hc (by omega)
    rw [hlo3_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hsel4 :
      (if BitVec.ult (c <<< 11) (runWord graphemeRunsAtom.bytes (lo3 + 1) <<< 11) = true
       then BitVec.ofNat 64 lo3 else BitVec.ofNat 64 lo3 + 1#64) = BitVec.ofNat 64 lo4 := by
    have := bsearch_step_select_eq (c := c) (w := runWord graphemeRunsAtom.bytes (lo3 + 1))
      (lo := lo3) (step := 1) hc (by omega)
    rw [hlo4_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hsel5 :
      (if BitVec.ult (c <<< 11) (runWord graphemeRunsAtom.bytes (lo4 + 1) <<< 11) = true
       then BitVec.ofNat 64 lo4 else BitVec.ofNat 64 lo4 + 1#64) = BitVec.ofNat 64 lo5 := by
    have := bsearch_step_select_eq (c := c) (w := runWord graphemeRunsAtom.bytes (lo4 + 1))
      (lo := lo4) (step := 1) hc (by omega)
    rw [hlo5_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hselk :
      (if BitVec.ule (c <<< 11) (runWord graphemeRunsAtom.bytes lo5 <<< 11) = true
       then (if (runWord graphemeRunsAtom.bytes lo5 <<< 11 != c <<< 11) = true then 0#32 else 1#32).zeroExtend 64
       else (if (runWord graphemeRunsAtom.bytes lo5 <<< 11 != c <<< 11) = true then 0#32 else 1#32).zeroExtend 64 + 1#64) +
        BitVec.ofNat 64 lo5 = BitVec.ofNat 64 k := by
    simp only [BitVec.ule, decide_eq_true_eq, ← BitVec.le_def]
    rw [shl11_final_inc_v4 (c := c) (w := runWord graphemeRunsAtom.bytes lo5) hc, bv64_ofNat_add_ite1]
    exact congrArg (BitVec.ofNat 64) hfin
  refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap (pl.atomAddr graphemeRunsAtom.id) .discarded graphemeRunsAtom.bytes)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNwRuns => ?_)
  let st := memState2 ⟨.immut .discarded, ⟨pl.atomAddr graphemeRunsAtom.id, graphemeRunsAtom.bytes.length⟩⟩ graphemeRunsAtom.bytes
    ⟨.immut .discarded, ⟨pl.atomAddr graphemeOffsAtom.id, graphemeOffsAtom.bytes.length⟩⟩ graphemeOffsAtom.bytes
  have hStEq : (ptsTo (pl.atomAddr graphemeRunsAtom.id) .discarded graphemeRunsAtom.bytes ∗
      ptsTo (pl.atomAddr graphemeOffsAtom.id) .discarded graphemeOffsAtom.bytes) =
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
    change _ = (ptsTo (pl.atomAddr graphemeRunsAtom.id) .discarded graphemeRunsAtom.bytes ∗
      (ptsTo (pl.atomAddr graphemeOffsAtom.id) .discarded graphemeOffsAtom.bytes ∗ emp)) ∗ emp
    rw [sepConj_emp, sepConj_emp]
  have hWs : st.WellSized := memStateOfEntries_wellSized _ fun i o bs h => by
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | _ + 2 => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
  have hLoadRuns : ∀ i, 4 * i + 4 ≤ graphemeRunsAtom.bytes.length →
      st.loadVal .w32 ⟨0, 4 * i, MemW.w32.bytes⟩ = .int .w32 (runWord graphemeRunsAtom.bytes i) := fun i hi => by
    simp only [st, MemState.loadVal, MemState.readSlice, memState2, memStateOfEntries,
      List.getElem?_cons_zero, Val.decodeLE, MemW.bytes]
    exact congrArg (Val.int .w32) (word32OfBytesLE_readSlice_runWord graphemeRunsAtom.bytes i hi)
  rw [hStEq]
  wp_erased_enter
  -- Load 1: runs[lo0 + 8]
  wp_erased_pure
  rw [show arm64V4Arch.symAddr (graphemeEnvCtx pl) 0 = pl.atomAddr graphemeRunsAtom.id from rfl,
    grapheme_mid_val, hsel0, hor1, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo0 + 8))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns (lo0 + 8) (by rw [grapheme_runs_len]; omega)]
  -- Load 2: runs[lo1 + 4]
  wp_erased_pure
  rw [hx0, hsel1, hor2, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo1 + 4))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns (lo1 + 4) (by rw [grapheme_runs_len]; omega)]
  -- Load 3: runs[lo2 + 2]
  wp_erased_pure
  rw [hsel2, hor3, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo2 + 2))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns (lo2 + 2) (by rw [grapheme_runs_len]; omega)]
  -- Load 4: runs[lo3 + 1]
  wp_erased_pure
  rw [hsel3, bv64_ofNat_add, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo3 + 1))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns (lo3 + 1) (by rw [grapheme_runs_len]; omega)]
  -- Load 5: runs[lo4 + 1]
  wp_erased_pure
  rw [hsel4, bv64_ofNat_add, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo4 + 1))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns (lo4 + 1) (by rw [grapheme_runs_len]; omega)]
  -- Load 6: runs[lo5]
  wp_erased_pure
  rw [hsel5, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * lo5)
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns lo5 (by rw [grapheme_runs_len]; omega)]
  -- Load 7: runs[k]
  wp_erased_pure
  rw [hselk, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * k)
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, grapheme_runs_len]; omega) ?_
  rw [hLoadRuns k (by rw [grapheme_runs_len]; omega)]
  -- Terminator of block 0
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
  simp only [envGetList, envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.map]
  rw [zext_lsr21_eq_runOff]
  by_cases hlast : (0x1f#64).ult (BitVec.ofNat 64 k) = true
  · simp only [hlast, ↓reduceIte]
    have hk32 : k = 32 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlast
      omega
    wp_erased_steps
    rw [← hStEq]
    exact skipScan_v4_blk5_ok (offsBytes := graphemeOffsAtom.bytes) rfl rfl rfl rfl rfl rfl hx0 hc
      (by omega) (by omega)
      (by rw [grapheme_runs_len]; omega)
      (by have := hoff_lt k (by omega); rw [grapheme_offs_len] at this; exact this)
      (by rw [grapheme_offs_len]; exact Nat.le_refl _) (by omega) (hprev (k - 1) (by omega))
      (by simp only [graphemeLookupModel, skipSearchPure, hn, grapheme_offs_len, ← hk_def, hk32]; rfl)
  · simp only [hlast]
    have hk_lt32 : k < 32 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlast
      omega
    rw [← hStEq]
    exact skipScan_v4_blk1_ok (offsBytes := graphemeOffsAtom.bytes) rfl rfl rfl rfl rfl rfl rfl rfl rfl hx0 hc
      (by omega)
      (by rw [grapheme_runs_len]; omega) (hstep_t k (by omega)).2
      (by have := hoff_lt (k + 1) (by omega); omega)
      (by have := hoff_lt (k + 1) (by omega); rw [grapheme_offs_len] at this; omega)
      (fun hpos => hprev (k - 1) (by omega))
      (by simp only [graphemeLookupModel, skipSearchPure, hn, grapheme_offs_len, ← hk_def]
          have hlt33 : k + 1 < 33 := by omega
          simp only [hlt33, ↓reduceIte]
          by_cases hk0 : k = 0 <;> simp [hk0])

/-- Symbol-level `@[fn_spec]` contract for
    `core::unicode::unicode_data::grapheme_extend::lookup_slow`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow"]
theorem coreUnicodeGraphemeLookupSlow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" =
      pl.atomAddr
        rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slowAtom pl)
    (hruns : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom pl)
    (hoffs : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow")
      (coreUnicodeGraphemeLookupSlowSpec c) := by
  rw [hsym]
  exact coreUnicodeGraphemeLookupSlow_atom_ok c hcode hruns hoffs

end VerifiedLibraries.RustStd

end
