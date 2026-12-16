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
import VerifiedLibraries.RustStd.Proofs.Unicode.DefIgnLookupSlowV4

/-!
# `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow` ProofLib V4 Proof

Placement-generic ProofLib V4 verification of
`core::unicode::unicode_data::default_ignorable_code_point::lookup_slow`
(`rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom`)
against `defIgnLookupModel`, exporting both `coreUnicodeDefIgnLookupSlow_atom_ok` and the
`@[fn_spec]` symbol wrapper `coreUnicodeDefIgnLookupSlow_sym_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.SkipSearch

private abbrev defIgnRunsAtom : ObjDataAtom :=
  rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom

private abbrev defIgnOffsAtom : ObjDataAtom :=
  rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom

private theorem defIgn_runs_len : defIgnRunsAtom.bytes.length = 48 := by decide +kernel
private theorem defIgn_offs_len : defIgnOffsAtom.bytes.length = 35 := by decide +kernel
private theorem defIgn_mid_cp : runCp defIgnRunsAtom.bytes 6 = 0xfe00 := by decide +kernel

private def defIgnEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 0 => pl.atomAddr defIgnRunsAtom.id
    | 1 => pl.atomAddr defIgnOffsAtom.id
    | _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem val_ite_w64 (b : Bool) (x y : BitVec 64) :
    (if b = true then Val.int W.w64 x else Val.int W.w64 y) =
    Val.int W.w64 (if b = true then x else y) := by
  cases b <;> rfl

private theorem val_ite_w32 (b : Bool) (x y : BitVec 32) :
    (if b = true then Val.int W.w32 x else Val.int W.w32 y) =
    Val.int W.w32 (if b = true then x else y) := by
  cases b <;> rfl

private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem defIgn_ult_mid_iff (c : BitVec 32) :
    BitVec.ult (c >>> 9) 0x7f#32 = decide (c.toNat < runCp defIgnRunsAtom.bytes 6) := by
  rw [defIgn_mid_cp]
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

/-- Atom-level ProofLib V4 proof of `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow`. -/
theorem coreUnicodeDefIgnLookupSlow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom pl)
    (hruns : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom pl)
    (hoffs : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr
        rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom.id)
      (coreUnicodeDefIgnLookupSlowSpec c) := by
  have hrunsBytes : ctx ⊢ ptsTo (pl.atomAddr defIgnRunsAtom.id) .discarded defIgnRunsAtom.bytes :=
    Entails.trans hruns (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
  have hoffsBytes : ctx ⊢ ptsTo (pl.atomAddr defIgnOffsAtom.id) .discarded defIgnOffsAtom.bytes :=
    Entails.trans hoffs (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
  have hLower := defIgnLookupSlow_lower_l2 (onExit := onExit) pl ctx (defIgnEnvCtx pl) hcode rfl rfl
  refine lookupSlow_fnSpecAt_of_v4 rfl rfl hrunsBytes hoffsBytes hLower ?_
  intro tp a0 ab hx0 hc
  have ⟨_, _, hoff_lt, hstep_t, hlast_cp⟩ :=
    validSkipRuns_sound defIgnRunsAtom.bytes defIgnOffsAtom.bytes defIgnTable_valid
  have hn : defIgnRunsAtom.bytes.length / 4 = 12 := by rw [defIgn_runs_len]
  have hmono := strictMono_of_step (n := 12) (f := runCp defIgnRunsAtom.bytes)
    (fun i hi => (hstep_t i (by omega)).1)
  obtain ⟨k, hk_def⟩ : ∃ k, k = findRunIdxAux defIgnRunsAtom.bytes c.toNat 12 0 := ⟨_, rfl⟩
  have ⟨hprev0, hcur_opt, _⟩ := findRunIdxAux_bounds defIgnRunsAtom.bytes c.toNat 12 0
  rw [← hk_def] at hprev0 hcur_opt
  have hprev : ∀ j, j < k → runCp defIgnRunsAtom.bytes j ≤ c.toNat :=
    fun j hj => hprev0 j (Nat.zero_le j) hj
  have hk_lt : k < 12 := by
    rw [hk_def]
    exact findRunIdxAux_lt_of_last (by omega) (by rw [hn] at hlast_cp; omega)
  have hcur : c.toNat < runCp defIgnRunsAtom.bytes k := hcur_opt (by omega)
  obtain ⟨lo0, hlo0_def⟩ : ∃ lo0, lo0 = if c.toNat < runCp defIgnRunsAtom.bytes 6 then 0 else 6 := ⟨_, rfl⟩
  have hlo0_b : lo0 ≤ k ∧ k ≤ lo0 + 6 := by
    have := bsearch_step hmono hk_lt hprev hcur (Nat.zero_le k) (by omega : k ≤ 0 + 11) (by omega : 0 + 6 < 12)
    simpa [← hlo0_def] using this
  have hlo0_le : lo0 ≤ 6 := by rw [hlo0_def]; split <;> omega
  obtain ⟨lo1, hlo1_def⟩ : ∃ lo1, lo1 = if c.toNat < runCp defIgnRunsAtom.bytes (lo0 + 3) then lo0 else lo0 + 3 := ⟨_, rfl⟩
  have hlo1_b : lo1 ≤ k ∧ k ≤ lo1 + 3 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo0_b.1 hlo0_b.2 (by omega : lo0 + 3 < 12)
    simpa [← hlo1_def] using this
  have hlo1_le : lo1 ≤ 9 := by rw [hlo1_def]; split <;> omega
  obtain ⟨lo2, hlo2_def⟩ : ∃ lo2, lo2 = if c.toNat < runCp defIgnRunsAtom.bytes (lo1 + 1) then lo1 else lo1 + 1 := ⟨_, rfl⟩
  have hlo2_b : lo2 ≤ k ∧ k ≤ lo2 + 2 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo1_b.1 hlo1_b.2 (by omega : lo1 + 1 < 12)
    simpa [← hlo2_def] using this
  have hlo2_le : lo2 ≤ 10 := by rw [hlo2_def]; split <;> omega
  obtain ⟨lo3, hlo3_def⟩ : ∃ lo3, lo3 = if c.toNat < runCp defIgnRunsAtom.bytes (lo2 + 1) then lo2 else lo2 + 1 := ⟨_, rfl⟩
  have hlo3_b : lo3 ≤ k ∧ k ≤ lo3 + 1 := by
    have := bsearch_step hmono hk_lt hprev hcur hlo2_b.1 hlo2_b.2 (by omega : lo2 + 1 < 12)
    simpa [← hlo3_def] using this
  have hlo3_le : lo3 ≤ 11 := by rw [hlo3_def]; split <;> omega
  have hfin : lo3 + (if runCp defIgnRunsAtom.bytes lo3 ≤ c.toNat then 1 else 0) = k :=
    bsearch_finish hprev hcur hlo3_b.1 hlo3_b.2
  have hsel0 : (if BitVec.ult (a0.truncate 32 >>> 9) 0x7f#32 = true then 0#64 else 6#64) =
      BitVec.ofNat 64 lo0 := by
    rw [hx0, defIgn_ult_mid_iff, hlo0_def]
    by_cases h : c.toNat < runCp defIgnRunsAtom.bytes 6
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hsel1 :
      (if BitVec.ult (c <<< 11) (runWord defIgnRunsAtom.bytes (lo0 + 3) <<< 11) = true
       then BitVec.ofNat 64 lo0 else BitVec.ofNat 64 (lo0 + 3)) = BitVec.ofNat 64 lo1 := by
    have := bsearch_step_select_ofNat_eq (c := c) (w := runWord defIgnRunsAtom.bytes (lo0 + 3))
      (lo := lo0) (step := 3) hc (by omega)
    rw [hlo1_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hsel2 :
      (if BitVec.ult (c <<< 11) (runWord defIgnRunsAtom.bytes (lo1 + 1) <<< 11) = true
       then BitVec.ofNat 64 lo1 else BitVec.ofNat 64 lo1 + 1#64) = BitVec.ofNat 64 lo2 := by
    have := bsearch_step_select_eq (c := c) (w := runWord defIgnRunsAtom.bytes (lo1 + 1))
      (lo := lo1) (step := 1) hc (by omega)
    rw [hlo2_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hsel3 :
      (if BitVec.ult (c <<< 11) (runWord defIgnRunsAtom.bytes (lo2 + 1) <<< 11) = true
       then BitVec.ofNat 64 lo2 else BitVec.ofNat 64 lo2 + 1#64) = BitVec.ofNat 64 lo3 := by
    have := bsearch_step_select_eq (c := c) (w := runWord defIgnRunsAtom.bytes (lo2 + 1))
      (lo := lo2) (step := 1) hc (by omega)
    rw [hlo3_def]; dsimp only [runCp]; simpa [BitVec.ult, BitVec.lt_def] using this
  have hselk :
      (if BitVec.ule (c <<< 11) (runWord defIgnRunsAtom.bytes lo3 <<< 11) = true
       then (if (runWord defIgnRunsAtom.bytes lo3 <<< 11 != c <<< 11) = true then 0#32 else 1#32).zeroExtend 64
       else (if (runWord defIgnRunsAtom.bytes lo3 <<< 11 != c <<< 11) = true then 0#32 else 1#32).zeroExtend 64 + 1#64) +
        BitVec.ofNat 64 lo3 = BitVec.ofNat 64 k := by
    simp only [BitVec.ule, decide_eq_true_eq, ← BitVec.le_def]
    rw [shl11_final_inc_v4 (c := c) (w := runWord defIgnRunsAtom.bytes lo3) hc, bv64_ofNat_add_ite1]
    exact congrArg (BitVec.ofNat 64) hfin
  refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap (pl.atomAddr defIgnRunsAtom.id) .discarded defIgnRunsAtom.bytes)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNwRuns => ?_)
  let st := memState2 ⟨.immut .discarded, ⟨pl.atomAddr defIgnRunsAtom.id, defIgnRunsAtom.bytes.length⟩⟩ defIgnRunsAtom.bytes
    ⟨.immut .discarded, ⟨pl.atomAddr defIgnOffsAtom.id, defIgnOffsAtom.bytes.length⟩⟩ defIgnOffsAtom.bytes
  have hStEq : (ptsTo (pl.atomAddr defIgnRunsAtom.id) .discarded defIgnRunsAtom.bytes ∗
      ptsTo (pl.atomAddr defIgnOffsAtom.id) .discarded defIgnOffsAtom.bytes) =
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
    change _ = (ptsTo (pl.atomAddr defIgnRunsAtom.id) .discarded defIgnRunsAtom.bytes ∗
      (ptsTo (pl.atomAddr defIgnOffsAtom.id) .discarded defIgnOffsAtom.bytes ∗ emp)) ∗ emp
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
  have hLoadRuns : ∀ i, 4 * i + 4 ≤ defIgnRunsAtom.bytes.length →
      st.loadVal .w32 ⟨0, 4 * i, MemW.w32.bytes⟩ = .int .w32 (runWord defIgnRunsAtom.bytes i) := fun i hi => by
    simp only [st, MemState.loadVal, MemState.readSlice, memState2, memStateOfEntries,
      List.getElem?_cons_zero, Val.decodeLE, MemW.bytes]
    exact congrArg (Val.int .w32) (word32OfBytesLE_readSlice_runWord defIgnRunsAtom.bytes i hi)
  rw [hStEq]
  wp_erased_enter
  -- Load 1: runs[lo0 + 3]
  wp_erased_pure
  rw [show arm64V4Arch.symAddr (defIgnEnvCtx pl) 0 = pl.atomAddr defIgnRunsAtom.id from rfl,
    hsel0, bv64_ofNat_add, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo0 + 3))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, defIgn_runs_len]; omega) ?_
  rw [hLoadRuns (lo0 + 3) (by rw [defIgn_runs_len]; omega)]
  -- Load 2: runs[lo1 + 1]
  wp_erased_pure
  rw [hx0, hsel1, bv64_ofNat_add, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo1 + 1))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, defIgn_runs_len]; omega) ?_
  rw [hLoadRuns (lo1 + 1) (by rw [defIgn_runs_len]; omega)]
  -- Load 3: runs[lo2 + 1]
  wp_erased_pure
  rw [hsel2, bv64_ofNat_add, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (lo2 + 1))
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, defIgn_runs_len]; omega) ?_
  rw [hLoadRuns (lo2 + 1) (by rw [defIgn_runs_len]; omega)]
  -- Load 4: runs[lo3]
  wp_erased_pure
  rw [hsel3, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * lo3)
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, defIgn_runs_len]; omega) ?_
  rw [hLoadRuns lo3 (by rw [defIgn_runs_len]; omega)]
  -- Load 5: runs[k]
  wp_erased_pure
  rw [hselk, addr_add_shl2]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * k)
    rfl hNwRuns hWs rfl (by simp only [MemW.bytes, defIgn_runs_len]; omega) ?_
  rw [hLoadRuns k (by rw [defIgn_runs_len]; omega)]
  -- Terminator of block 0
  wp_erased_steps
  rw [zext_lsr21_eq_runOff]
  by_cases hlast : (0xa#64).ult (BitVec.ofNat 64 k) = true
  · simp only [hlast, ↓reduceIte]
    have hk11 : k = 11 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlast
      omega
    wp_erased_steps
    rw [← hStEq]
    exact skipScan_v4_blk5_ok (offsBytes := defIgnOffsAtom.bytes) rfl rfl rfl rfl rfl rfl hx0 hc
      (by omega) (by omega)
      (by rw [defIgn_runs_len]; omega)
      (by have := hoff_lt k (by omega); rw [defIgn_offs_len] at this; exact this)
      (by rw [defIgn_offs_len]; exact Nat.le_refl _) (by omega) (hprev (k - 1) (by omega))
      (by simp only [defIgnLookupModel, skipSearchPure, hn, defIgn_offs_len, ← hk_def, hk11]; rfl)
  · simp only [hlast]
    have hk_lt11 : k < 11 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlast
      omega
    rw [← hStEq]
    exact skipScan_v4_blk1_ok (offsBytes := defIgnOffsAtom.bytes) rfl rfl rfl rfl rfl rfl rfl rfl rfl hx0 hc
      (by omega)
      (by rw [defIgn_runs_len]; omega) (hstep_t k (by omega)).2
      (by have := hoff_lt (k + 1) (by omega); omega)
      (by have := hoff_lt (k + 1) (by omega); rw [defIgn_offs_len] at this; omega)
      (fun hpos => hprev (k - 1) (by omega))
      (by simp only [defIgnLookupModel, skipSearchPure, hn, defIgn_offs_len, ← hk_def]
          have hlt12 : k + 1 < 12 := by omega
          simp only [hlt12, ↓reduceIte]
          by_cases hk0 : k = 0 <;> simp [hk0])

/-- Symbol-level `@[fn_spec]` contract for
    `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow"]
theorem coreUnicodeDefIgnLookupSlow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" =
      pl.atomAddr
        rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slowAtom pl)
    (hruns : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom pl)
    (hoffs : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow")
      (coreUnicodeDefIgnLookupSlowSpec c) := by
  rw [hsym]
  exact coreUnicodeDefIgnLookupSlow_atom_ok c hcode hruns hoffs

end VerifiedLibraries.RustStd

end
