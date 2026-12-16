/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMeta
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePool
public import VerifiedLibraries.Mallocng.Proofs.V4.AllocSlotV4
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Slot-Count Table Lookup & Halving Loops in `alloc_slot` (`AllocSlotNewCntBase`)

Pure bounds and ProofLib V4 steppers for `alloc_slot` blocks `37..49, 54..56` (`0x2bc .. 0x358`
and `0x3b0 .. 0x3d0`: `small_cnt_tab` lookup, `med_cnt_tab` lookup, both halving loops, and
post-lookup count branching into `blk 89` (`0x664`) or `blk 50` (`0x35c`)).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

/-! ## 1. Pure Table & Halving-Loop Bounds (`small_cnt_tab`, `med_cnt_tab`) -/

private theorem smallCntTab_bounds_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    cnt * Pure.sizeClassStride s.val ≤ 0xfffff ∧
    (s.val ≤ 6 → cnt * Pure.sizeClassStride s.val + 16 ≤ 2048) := by
  revert s j; decide

theorem smallCntTab_entry_bounds {sc j : Nat} (hsc : sc ≤ 8) (hj : j < 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    cnt * Pure.sizeClassStride sc ≤ 0xfffff ∧
    (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :=
  smallCntTab_bounds_fin ⟨sc, by omega⟩ ⟨j, hj⟩

/-- Properties of a freshly carved `40`-byte `struct meta` slot `m` in state `st`. -/
structure CarvedMetaOk (st : Pure.MallocngState) (m : BitVec 64) : Prop where
  init_eq : st.initDone = 1
  nz : m ≠ 0#64
  align8 : m.toNat % 8 = 0
  min_addr : Pure.PURE_MMAP_MIN_ADDR ≤ m.toNat
  va_bound : m.toNat + 40 ≤ Pure.PURE_USER_VA_LIMIT
  carved : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, m = ma.base + BitVec.ofNat 64 (24 + 40 * k)
  not_free : m ∉ st.freeMetaRing
  fresh : m ∉ st.groups.map Pure.GroupDesc.metaAddr

theorem CarvedMetaOk.of_allocMeta {st st' : Pure.MallocngState} {m : BitVec 64}
    (h : AllocMetaPostPure st st' m) : CarvedMetaOk st' m :=
  ⟨h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Pure model of the first halving loop (`0x308 .. 0x318`) on `cnt` (`1 ≤ cnt ≤ 32`). -/
@[expose] def medHalve1Nat (inUse : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if c % 2 == 1 then c
    else if inUse < 4 * c then medHalve1Nat inUse fuel (c / 2)
    else c

/-- Pure model of the second halving loop (`0x324 .. 0x330`) bounding `cnt * stride ≤ 0xfffff`. -/
@[expose] def medHalve2Nat (stride : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if 0xfffff < c * stride then medHalve2Nat stride fuel (c / 2)
    else c

theorem medHalve1Nat_bounds (inUse : Nat) :
    ∀ (fuel c : Nat), 1 ≤ c → c ≤ 2 ^ fuel →
      let c1 := medHalve1Nat inUse fuel c
      1 ≤ c1 ∧ c1 ≤ c ∧ (c1 % 2 = 1 ∨ 4 * c1 ≤ inUse) ∧
      ((c = 28 ∨ c = 14 ∨ c = 7 ∨ c = 24 ∨ c = 12 ∨ c = 6 ∨ c = 3 ∨
        c = 20 ∨ c = 10 ∨ c = 5) → 3 ≤ c1) ∧
      ((c = 28 ∨ c = 14 ∨ c = 7) → 7 ≤ c1) ∧
      ((c = 20 ∨ c = 10 ∨ c = 5) → 5 ≤ c1) := by
  intro fuel; induction fuel with
  | zero =>
    intro c hlo hhi; obtain rfl : c = 1 := by omega
    simp [medHalve1Nat]
  | succ n ih =>
    intro c hlo hhi; unfold medHalve1Nat
    by_cases hodd : (c % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      exact ⟨hlo, Nat.le_refl c, Or.inl (eq_of_beq hodd),
        fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hf : (c % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
      have heven : c % 2 = 0 := by have : c % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h); omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · simp only [hlt, ↓reduceIte]
        have hc2_hi : c / 2 ≤ 2 ^ n := by have := Nat.pow_succ (2 : Nat) n; omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (c / 2) (by omega) hc2_hi
        exact ⟨h1, by omega, h3,
          fun _ => h4 (by omega), fun _ => h5 (by omega), fun _ => h6 (by omega)⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨hlo, Nat.le_refl c, Or.inr (by omega),
          fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

theorem medHalve2Nat_bounds {sc : Nat} (hsc : sc < 48) :
    ∀ (fuel c : Nat), 1 ≤ c → c ≤ 2 ^ fuel →
      let c2 := medHalve2Nat (Pure.sizeClassStride sc) fuel c
      1 ≤ c2 ∧ c2 ≤ c ∧ c2 * Pure.sizeClassStride sc ≤ 0xfffff ∧
      (sc ≤ 26 → c ≤ 32 → c2 = c) := by
  have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
  have hstr_26 : sc ≤ 26 → Pure.sizeClassStride sc ≤ 3264 := fun hle =>
    (by decide : ∀ s : Fin 27, Pure.sizeClassStride s.val ≤ 3264) ⟨sc, by omega⟩
  intro fuel; induction fuel with
  | zero =>
    intro c hlo hhi; obtain rfl : c = 1 := by omega
    unfold medHalve2Nat; exact ⟨by omega, by omega, by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro c hlo hhi; unfold medHalve2Nat
    by_cases hgt : 0xfffff < c * Pure.sizeClassStride sc
    · simp only [hgt, ↓reduceIte]
      have hc_ge2 : 2 ≤ c := Classical.byContradiction fun h => by
        obtain rfl : c = 1 := by omega
        omega
      have hc2_hi : c / 2 ≤ 2 ^ n := by have := Nat.pow_succ (2 : Nat) n; omega
      obtain ⟨h1, h2, h3, _⟩ := ih (c / 2) (by omega) hc2_hi
      refine ⟨h1, by omega, h3, fun hle26 hle32 => ?_⟩
      have := Nat.mul_le_mul hle32 (hstr_26 hle26); exfalso; omega
    · simp only [hgt, ↓reduceIte]
      exact ⟨hlo, Nat.le_refl c, by omega, fun _ _ => by simp⟩

/-- Explicit witness that `sc = 27` (`med_cnt_tab[27 & 3] = 32`, `stride = 4080`) genuinely
    produces `cnt = 1` with `stride + 16 = 4096 > 2048` when `inUse = 0`. -/
theorem medCnt_sc27_reaches_cnt1 :
    let initCnt := (Pure.medCntTabBytes.getD (27 % 4) 0#8).toNat
    let c1 := medHalve1Nat 0 5 initCnt
    let c2 := medHalve2Nat (Pure.sizeClassStride 27) 5 c1
    c2 = 1 ∧ 2048 < Pure.sizeClassStride 27 + 16 := by
  decide

/-! ## 2. ProofLib V4 Steppers for `small_cnt_tab` & `med_cnt_tab` (`blk 37 .. 46`) -/

private theorem bv64_ugt_iff (a b : BitVec 64) :
    (BitVec.ule b a && !(a - b == 0#64)) = decide (b.toNat < a.toNat) := by
  by_cases h : b.toNat < a.toNat
  · have hle : BitVec.ule b a = true := BitVec.ule_iff_le.mpr (BitVec.le_def.mpr (by omega))
    have hne : (a - b == 0#64) = false := beq_eq_false_iff_ne.mpr fun h0 => by
      have : a = b := by bv_omega
      subst this; omega
    simp [h, hle, hne]
  · by_cases heq : a = b
    · subst heq; simp [BitVec.sub_self]
    · have hlt : a.toNat < b.toNat := by
        have := mt BitVec.eq_of_toNat_eq heq; omega
      have hle : BitVec.ule b a = false := by
        cases h' : BitVec.ule b a
        · rfl
        · have := BitVec.le_def.mp (BitVec.ule_iff_le.mp h'); omega
      simp [h, hle]

private theorem bv64_ule_iff (a b : BitVec 64) :
    (!(BitVec.ule b a && !(a - b == 0#64))) = decide (a.toNat ≤ b.toNat) := by
  rw [bv64_ugt_iff]
  by_cases h : a.toNat ≤ b.toNat
  · have : ¬ b.toNat < a.toNat := by omega
    simp [h, this]
  · have : b.toNat < a.toNat := by omega
    simp [h, this]

private theorem small_idx_bv {sc : Nat} (hsc : sc ≤ 8) :
    BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc) <<< 1 = BitVec.ofNat 64 (3 * sc) :=
  (by decide : ∀ s : Fin 9, BitVec.ofNat 64 s.val + (BitVec.ofNat 64 s.val) <<< 1 =
    BitVec.ofNat 64 (3 * s.val)) ⟨sc, by omega⟩

private theorem small_lsl2_toNat (b : BitVec 8) :
    ((BitVec.zeroExtend 64 b &&& 0xff#64) <<< 2).toNat =
      4 * b.toNat := by
  revert b; decide

/-- Sharp V4 `small_cnt_tab` stepper (`blk 37 -> 38 -> 39 -> 47`) exposing exact
    `j = Pure.exactSmallCntIdx sc x2.toNat`. -/
theorem step_small_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc : Nat} {x2 x4 x19 x21 x22 x24 x25 x26 x27 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hro_sm : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hsc : sc ≤ 8)
    (hcont : ∀ j : Nat, j < 3 → j = Pure.exactSmallCntIdx sc x2.toNat →
      (ctx ∗ F) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 47
        [.int .w64 x2, .int .w64 x4, .int .w64 x19,
          .int .w64 ((Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).zeroExtend 64),
          .int .w64 x21, .int .w64 x22, .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 x24, .int .w64 x25, .int .w64 x26, .int .w64 x27]) :
    (ctx ∗ F) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 37
      [.int .w64 x2, .int .w64 x4, .int .w64 x19, .int .w64 x21, .int .w64 x22,
        .int .w64 (BitVec.ofNat 64 sc), .int .w64 x24, .int .w64 x25, .int .w64 x26,
        .int .w64 x27] := by
  have hsm_id : small_cnt_tabAtom.id = small_cnt_tabAtomId := rfl
  have hsym13 : arm64V4Arch.symAddr envCtx 13 = pl.atomAddr small_cnt_tabAtomId := hSym.symSm
  have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) .discarded
      (Pure.smallCntTabBytes.getD (3 * sc) 0#8) := by
    rw [← hsm_id]; exact Entails.trans hro_sm (roData_smallCnt_u8 (by omega))
  have hro1 : ctx ⊢ ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)) .discarded
      (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8) := by
    rw [← hsm_id]; exact Entails.trans hro_sm (roData_smallCnt_u8 (by omega))
  have hro2 : ctx ⊢ ptsToU8 (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2)) .discarded
      (Pure.smallCntTabBytes.getD (3 * sc + 2) 0#8) := by
    rw [← hsm_id]; exact Entails.trans hro_sm (roData_smallCnt_u8 (by omega))
  have ha1 : pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc) + 1#64 =
      pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1) := by
    rw [BitVec.add_assoc]; congr 1
    exact (by decide : ∀ s : Fin 9, BitVec.ofNat 64 (3 * s.val) + 1#64 = BitVec.ofNat 64 (3 * s.val + 1)) ⟨sc, by omega⟩
  have ha2 : pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc) + 2#64 =
      pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2) := by
    rw [BitVec.add_assoc]; congr 1
    exact (by decide : ∀ s : Fin 9, BitVec.ofNat 64 (3 * s.val) + 2#64 = BitVec.ofNat 64 (3 * s.val + 2)) ⟨sc, by omega⟩
  -- `blk 37`: load `small_cnt_tab[3*sc]`
  wp_erased_enter
  wp_erased_pure
  rw [small_idx_bv hsc, hsym13]
  refine ShallowHelpers.wpOps_load_u8_ro_erased hro0 (by simp [envGet, BitVec.add_comm]) ?_
  wp_erased_pure
  wp_erased_term
  rw [bv64_ule_iff, small_lsl2_toNat]
  by_cases hle0 : 4 * (Pure.smallCntTabBytes.getD (3 * sc) 0#8).toNat ≤ x2.toNat
  · simp only [hle0, decide_true, ↓reduceIte]
    have hj0 : 0 = Pure.exactSmallCntIdx sc x2.toNat := by
      simp only [Pure.exactSmallCntIdx, hle0, ↓reduceIte]
    simpa [Nat.add_zero] using hcont 0 (by omega) hj0
  · simp only [hle0, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- `blk 38`: load `small_cnt_tab[3*sc + 1]`
    wp_erased_enter
    wp_erased_pure
    rw [ha1]
    refine ShallowHelpers.wpOps_load_u8_ro_erased hro1 rfl ?_
    wp_erased_pure
    wp_erased_term
    have hge1 : BitVec.ule ((BitVec.zeroExtend 64 (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8) &&& 0xff#64) <<< 2) x2 =
        decide (4 * (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat ≤ x2.toNat) := by
      rw [← small_lsl2_toNat (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8)]; rfl
    rw [hge1]
    by_cases hle1 : 4 * (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat ≤ x2.toNat
    · simp only [hle1, decide_true, ↓reduceIte]
      have hj1 : 1 = Pure.exactSmallCntIdx sc x2.toNat := by
        simp only [Pure.exactSmallCntIdx, hle0, hle1, ↓reduceIte]
      exact hcont 1 (by omega) hj1
    · simp only [hle1, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `blk 39`: load `small_cnt_tab[3*sc + 2]`
      wp_erased_enter
      wp_erased_pure
      rw [ha2]
      refine ShallowHelpers.wpOps_load_u8_ro_erased hro2 rfl ?_
      wp_erased_pure
      wp_erased_term
      have hj2 : 2 = Pure.exactSmallCntIdx sc x2.toNat := by
        simp only [Pure.exactSmallCntIdx, hle0, hle1, ↓reduceIte]
      exact hcont 2 (by omega) hj2

private theorem med_loop1_bv {c : Nat} (hc : c ≤ 32) :
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c) <<< 2))) =
      BitVec.ofNat 64 (4 * c)) ∧
    (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 c)).sshiftRight 1) =
      BitVec.ofNat 64 (c / 2)) ∧
    ((BitVec.ofNat 64 c &&& 1#64 != 0#64) = (c % 2 == 1)) :=
  (by decide : ∀ k : Fin 33,
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) <<< 2))) =
      BitVec.ofNat 64 (4 * k.val)) ∧
    (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).sshiftRight 1) =
      BitVec.ofNat 64 (k.val / 2)) ∧
    ((BitVec.ofNat 64 k.val &&& 1#64 != 0#64) = (k.val % 2 == 1))) ⟨c, by omega⟩

/-- Steps `blk 42 <-> blk 43 -> blk 41 -> blk 42 | blk 44` (first halving loop). -/
private theorem step_med_loop1_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {x2 x4 x19 x21 x22 x23 x24 x25 x26 x27 : BitVec 64} {F : SepProp} :
    ∀ (fuel c : Nat), 1 ≤ c → c ≤ 32 → c ≤ 2 ^ fuel →
      (F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 44
        [.int .w64 x2, .int .w64 x4, .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 (medHalve1Nat x2.toNat fuel c)),
          .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 x24, .int .w64 x25, .int .w64 x26, .int .w64 x27]) →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 42
        [.int .w64 x2, .int .w64 x4, .int .w64 x19, .int .w64 (BitVec.ofNat 64 c),
          .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 x24, .int .w64 x25, .int .w64 x26, .int .w64 x27] := by
  intro fuel; induction fuel with
  | zero =>
    intro c hlo _ hpow hcont; obtain rfl : c = 1 := by omega
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    simpa [medHalve1Nat] using hcont
  | succ n ih =>
    intro c hlo hhi hpow hcont
    obtain ⟨hlsl2, hasr1, hodd_eq⟩ := med_loop1_bv hhi
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [hodd_eq]
    by_cases hodd : (c % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      simpa [medHalve1Nat, hodd] using hcont
    · have hf : (c % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
      have heven : c % 2 = 0 := by have : c % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h); omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [hlsl2]
      have hult_iff : (!BitVec.ule (BitVec.ofNat 64 (4 * c)) x2) = decide (x2.toNat < 4 * c) := by
        have hlt64 : 4 * c < 2 ^ 64 := by omega
        cases h' : BitVec.ule (BitVec.ofNat 64 (4 * c)) x2
        · have hnot := mt (BitVec.ule_iff_le (x := BitVec.ofNat 64 (4 * c)) (y := x2)).mpr; rw [h'] at hnot
          have h1 : ¬ 4 * c ≤ x2.toNat := fun hc =>
            hnot (by simp) (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact hc))
          simp [show x2.toNat < 4 * c by omega]
        · have h1 := BitVec.le_def.mp (BitVec.ule_iff_le.mp h')
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at h1
          simp [show ¬ x2.toNat < 4 * c by omega]
      rw [hult_iff]
      by_cases hlt : x2.toNat < 4 * c
      · simp only [hlt, decide_true, ↓reduceIte]
        wp_erased_enter
        wp_erased_pure
        wp_erased_term
        rw [hasr1]
        refine ih (c / 2) (by omega) (by omega) (by have := Nat.pow_succ (2 : Nat) n; omega) ?_
        simpa [medHalve1Nat, hf, hlt] using hcont
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        simpa [medHalve1Nat, hf, hlt] using hcont

private theorem med_loop2_smull_bv {sc c : Nat} (hsc : sc < 48) (hc : c ≤ 32) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride sc))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 c)).signExtend 64) =
      BitVec.ofNat 64 (c * Pure.sizeClassStride sc) :=
  (by decide : ∀ (s : Fin 48) (k : Fin 33),
    ((BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride s.val))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 k.val)).signExtend 64) =
    BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val)) ⟨sc, hsc⟩ ⟨c, by omega⟩

/-- Steps `blk 46 <-> blk 45 -> blk 46 | blk 47` (second halving loop). -/
private theorem step_med_loop2_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sc : Nat} {x2 x4 x19 x21 x22 x23 x24 x25 x26 : BitVec 64} {F : SepProp}
    (hsc : sc < 48) :
    ∀ (fuel c : Nat), 1 ≤ c → c ≤ 32 → c ≤ 2 ^ fuel →
      (F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 47
        [.int .w64 x2, .int .w64 x4, .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 (medHalve2Nat (Pure.sizeClassStride sc) fuel c)),
          .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 x24, .int .w64 x25, .int .w64 x26,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))]) →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 46
        [.int .w64 0xfffff#64, .int .w64 x2, .int .w64 x4, .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 c), .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 x24, .int .w64 x25, .int .w64 x26,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
  have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
  intro fuel; induction fuel with
  | zero =>
    intro c hlo _ hpow hcont; obtain rfl : c = 1 := by omega
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [med_loop2_smull_bv hsc (c := 1) (by omega), bv64_ugt_iff]
    have hle : ¬ (0xfffff#64 : BitVec 64).toNat < (BitVec.ofNat 64 (1 * Pure.sizeClassStride sc)).toNat := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 * Pure.sizeClassStride sc < 2 ^ 64)]
      have : 0xfffff % 2 ^ 64 = 0xfffff := by decide
      omega
    simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    simpa [medHalve2Nat] using hcont
  | succ n ih =>
    intro c hlo hhi hpow hcont
    obtain ⟨_, hasr1, _⟩ := med_loop1_bv hhi
    have hprod_lt64 : c * Pure.sizeClassStride sc < 2 ^ 64 := by
      have := Nat.mul_le_mul hhi hstr_max; have : 32 * 131056 < 2 ^ 64 := by decide
      omega
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [med_loop2_smull_bv hsc hhi, bv64_ugt_iff,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt64]
    have hff : (0xfffff : Nat) % 2 ^ 64 = 0xfffff := by decide
    rw [hff]
    by_cases hgt : 0xfffff < c * Pure.sizeClassStride sc
    · simp only [hgt, decide_true, ↓reduceIte]
      have hc_ge2 : 2 ≤ c := Classical.byContradiction fun _ => by
        obtain rfl : c = 1 := by omega
        omega
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [hasr1]
      refine ih (c / 2) (by omega) (by omega) (by have := Nat.pow_succ (2 : Nat) n; omega) ?_
      simpa [medHalve2Nat, hgt] using hcont
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      simpa [medHalve2Nat, hgt] using hcont

private theorem medCntTab_bounds {r : Nat} (hr : r < 4) :
    let c0 := (Pure.medCntTabBytes.getD r 0#8).toNat
    1 ≤ c0 ∧ c0 ≤ 32 ∧ (r < 3 → c0 = 28 ∨ c0 = 24 ∨ c0 = 20) :=
  (by decide : ∀ k : Fin 4, let c0 := (Pure.medCntTabBytes.getD k.val 0#8).toNat
    1 ≤ c0 ∧ c0 ≤ 32 ∧ (k.val < 3 → c0 = 28 ∨ c0 = 24 ∨ c0 = 20)) ⟨r, hr⟩

private theorem sc_mod4_sext_bv {sc : Nat} (hsc : sc < 48) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 3#32))) =
      BitVec.ofNat 64 (sc % 4) :=
  (by decide : ∀ s : Fin 48,
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 3#32))) =
      BitVec.ofNat 64 (s.val % 4)) ⟨sc, hsc⟩

/-- Sharp V4 `med_cnt_tab` stepper (`blk 40 -> 42..46 -> 47`) exposing exact
    `medHalve2Nat`/`medHalve1Nat` count from `x2.toNat`. -/
theorem step_med_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc : Nat} {x2 x4 x19 x22 x23 x24 x25 x26 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hro_med : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hsc : sc < 48)
    (hcont : ∀ cnt : Nat, 1 ≤ cnt → cnt ≤ 32 →
      cnt * Pure.sizeClassStride sc ≤ 0xfffff → (sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) →
      cnt = medHalve2Nat (Pure.sizeClassStride sc) 5
        (medHalve1Nat x2.toNat 5 ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)) →
      (ctx ∗ F) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 47
        [.int .w64 x2, .int .w64 x4, .int .w64 x19, .int .w64 (BitVec.ofNat 64 cnt),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 x22, .int .w64 x23,
          .int .w64 x24, .int .w64 x25, .int .w64 x26,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))]) :
    (ctx ∗ F) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 40
      [.int .w64 x2, .int .w64 x4, .int .w64 x19, .int .w64 (BitVec.ofNat 64 sc),
        .int .w64 x22, .int .w64 x23, .int .w64 x24, .int .w64 x25, .int .w64 x26,
        .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
  have hmed_id : med_cnt_tabAtom.id = med_cnt_tabAtomId := rfl
  have hsym14 : arm64V4Arch.symAddr envCtx 14 = pl.atomAddr med_cnt_tabAtomId := hSym.symMed
  let c0 := (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat
  obtain ⟨hc0_lo, hc0_hi, hc0_lt3⟩ := medCntTab_bounds (r := sc % 4) (by omega)
  have hbMed_zext : (Pure.medCntTabBytes.getD (sc % 4) 0#8).zeroExtend 64 = BitVec.ofNat 64 c0 :=
    (by decide : ∀ r : Fin 4, (Pure.medCntTabBytes.getD r.val 0#8).zeroExtend 64 =
      BitVec.ofNat 64 (Pure.medCntTabBytes.getD r.val 0#8).toNat) ⟨sc % 4, by omega⟩
  have hro_b : ctx ⊢ ptsToU8 (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)) .discarded
      (Pure.medCntTabBytes.getD (sc % 4) 0#8) := by
    rw [← hmed_id]; exact Entails.trans hro_med (roData_medCnt_u8 (by omega))
  -- `blk 40`: load `med_cnt_tab[sc % 4]`
  wp_erased_enter
  wp_erased_pure
  rw [hsym14, sc_mod4_sext_bv hsc]
  refine ShallowHelpers.wpOps_load_u8_ro_erased hro_b rfl ?_
  wp_erased_pure
  wp_erased_term
  rw [hbMed_zext]
  let c1 := medHalve1Nat x2.toNat 5 c0
  have hc1_props := medHalve1Nat_bounds x2.toNat 5 c0 hc0_lo (by dsimp [c0]; omega)
  have hc1_hi : c1 ≤ 32 := by dsimp [c1]; have := hc1_props.2.1; omega
  let c2 := medHalve2Nat (Pure.sizeClassStride sc) 5 c1
  have hc2_props := medHalve2Nat_bounds hsc 5 c1 hc1_props.1 (by omega)
  have hc2_hi : c2 ≤ 32 := by dsimp [c2]; have := hc2_props.2.1; omega
  refine step_med_loop1_v4 5 c0 hc0_lo hc0_hi (by dsimp [c0]; omega) ?_
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  rw [BitVec.zero_or]
  refine step_med_loop2_v4 hsc 5 c1 hc1_props.1 hc1_hi (by omega) ?_
  refine hcont c2 hc2_props.1 hc2_hi hc2_props.2.2.1 (fun hle26 hmod3 => ?_) rfl
  dsimp only [c2]; rw [hc2_props.2.2.2 hle26 hc1_hi]
  rcases hc0_lt3 hmod3 with h | h | h
  · exact hc1_props.2.2.2.1 (Or.inl h)
  · exact hc1_props.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact hc1_props.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))

/-! ## 3. Post-Lookup Branching (`blk 47 -> 48/49/54/55/56 -> blk 89 | blk 50`) -/

private theorem cnt_join_bv {sc cnt : Nat} (hsc : sc < 48) (hcnt : cnt ≤ 32) :
    (BitVec.ofNat 64 (Pure.sizeClassStride sc) * BitVec.ofNat 64 cnt =
      BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) ∧
    (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) + 0x10#64 =
      BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc + 16)) ∧
    ((BitVec.ofNat 64 cnt <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 cnt) ∧
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt) <<< 2) <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 (4 * cnt)) :=
  (by decide : ∀ (s : Fin 48) (k : Fin 33),
    (BitVec.ofNat 64 (Pure.sizeClassStride s.val) * BitVec.ofNat 64 k.val =
      BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val)) ∧
    (BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val) + 0x10#64 =
      BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val + 16)) ∧
    ((BitVec.ofNat 64 k.val <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 k.val) ∧
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) <<< 2) <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 (4 * k.val))) ⟨sc, hsc⟩ ⟨cnt, by omega⟩

/-- Steps `blk 48` (`0x344 .. 0x358`, `2 ≤ cnt ≤ 32`) into `blk 89` (`0x664`) or `blk 50` (`0x35c`). -/
private theorem step_cnt_48_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sc cnt : Nat} {x2 x4 x19 x21 x22 x23 x25 x26 x27 : BitVec 64} {F : SepProp}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcnt31_sm : sc ≤ 8 → cnt ≤ 31) (hfit_le6 : sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hcont_89 : cnt ≤ 31 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 89
        [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)), .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x26,
          .int .w64 (BitVec.ofNat 64 cnt)])
    (hcont_50 : 7 ≤ sc → 2048 < cnt * Pure.sizeClassStride sc + 16 →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 50
        [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)), .int .w64 x2,
          .int .w64 x4, .int .w64 (BitVec.ofNat 64 (4 * cnt)), .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x25, .int .w64 x27]) :
    F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 48
      [.int .w64 2048#64, .int .w64 x2, .int .w64 x4, .int .w64 x19,
        .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x25, .int .w64 x26,
        .int .w64 x27, .int .w64 (BitVec.ofNat 64 cnt)] := by
  obtain ⟨hmul, hadd16, _, hlsl4⟩ := cnt_join_bv hsc hcnt32
  have hprod_lt : cnt * Pure.sizeClassStride sc + 16 < 2 ^ 64 := by omega
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  rw [hmul, hadd16, bv64_ule_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hprod_lt]
  have h2048 : (2048 : Nat) % 2 ^ 64 = 2048 := by decide
  rw [h2048]
  by_cases hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048
  · simp only [hfit, decide_true, ↓reduceIte]
    have hcnt31 : cnt ≤ 31 := by
      by_cases hle8 : sc ≤ 8
      · exact hcnt31_sm hle8
      · have hf := (by decide : ∀ s : Fin 48, 9 ≤ s.val → 160 ≤ Pure.sizeClassStride s.val) ⟨sc, hsc⟩
        dsimp only at hf; have := Nat.mul_le_mul_left cnt (hf (by omega)); omega
    exact hcont_89 hcnt31 hfit
  · simp only [hfit, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgt : 2048 < cnt * Pure.sizeClassStride sc + 16 := by omega
    have hsc7 : 7 ≤ sc := Classical.byContradiction fun h => by have := hfit_le6 (by omega); omega
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [hlsl4]
    exact hcont_50 hsc7 hgt

/-- Sharp V4 post-lookup join (`blk 47 -> 48/49/54/55/56`) into `blk 89` (`0x664`) or `blk 50` (`0x35c`). -/
theorem step_join_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sc cnt : Nat} {x2 x19 x21 x22 x23 x25 x26 x27 : BitVec 64} {F : SepProp}
    (hsc : sc < 48) (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hsm_bnd : sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31)
    (hfit_le6 : sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hmed_ge3 : 9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt)
    (hcont_89 : ∀ cnt' : Nat,
      cnt' = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) →
      2 ≤ cnt' → cnt' ≤ 31 → cnt' * Pure.sizeClassStride sc + 16 ≤ 2048 →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 89
        [.int .w64 (BitVec.ofNat 64 (cnt' * Pure.sizeClassStride sc)), .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 cnt'), .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x26,
          .int .w64 (BitVec.ofNat 64 cnt')])
    (hcont_50 : ∀ cnt' : Nat,
      cnt' = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) →
      7 ≤ sc → 1 ≤ cnt' → cnt' ≤ 32 → cnt' * Pure.sizeClassStride sc ≤ 0xfffff → (cnt' = 1 → 27 ≤ sc) →
      2048 < cnt' * Pure.sizeClassStride sc + 16 →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 50
        [.int .w64 (BitVec.ofNat 64 (cnt' * Pure.sizeClassStride sc)), .int .w64 x2,
          .int .w64 4096#64, .int .w64 (BitVec.ofNat 64 (4 * cnt')), .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 cnt'), .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x25, .int .w64 x27]) :
    F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 47
      [.int .w64 x2, .int .w64 4096#64, .int .w64 x19, .int .w64 (BitVec.ofNat 64 cnt),
        .int .w64 x21, .int .w64 x22, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x25, .int .w64 x26,
        .int .w64 x27] := by
  obtain ⟨_, _, hsxtw, _⟩ := cnt_join_bv hsc hcnt32
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  rw [hsxtw]
  have h4096 : (4096#64 : BitVec 64) >>> 1 = 2048#64 := by decide
  rw [h4096]
  have heq1_iff : (BitVec.truncate 32 (BitVec.ofNat 64 cnt) - 1#32 == 0#32) = (cnt == 1) :=
    (by decide : ∀ k : Fin 33, (BitVec.truncate 32 (BitVec.ofNat 64 k.val) - 1#32 == 0#32) = (k.val == 1))
      ⟨cnt, by omega⟩
  rw [heq1_iff]
  by_cases hc1 : cnt = 1
  · subst hc1
    simp only [beq_self_eq_true, ↓reduceIte]
    have hsc9 : 9 ≤ sc := Classical.byContradiction fun h => by have := (hsm_bnd (by omega)).1; omega
    obtain ⟨_, hadd16_1, _, _⟩ := cnt_join_bv hsc (cnt := 1) (by omega); rw [Nat.one_mul] at hadd16_1
    have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
      (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [hadd16_1, bv64_ugt_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64)]
    have h2048 : (2048 : Nat) % 2 ^ 64 = 2048 := by decide
    rw [h2048]
    by_cases hgt1 : 2048 < Pure.sizeClassStride sc + 16
    · simp only [hgt1, decide_true, ↓reduceIte]
      have hsc27 : 27 ≤ sc := Classical.byContradiction fun hlt27 => by
        by_cases hm3 : sc % 4 < 3
        · have := hmed_ge3 hsc9 (by omega) hm3; omega
        · have hf := (by decide : ∀ s : Fin 27, s.val % 4 = 3 → Pure.sizeClassStride s.val + 16 ≤ 2048) ⟨sc, by omega⟩
          dsimp only at hf; have := hf (by omega); omega
      have hcnt'_eq : (1 : Nat) = (if (1 : Nat) == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else 1) := by
        have hnot : ¬ (Pure.sizeClassStride sc + 16 ≤ 2048) := by omega
        simp [hnot]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [BitVec.zero_or]
      simpa [Nat.one_mul] using hcont_50 1 hcnt'_eq (by omega) (by omega) (by omega) hprod (fun _ => hsc27) (by omega)
    · simp only [hgt1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hle1 : Pure.sizeClassStride sc + 16 ≤ 2048 := by omega
      have hcnt'_eq : (2 : Nat) = (if (1 : Nat) == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else 1) := by
        simp [hle1]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      exact step_cnt_48_v4 hsc (cnt := 2) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
        (fun hc31 hfit => hcont_89 2 hcnt'_eq (by omega) hc31 hfit)
        (fun hsc7 hgt => hcont_50 2 hcnt'_eq hsc7 (by omega) (by omega) (by omega) (fun _ => by omega) hgt)
  · have hne1 : (cnt == 1) = false := beq_eq_false_iff_ne.mpr hc1
    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
    have hcnt2 : 2 ≤ cnt := by omega
    have hcnt'_eq : cnt = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) := by
      simp [hne1]
    exact step_cnt_48_v4 hsc hcnt2 hcnt32 hprod (fun hle8 => (hsm_bnd hle8).2) hfit_le6
      (fun hc31 hfit => hcont_89 cnt hcnt'_eq hcnt2 hc31 hfit)
      (fun hsc7 hgt => hcont_50 cnt hcnt'_eq hsc7 (by omega) hcnt32 hprod (fun _ => by omega) hgt)

/-! ## 4. Sharp Slot-Count Predicate & Nested / Small-Usage Root Bounds -/

theorem medHalve1Nat_eq_pure (inUse : Nat) :
    ∀ (fuel c : Nat), medHalve1Nat inUse fuel c = Pure.medHalve1Pure inUse fuel c
  | 0, _ => rfl
  | fuel + 1, c => by
    unfold medHalve1Nat Pure.medHalve1Pure
    by_cases hodd : (c % 2 == 1) = true
    · simp [hodd]
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · simp [hlt, medHalve1Nat_eq_pure inUse fuel (c / 2)]
      · simp [hlt]

theorem medHalve2Nat_eq_pure (stride : Nat) :
    ∀ (fuel c : Nat), medHalve2Nat stride fuel c = Pure.medHalve2Pure stride fuel c
  | 0, _ => rfl
  | fuel + 1, c => by
    unfold medHalve2Nat Pure.medHalve2Pure
    by_cases hgt : 0xfffff < c * stride
    · simp [hgt, medHalve2Nat_eq_pure stride fuel (c / 2)]
    · simp [hgt]

/-- Exact post-`blk 47`/`blk 54` slot count `cnt'` produced by `alloc_slot` for `sc < 48`
    given `inUse = (st.usageByClass.getD sc 0#64).toNat`. -/
@[expose] def ReachableSlotCnt (sc inUse cnt' : Nat) : Prop :=
  cnt' = Pure.exactAllocSlotCnt sc inUse

theorem ReachableSlotCnt.to_weak {sc inUse cnt' : Nat} (h : ReachableSlotCnt sc inUse cnt') :
    if sc ≤ 8 then
      ∃ j < 3, cnt' = (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    else
      let c0 := (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat
      let c2 := medHalve2Nat (Pure.sizeClassStride sc) 5 (medHalve1Nat inUse 5 c0)
      cnt' = if c2 == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else c2 := by
  unfold ReachableSlotCnt Pure.exactAllocSlotCnt at h
  by_cases hsc8 : sc ≤ 8
  · simp only [hsc8, ↓reduceIte] at h ⊢
    exact ⟨Pure.exactSmallCntIdx sc inUse, Pure.exactSmallCntIdx_lt_3 sc inUse, h⟩
  · simp only [hsc8, ↓reduceIte, Pure.allocSlotCnt, Pure.allocSlotBaseCnt] at h ⊢
    rw [medHalve1Nat_eq_pure, medHalve2Nat_eq_pure]
    exact h

private def iterEvenHalveCnt : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => if c % 2 == 1 then c else iterEvenHalveCnt k (c / 2)

private theorem medHalve1Nat_exists_iter (inUse : Nat) :
    ∀ fuel c, ∃ k ≤ fuel, medHalve1Nat inUse fuel c = iterEvenHalveCnt k c
  | 0, _ => ⟨0, Nat.le_refl 0, rfl⟩
  | fuel + 1, c => by
    unfold medHalve1Nat
    by_cases hodd : (c % 2 == 1) = true
    · exact ⟨0, Nat.zero_le _, by simp [hodd, iterEvenHalveCnt]⟩
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · obtain ⟨k, hk, heq⟩ := medHalve1Nat_exists_iter inUse fuel (c / 2)
        exact ⟨k + 1, Nat.succ_le_succ hk, by simp [hlt, iterEvenHalveCnt, hodd, heq]⟩
      · exact ⟨0, Nat.zero_le _, by simp [hlt, iterEvenHalveCnt]⟩

private theorem small_nested_bounds_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    cnt * Pure.sizeClassStride s.val + 16 ≤ 2048 →
      let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride s.val + 12)
      s.val ≤ 19 ∧ s.val ≠ 16 ∧ s.val ≠ 18 ∧ 2 ≤ cnt ∧ cnt ≤ 31 ∧
      s.val < pSc ∧ pSc ≤ 23 ∧
      (Pure.isSwissSmallChainSc s.val = true → Pure.isSwissSmallChainSc pSc = true) := by
  revert s j; decide

private theorem med_nested_bounds_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let c0 := (Pure.medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let c2 := medHalve2Nat (Pure.sizeClassStride s.val) 5 (iterEvenHalveCnt k.val c0)
    let cnt := if c2 == 1 && decide (Pure.sizeClassStride s.val + 16 ≤ 2048) then 2 else c2
    cnt * Pure.sizeClassStride s.val + 16 ≤ 2048 →
      let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride s.val + 12)
      s.val ≤ 19 ∧ s.val ≠ 16 ∧ s.val ≠ 18 ∧ 2 ≤ cnt ∧ cnt ≤ 31 ∧
      s.val < pSc ∧ pSc ≤ 23 ∧
      (Pure.isSwissSmallChainSc s.val = true → Pure.isSwissSmallChainSc pSc = true) := by
  revert s k; decide

/-- Whenever `alloc_slot` enters the nested branch (`cnt * sizeClassStride sc + 16 ≤ 2048`) from
    a reachable slot count `ReachableSlotCnt sc inUse cnt`, the child size class satisfies
    `sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ 2 ≤ cnt ≤ 31`, parent class `pSc` satisfies `sc < pSc ≤ 23`,
    and `isSwissSmallChainSc` is preserved from `sc` to `pSc`. -/
theorem nested_branch_sc_bounds {sc inUse cnt : Nat}
    (hsc : sc < 48)
    (hcnt : ReachableSlotCnt sc inUse cnt)
    (hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :
    let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12)
    sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧
    2 ≤ cnt ∧ cnt ≤ 31 ∧
    sc < pSc ∧ pSc ≤ 23 ∧
    (Pure.isSwissSmallChainSc sc = true → Pure.isSwissSmallChainSc pSc = true) := by
  have hcnt := hcnt.to_weak
  by_cases hsc8 : sc ≤ 8
  · simp only [hsc8, ↓reduceIte] at hcnt
    obtain ⟨j, hj, rfl⟩ := hcnt
    exact small_nested_bounds_fin ⟨sc, by omega⟩ ⟨j, hj⟩ hfit
  · simp only [hsc8, ↓reduceIte] at hcnt
    obtain ⟨k, hk, hk_eq⟩ :=
      medHalve1Nat_exists_iter inUse 5 ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)
    rw [hk_eq] at hcnt
    rw [hcnt] at hfit ⊢
    exact med_nested_bounds_fin ⟨sc, hsc⟩ ⟨k, by omega⟩ (by dsimp only; omega) hfit

private theorem med_root_smallUsage_fin (s : Fin 48) (u : Fin 8) :
    9 ≤ s.val →
    let c0 := (Pure.medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let c2 := medHalve2Nat (Pure.sizeClassStride s.val) 5 (medHalve1Nat u.val 5 c0)
    let cnt := if c2 == 1 && decide (Pure.sizeClassStride s.val + 16 ≤ 2048) then 2 else c2
    2048 < cnt * Pure.sizeClassStride s.val + 16 →
      ((s.val % 4 = 0 ∧ cnt ≤ 7 ∧ (s.val ≤ 44 → cnt = 7)) ∨
       (s.val % 4 = 1 ∧ cnt = 3) ∨
       (s.val % 4 = 2 ∧ cnt = 5) ∨
       (s.val = 23 ∧ cnt = 2) ∨
       (27 ≤ s.val ∧ s.val % 4 = 3 ∧ cnt = 1)) ∧
      (Pure.isSwissSmallChainSc s.val = true → Pure.isSwissRetainedRootSc s.val = true) := by
  revert s u; decide

/-- Exact characterization of `cnt` entering the root `mmap` branch (`2048 < cnt * stride + 16`)
    when `inUse < 8`. -/
theorem root_branch_smallUsage_bounds {sc inUse cnt : Nat}
    (hsc : sc < 48)
    (hinUse : inUse < 8)
    (hcnt : ReachableSlotCnt sc inUse cnt)
    (hgt : 2048 < cnt * Pure.sizeClassStride sc + 16) :
    7 ≤ sc ∧
    ((sc ≤ 8 ∧ 4 ≤ cnt ∧ cnt ≤ 31) ∨
     (9 ≤ sc ∧ sc % 4 = 0 ∧ cnt ≤ 7 ∧ (sc ≤ 44 → cnt = 7)) ∨
     (9 ≤ sc ∧ sc % 4 = 1 ∧ cnt = 3) ∨
     (9 ≤ sc ∧ sc % 4 = 2 ∧ cnt = 5) ∨
     (sc = 23 ∧ cnt = 2) ∨
     (27 ≤ sc ∧ sc % 4 = 3 ∧ cnt = 1)) ∧
    (Pure.isSwissSmallChainSc sc = true → Pure.isSwissRetainedRootSc sc = true) := by
  have hcnt := hcnt.to_weak
  by_cases hsc8 : sc ≤ 8
  · simp only [hsc8, ↓reduceIte] at hcnt
    obtain ⟨j, hj, rfl⟩ := hcnt
    obtain ⟨hc4, hc31, _, hfit6⟩ := smallCntTab_entry_bounds hsc8 hj
    have hsc7 : 7 ≤ sc := Classical.byContradiction fun h => by have := hfit6 (by omega); omega
    have hns : Pure.isSwissSmallChainSc sc = false :=
      (by decide : ∀ s : Fin 9, 7 ≤ s.val → Pure.isSwissSmallChainSc s.val = false) ⟨sc, by omega⟩ hsc7
    exact ⟨hsc7, Or.inl ⟨hsc8, hc4, hc31⟩, fun h => by rw [hns] at h; nomatch h⟩
  · simp only [hsc8, ↓reduceIte] at hcnt
    have h9 : 9 ≤ sc := by omega
    rw [hcnt] at hgt ⊢
    obtain ⟨hcases, hsw⟩ := med_root_smallUsage_fin ⟨sc, hsc⟩ ⟨inUse, hinUse⟩ h9 hgt
    refine ⟨by omega, ?_, hsw⟩
    rcases hcases with ⟨hm0, hc7, h44⟩ | ⟨hm1, hc3⟩ | ⟨hm2, hc5⟩ | hc23 | hc27
    · exact Or.inr (Or.inl ⟨h9, hm0, hc7, h44⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h9, hm1, hc3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, hm2, hc5⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc27))))

end VerifiedLibraries.Mallocng

end
