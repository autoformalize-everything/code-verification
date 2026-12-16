/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplFast
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Shared V4 `__unlock`, `get_stride`, & Slot-Offset Cycling (`BLK 20..22, 41..46`, `MallocImplCycling`)

Verifies the first two stages of the shared `__libc_malloc_impl` V4 tail (`BLK 20 -> 41 -> 47`)
used by both the slotted path (`sc < 48`) and the individual-`mmap` path (`sc = 63`):
1. `step_unlock_stride_blk20`: `__unlock(&__malloc_lock)` and `get_stride(g)` (`BLK 20 -> 21/22/40 -> 41`).
2. `step_cycling_blk41`: slot-offset cycling & power-of-two mask reduction (`BLK 41 -> 42/43 -> 45/46 -> 47`),
   handling both initialized (`some (b3, off16)`) and uninitialized (`none`) free-slot headers via
   `wpOps_cons_load_uninit_w8_erased` (`@0x368`) and `wpOps_cons_load_uninit_w16_erased` (`@0x370`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.ErasedSteps

/-! ## 1. V4 `__unlock` Spec & Free-Slot Header Predicates -/

/-- Minimal V4 call spec for `__unlock(&__malloc_lock)` / `__lock(&__malloc_lock)` in
    single-threaded mode: preserves `ptsToU32 lockAddr .full 0#32`. -/
@[expose] def mallocLockNoopV4Spec (lockAddr : BitVec 64) : V4CallSpec SepProp where
  cc := miCcUnlock
  pre := fun args => ⌜args = [.int .w64 lockAddr]⌝ ∗ ptsToU32 lockAddr .full 0#32
  post := fun _ rets => ⌜rets = []⌝ ∗ ptsToU32 lockAddr .full 0#32

/-- The 3-byte cycling header `[slot - 3 .. slot - 1]` of a free slot before `step_cycling_blk41`. -/
@[expose] def slotHdr3Sep (slot : BitVec 64) : Option (BitVec 8 × BitVec 16) → SepProp
  | none => ptsToUninit (slot - 3#64) 1 ∗ ptsToUninit (slot - 2#64) 2
  | some (b3, off16) => ptsToU8 (slot - 3#64) .full b3 ∗ ptsToU16 (slot - 2#64) .full off16

/-- Post-cycling 3-byte header ownership at `[slot - 3 .. slot - 1]`: `slot - 3` is always
    materialized after `@0x368`, while `slot - 2` is materialized iff `BLK 42` (`@0x370`) ran. -/
@[expose] def slotHdr3OutSep (slot : BitVec 64) (b3 : BitVec 8) : Option (BitVec 16) → SepProp
  | none => ptsToU8 (slot - 3#64) .full b3 ∗ ptsToUninit (slot - 2#64) 2
  | some off16 => ptsToU8 (slot - 3#64) .full b3 ∗ ptsToU16 (slot - 2#64) .full off16

theorem slotSep_free_eq_hdr3 (g : Pure.GroupDesc) (idx : Nat) (hdr3 : Option (BitVec 8 × BitVec 16)) :
    slotSep g (.free hdr3, idx) =
      (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        slotHdr3Sep (g.slotAddr idx) hdr3 ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  have hsub3 : (g.slotAddr idx - 4#64) + 1#64 = g.slotAddr idx - 3#64 := by bv_omega
  have hsub2 : (g.slotAddr idx - 3#64) + 1#64 = g.slotAddr idx - 2#64 := by bv_omega
  cases hdr3 with
  | none =>
      unfold slotSep slotHdr3Sep; dsimp only
      have hu3 : ptsToUninit (g.slotAddr idx - 3#64) 3 =
          (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2) := by
        rw [ptsToUninit_add (by decide : 1 + 2 ≤ 2 ^ 64)]
        change (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit ((g.slotAddr idx - 3#64) + 1#64) 2) = _
        rw [hsub2]
      rw [hu3, sepConj_assoc]
  | some p =>
      rcases p with ⟨b3, off16⟩
      unfold slotSep slotHdr3Sep; dsimp only
      have h1 := ptsTo_append (addr := g.slotAddr idx - 4#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := [b3] ++ leBytes16 off16) (by simp [leBytes16])
      have h2 := ptsTo_append (addr := g.slotAddr idx - 3#64) (dq := .full)
        (bs1 := [b3]) (bs2 := leBytes16 off16) (by simp [leBytes16])
      change (ptsTo (g.slotAddr idx - 4#64) .full ([0#8] ++ ([b3] ++ leBytes16 off16)) ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4)) = _
      rw [h1]
      change (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        ptsTo ((g.slotAddr idx - 4#64) + 1#64) .full ([b3] ++ leBytes16 off16)) ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4) = _
      rw [hsub3, h2]
      change (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        (ptsTo (g.slotAddr idx - 3#64) .full [b3] ∗
          ptsTo ((g.slotAddr idx - 3#64) + 1#64) .full (leBytes16 off16))) ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4) = _
      rw [hsub2, sepConj_assoc]; rfl

theorem slotHdr3OutSep_bupd_uninit (slot : BitVec 64) (b3 : BitVec 8) (o2 : Option (BitVec 16)) :
    slotHdr3OutSep slot b3 o2 ⊢ |==> (ptsToUninit (slot - 3#64) 1 ∗ ptsToUninit (slot - 2#64) 2) := by
  have hb1 : ptsToU8 (slot - 3#64) .full b3 ⊢ |==> ptsToUninit (slot - 3#64) 1 :=
    ptsTo_uninit_of_full (slot - 3#64) [b3]
  cases o2 with
  | none =>
      unfold slotHdr3OutSep
      exact Entails.trans (sepConj_mono_left _ hb1) (bupd_frame_r _ _)
  | some off16 =>
      unfold slotHdr3OutSep
      have hb2 : ptsToU16 (slot - 2#64) .full off16 ⊢ |==> ptsToUninit (slot - 2#64) 2 := by
        have hl : (leBytes16 off16).length = 2 := by simp [leBytes16]
        rw [← hl]; exact ptsTo_uninit_of_full (slot - 2#64) (leBytes16 off16)
      exact Entails.trans (sepConj_mono hb1 hb2) (bupd_sepConj _ _)

/-! ## 2. V4 `__unlock` & `get_stride` (`BLK 20 -> 21/22/40 -> 41`) -/

/-- V4 `__unlock(&__malloc_lock)` and `get_stride(g)` (`BLK 20 -> 21/22/40 -> 41`). -/
theorem step_unlock_stride_blk20 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {ctx F : SepProp} [SepPersistent ctx]
    {g : Pure.GroupDesc} {v19 v20 v21 v23 : BitVec 64}
    (hpl : MallocngPlacement pl)
    (henv : MallocImplEnvOk pl envCtx)
    (hunl : envCtx.calls miSymUnlock miCcUnlock (mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)))
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hlast : g.lastIdx < 32)
    (hmp52 : g.mapPages < 2 ^ 52)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hcont : (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 41
        [.int .w64 v20,
         .int .w64 v19,
         .int .w64 v21,
         .int .w64 g.metaAddr,
         .int .w64 v23,
         .int .w64 (BitVec.ofNat 64 g.stride)]) :
    (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 20
        [.int .w64 v20,
         .int .w64 v19,
         .int .w64 v21,
         .int .w64 (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64),
         .int .w64 g.metaAddr,
         .int .w64 v23] := by
  have hlo8 := mi_packMetaFlags_lo8_and1f (lastIdx := g.lastIdx) (freeable := g.freeable)
    (sc := g.sc) (mapPages := g.mapPages) hlast
  have hhi52 := packMetaFlags_and_hi52 (lastIdx := g.lastIdx) (freeable := g.freeable)
    (sc := g.sc) (mapPages := g.mapPages) hmp52
  have hlast_ne0_case : g.lastIdx ≠ 0 → g.sc < 48 ∧ g.stride = Pure.sizeClassStride g.sc := fun hne => by
    have h48 : g.sc < 48 := by rcases hsc_cases with h | ⟨_, h0, _⟩; exact h; exact absurd h0 hne
    exact ⟨h48, Pure.groupStride_multi_slot h48 (Or.inl hne)⟩
  have hmp0_case : g.mapPages = 0 → g.sc < 48 ∧ g.stride = Pure.sizeClassStride g.sc := fun h0 => by
    have h48 : g.sc < 48 := by rcases hsc_cases with h | ⟨_, _, hpos⟩; exact h; omega
    exact ⟨h48, Pure.groupStride_multi_slot h48 (Or.inr h0)⟩
  have hmp_pos_stride : g.lastIdx = 0 → 0 < g.mapPages →
      BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 g.stride := fun hl0 hpos => by
    have hstr : g.stride = g.mapPages * 4096 - 16 := by
      unfold Pure.GroupDesc.stride Pure.groupStride; simp [hl0, hpos]
    rw [hstr]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
  have hlast_beq : (BitVec.ofNat 64 g.lastIdx == 0#64) = decide (g.lastIdx = 0) := by
    by_cases h0 : g.lastIdx = 0
    · simp [h0]
    · have hne : BitVec.ofNat 64 g.lastIdx ≠ 0#64 := fun heq => by
        have htn := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn; omega
      simp [h0, beq_false_of_ne hne]
  have hmp_beq : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = decide (g.mapPages = 0) := by
    by_cases h0 : g.mapPages = 0
    · simp [h0]
    · have hne : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := fun heq => by
        have htn := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn; omega
      simp [h0, beq_false_of_ne hne]
  have hgo40 : ∀ (hsc48 : g.sc < 48), g.stride = Pure.sizeClassStride g.sc →
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU64 (g.metaAddr + 32#64) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) ⊢
        miWp envCtx cfg ab post tailPost onExit 40
          [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr, .int .w64 v23] :=
    fun hsc48 hstr => by
      refine Entails.trans (Q := ctx ∗ ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          (ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ F)) (by sep_perm) ?_
      exact step_stride_blk40 henv hsc_ro hsc48 hstr (Entails.trans (by sep_perm) hcont)
  wp_erased_enter_l2
  mi_v4_pures
  let lockAddr := pl.atomAddr malloc_lockAtom.id
  let rCall : SepProp :=
    ctx ∗ ptsToU64 (g.metaAddr + 32#64) .full
      (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F
  refine Entails.trans
    (Q := (mallocLockNoopV4Spec lockAddr).pre (envGetList _ [0]) ∗ rCall)
    (by
      dsimp only [mallocLockNoopV4Spec, envGetList, List.map, mi_envGet_zero, rCall, lockAddr]
      rw [henv.symLock, hpl.sym_malloc_lock, bv64_add_page_lo12]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _))))
    (wpOps_cons_call_0_erased (P := rCall) (QPost := ptsToU32 lockAddr .full 0#32)
      hunl
      (by dsimp only [mallocLockNoopV4Spec]; exact sepConj_elim_right _ _)
      (fun _ hne => by
        dsimp only [mallocLockNoopV4Spec]
        exact pure_sepConj_elim_left fun h => nomatch (hne h))
      ?_)
  mi_v4_pures
  let rLoad8 : SepProp :=
    ptsToU32 lockAddr .full 0#32 ∗ ctx ∗
    ptsTo (g.metaAddr + 32#64 + 1#64) .full
      ((leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)).drop 1) ∗ F
  refine Entails.trans (Q := ptsToU8 (g.metaAddr + 32#64) .full
      ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8) ∗ rLoad8)
    (by dsimp only [rCall, rLoad8]; rw [mi_ptsToU64_eq_u8_rest (g.metaAddr + 32#64)]; sep_perm)
    (wpOps_load_u8_erased rfl ?_)
  mi_v4_pures
  apply wpOps_nil_erased
  refine wpTerm_condBr_eq
    (c := !decide (g.lastIdx = 0))
    (tVals := [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr, .int .w64 v23])
    (fVals := [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr, .int .w64 v23])
    (by dsimp only [mi_envGet_zero, Val.asBool]; rw [hlo8]; simp only [bne, hlast_beq])
    rfl rfl ?_
  have hrepack : (ptsToU8 (g.metaAddr + 32#64) .full
      ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8) ∗ rLoad8) ⊢
      (ctx ∗ ptsToU32 lockAddr .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) := by
    rw [mi_ptsToU64_eq_u8_rest (g.metaAddr + 32#64)]; dsimp only [rLoad8]; sep_perm
  refine Entails.trans hrepack ?_
  by_cases hl0 : g.lastIdx = 0
  · simp only [show decide (g.lastIdx = 0) = true from decide_eq_true hl0,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    mi_v4_pures
    let rLoad64 : SepProp := ctx ∗ ptsToU32 lockAddr .full 0#32 ∗ F
    refine Entails.trans (Q := ptsToU64 (g.metaAddr + 32#64) .full
        (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ rLoad64)
      (by dsimp only [rLoad64]; sep_perm) (wpOps_load_u64_erased rfl ?_)
    mi_v4_pures
    apply wpOps_nil_erased
    refine wpTerm_condBr_eq
      (c := decide (g.mapPages = 0))
      (tVals := [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr, .int .w64 v23])
      (fVals := [.int .w64 v20,
                 .int .w64 v19,
                 .int .w64 v21,
                 .int .w64 g.metaAddr,
                 .int .w64 v23,
                 .int .w64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)])
      (by dsimp only [mi_envGet_zero, Val.asBool]; rw [hhi52, hmp_beq])
      rfl rfl ?_
    refine Entails.trans (Q := ctx ∗ ptsToU32 lockAddr .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
      (by dsimp only [rLoad64]; sep_perm) ?_
    by_cases hmp0 : g.mapPages = 0
    · simp only [show decide (g.mapPages = 0) = true from decide_eq_true hmp0, ↓reduceIte]
      have ⟨h48, hstr⟩ := hmp0_case hmp0
      exact hgo40 h48 hstr
    · simp only [show decide (g.mapPages = 0) = false from decide_eq_false hmp0,
        Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
      wp_erased_enter_l2
      mi_v4_pures
      apply wpOps_nil_erased
      refine mi_wpTerm_br_eq
        (argVals := [.int .w64 v20,
                     .int .w64 v19,
                     .int .w64 v21,
                     .int .w64 g.metaAddr,
                     .int .w64 v23,
                     .int .w64 (BitVec.ofNat 64 g.stride)])
        (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
            rw [hhi52, hmp_pos_stride hl0 hpos])
        ?_
      exact hcont
  · simp only [show decide (g.lastIdx = 0) = false from decide_eq_false hl0,
      Bool.not_false, ↓reduceIte]
    have ⟨h48, hstr⟩ := hlast_ne0_case hl0
    exact hgo40 h48 hstr

/-! ## 3. V4 Slot-Offset Cycling & Mask Reduction (`BLK 41 -> 42/43 -> 45/46 -> 47`) -/

private def cycMaskNat (maxOff : Nat) : Nat :=
  let m1 := maxOff ||| (maxOff / 2)
  let m2 := m1 ||| (m1 / 4)
  m2 ||| (m2 / 16)

private theorem cycMaskNat_props {k : Nat} (hk : k < 256) :
    cycMaskNat k < 256 ∧ cycMaskNat k < 2 * (k + 1) := by
  have h16 : ∀ (hi lo : Fin 16),
      cycMaskNat (hi.val * 16 + lo.val) < 256 ∧
      cycMaskNat (hi.val * 16 + lo.val) < 2 * (hi.val * 16 + lo.val + 1) := by decide
  have h := h16 ⟨k / 16, by omega⟩ ⟨k % 16, by omega⟩
  dsimp only at h
  rwa [show (k / 16) * 16 + k % 16 = k by omega] at h

private theorem bv64_or_ofNat_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  have hor_lt : a ||| b < 256 := Nat.or_lt_two_pow (n := 8) ha hb
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_or, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]

private theorem bv64_lsr_ofNat_lt4096 {a s : Nat} (ha : a < 4096) :
    BitVec.ofNat 64 a >>> s = BitVec.ofNat 64 (a / 2 ^ s) := by
  have hdiv_lt : a / 2 ^ s ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a / 2 ^ s < 2 ^ 64)]

private theorem sxtw32_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
  simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem sxtw32_ofNat32_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have htr : BitVec.ofNat 32 n = BitVec.truncate 32 (BitVec.ofNat 64 n) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [htr]; exact sxtw32_ofNat_lt2p31 hn

private theorem ze64_tr32_and_ff_lt256 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v &&& 0xff#32)).toNat < 256 := by
  have hlt : (BitVec.truncate 32 v &&& 0xff#32).toNat < 256 := by
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (n := 8) (by decide)
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

private theorem ze64_u16_inc_and_ff_lt256 (v : BitVec 16) :
    (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 v + 1#32) &&& 0xff#32)).toNat < 256 := by
  have hlt : ((BitVec.zeroExtend 32 v + 1#32) &&& 0xff#32).toNat < 256 := by
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (n := 8) (by decide)
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

private theorem bv64_eq_ofNat_toNat (v : BitVec 64) : v = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem cyc_add_neg4 (x : BitVec 64) : x + 0xfffffffffffffffc#64 = x - 4#64 := by bv_omega
private theorem cyc_add_neg3 (x : BitVec 64) : x + 0xfffffffffffffffd#64 = x - 3#64 := by bv_omega
private theorem cyc_add_neg2 (x : BitVec 64) : x + 0xfffffffffffffffe#64 = x - 2#64 := by bv_omega

private theorem cyc_blk46_arith {maxSlack rawOff : Nat}
    (hraw : rawOff < 256) (hgt : maxSlack / 16 < rawOff) :
    let maxOff := maxSlack / 16
    let m := cycMaskNat maxOff
    let off1 := rawOff &&& m
    let off := if maxOff < off1 then off1 - (maxOff + 1) else off1
    off ≤ 255 ∧ off ≤ maxOff ∧
    (BitVec.ofNat 64 maxOff ||| BitVec.ofNat 64 maxSlack >>> 5) = BitVec.ofNat 64 (maxOff ||| maxOff / 2) ∧
    let m1 := maxOff ||| maxOff / 2
    let m2 := m1 ||| m1 / 4
    ((BitVec.ofNat 64 m1 ||| BitVec.ofNat 64 m1 >>> 2) = BitVec.ofNat 64 m2) ∧
    ((BitVec.ofNat 64 m2 ||| BitVec.ofNat 64 m2 >>> 4) = BitVec.ofNat 64 m) ∧
    (BitVec.truncate 32 (BitVec.ofNat 64 rawOff) &&& BitVec.truncate 32 (BitVec.ofNat 64 m) =
      BitVec.ofNat 32 off1) ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 off1) = BitVec.ofNat 64 off1) ∧
    ((BitVec.ofNat 64 maxOff).ult (BitVec.ofNat 64 off1) = decide (maxOff < off1)) ∧
    ((if (BitVec.ofNat 64 maxOff).ult (BitVec.ofNat 64 off1) = true then
        BitVec.ofNat 32 off1 + ~~~BitVec.truncate 32 (BitVec.ofNat 64 maxOff)
      else BitVec.ofNat 32 off1) = BitVec.ofNat 32 off) ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 off) = BitVec.ofNat 64 off) ∧
    ((BitVec.ofNat 64 maxOff).ult (BitVec.signExtend 64 (BitVec.ofNat 32 off)) = false) := by
  intro maxOff m off1 off
  have hmo_256 : maxOff < 256 := by dsimp only [maxOff]; omega
  have hms_4096 : maxSlack < 4096 := by dsimp only [maxOff] at hmo_256; omega
  have ⟨hm_256, hm_bnd⟩ := cycMaskNat_props hmo_256
  have hm1_256 : (maxOff ||| maxOff / 2) < 256 := Nat.or_lt_two_pow (n := 8) hmo_256 (by omega)
  have hm2_256 : ((maxOff ||| maxOff / 2) ||| (maxOff ||| maxOff / 2) / 4) < 256 :=
    Nat.or_lt_two_pow (n := 8) hm1_256 (by omega)
  have hoff1_le_m : off1 ≤ m := Nat.and_le_right
  have hoff1_256 : off1 < 256 := by omega
  have hoff_le_mo : off ≤ maxOff := by dsimp only [off]; split <;> omega
  have hoff_256 : off < 256 := by omega
  have hdiv32 : maxSlack / 2 ^ 5 = maxOff / 2 := by dsimp only [maxOff]; omega
  have hstep1 : BitVec.ofNat 64 maxOff ||| BitVec.ofNat 64 maxSlack >>> 5 =
      BitVec.ofNat 64 (maxOff ||| maxOff / 2) := by
    rw [bv64_lsr_ofNat_lt4096 hms_4096, hdiv32, bv64_or_ofNat_lt256 hmo_256 (by omega)]
  have hstep2 : BitVec.ofNat 64 (maxOff ||| maxOff / 2) |||
      BitVec.ofNat 64 (maxOff ||| maxOff / 2) >>> 2 =
      BitVec.ofNat 64 ((maxOff ||| maxOff / 2) ||| (maxOff ||| maxOff / 2) / 4) := by
    rw [bv64_lsr_ofNat_lt4096 (s := 2) (by omega), bv64_or_ofNat_lt256 hm1_256 (by omega)]
  have hstep3 : BitVec.ofNat 64 ((maxOff ||| maxOff / 2) ||| (maxOff ||| maxOff / 2) / 4) |||
      BitVec.ofNat 64 ((maxOff ||| maxOff / 2) ||| (maxOff ||| maxOff / 2) / 4) >>> 4 =
      BitVec.ofNat 64 m := by
    rw [bv64_lsr_ofNat_lt4096 (s := 4) (by omega), bv64_or_ofNat_lt256 hm2_256 (by omega)]; rfl
  have hand32 : BitVec.truncate 32 (BitVec.ofNat 64 rawOff) &&&
      BitVec.truncate 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 off1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, BitVec.truncate, off1,
      Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 32), Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]
  have hze1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 off1) = BitVec.ofNat 64 off1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64)]
  have hult1 : (BitVec.ofNat 64 maxOff).ult (BitVec.ofNat 64 off1) = decide (maxOff < off1) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64)]
  have hsel : (if (BitVec.ofNat 64 maxOff).ult (BitVec.ofNat 64 off1) = true then
        BitVec.ofNat 32 off1 + ~~~BitVec.truncate 32 (BitVec.ofNat 64 maxOff)
      else BitVec.ofNat 32 off1) = BitVec.ofNat 32 off := by
    rw [hult1]; dsimp only [off]
    by_cases hc : maxOff < off1
    · simp only [hc, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_not, BitVec.truncate,
        Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : off1 - (maxOff + 1) < 2 ^ 32)]
      omega
    · simp [hc]
  have hze2 : BitVec.zeroExtend 64 (BitVec.ofNat 32 off) = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have hult2 : (BitVec.ofNat 64 maxOff).ult (BitVec.signExtend 64 (BitVec.ofNat 32 off)) = false := by
    rw [sxtw32_ofNat32_lt2p31 (by omega)]
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), decide_eq_false_iff_not]; omega
  exact ⟨by omega, hoff_le_mo, hstep1, hstep2, hstep3, hand32, hze1, hult1, hsel, hze2, hult2⟩

/-- V4 `BLK 43 -> 45 -> 46/47` stepper: checks `[slot - 4] = 0#8` and reduces `rawOff < 256` into
    `off ≤ min 255 ((g.stride - 4 - req) / 16)`. -/
private theorem step_cycling_blk43 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {F : SepProp} {g : Pure.GroupDesc} {idx req rawOff : Nat}
    (_hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hraw : rawOff < 256)
    (hcont : ∀ off : Nat,
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ F) ⊢
        miWp envCtx cfg ab post tailPost onExit 47
          [.int .w64 (g.slotAddr idx),
           .int .w64 (BitVec.ofNat 64 req),
           .int .w64 (g.groupAddr + 16#64),
           .int .w64 (BitVec.ofNat 64 off),
           .int .w64 g.metaAddr,
           .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 0#64,
           .int .w64 (g.slotEndAddr idx)]) :
    (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 43
        [.int .w64 (g.slotAddr idx),
         .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (g.groupAddr + 16#64),
         .int .w64 (BitVec.ofNat 64 rawOff),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
         .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
         .int .w64 (g.slotEndAddr idx)] := by
  let maxSlack := g.stride - 4 - req
  let maxOff := maxSlack / 16
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hstr_le : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left _ (by omega)
  have hmaxOff_lt64 : maxOff < 2 ^ 64 := by dsimp only [maxOff, maxSlack]; omega
  have hraw_lt2p31 : rawOff < 2 ^ 31 := by omega
  have hraw_lt64 : rawOff < 2 ^ 64 := by omega
  have huge_eq : (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rawOff))).ule (BitVec.ofNat 64 maxOff) =
      decide (rawOff ≤ maxOff) := by
    rw [sxtw32_ofNat_lt2p31 hraw_lt2p31]
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmaxOff_lt64, Nat.mod_eq_of_lt hraw_lt64]
  have hle_fit : rawOff ≤ maxOff → 16 * rawOff + req + 4 ≤ g.stride := fun hle => by
    dsimp only [maxOff, maxSlack] at hle; omega
  have hraw255 : rawOff ≤ 255 := by omega
  have hfit_of_le : ∀ off : Nat, off ≤ maxOff → 16 * off + req + 4 ≤ g.stride := fun off hle => by
    dsimp only [maxOff, maxSlack] at hle; omega
  wp_erased_enter_l2
  mi_v4_pures
  refine wpOps_load_u8_erased (by dsimp only [mi_envGet_zero, Val.as64]; exact cyc_add_neg4 _) ?_
  mi_v4_pures
  apply wpOps_nil_erased
  refine wpTerm_condBr_eq (c := true)
    (tVals := [.int .w64 (g.slotAddr idx),
               .int .w64 (BitVec.ofNat 64 req),
               .int .w64 (g.groupAddr + 16#64),
               .int .w64 (BitVec.ofNat 64 rawOff),
               .int .w64 g.metaAddr,
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 maxSlack),
               .int .w64 (BitVec.ofNat 64 maxOff),
               .int .w64 (g.slotEndAddr idx)])
    (fVals := []) rfl rfl rfl ?_
  simp only [↓reduceIte]
  wp_erased_enter_l2
  mi_v4_pures
  apply wpOps_nil_erased
  refine wpTerm_condBr_eq
    (c := decide (rawOff ≤ maxOff))
    (tVals := [.int .w64 (g.slotAddr idx),
               .int .w64 (BitVec.ofNat 64 req),
               .int .w64 (g.groupAddr + 16#64),
               .int .w64 (BitVec.ofNat 64 rawOff),
               .int .w64 g.metaAddr,
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 0#64,
               .int .w64 (g.slotEndAddr idx)])
    (fVals := [.int .w64 (g.slotAddr idx),
               .int .w64 (BitVec.ofNat 64 req),
               .int .w64 (g.groupAddr + 16#64),
               .int .w64 (BitVec.ofNat 64 rawOff),
               .int .w64 g.metaAddr,
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 maxSlack),
               .int .w64 (BitVec.ofNat 64 maxOff),
               .int .w64 (g.slotEndAddr idx)])
    (by dsimp only [mi_envGet_zero, Val.asBool]; exact huge_eq) rfl rfl ?_
  by_cases hle : rawOff ≤ maxOff
  · simp only [hle, decide_true, ↓reduceIte]
    exact hcont rawOff hraw255 (hle_fit hle)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgt : maxSlack / 16 < rawOff := Nat.lt_of_not_ge hle
    have ⟨hoff255, hoff_le, hs1, hs2, hs3, hand32, hze1, _, hsel, hze2, hult2⟩ :=
      cyc_blk46_arith hraw hgt
    let off := if maxOff < (rawOff &&& cycMaskNat maxOff)
               then (rawOff &&& cycMaskNat maxOff) - (maxOff + 1)
               else (rawOff &&& cycMaskNat maxOff)
    wp_erased_enter_l2
    mi_v4_pures
    apply wpOps_nil_erased
    refine wpTerm_condBr_eq
      (c := false)
      (tVals := [])
      (fVals := [.int .w64 (g.slotAddr idx),
                 .int .w64 (BitVec.ofNat 64 req),
                 .int .w64 (g.groupAddr + 16#64),
                 .int .w64 (BitVec.ofNat 64 off),
                 .int .w64 g.metaAddr,
                 .int .w64 (BitVec.ofNat 64 idx),
                 .int .w64 0#64,
                 .int .w64 (g.slotEndAddr idx)])
      (by dsimp only [mi_envGet_zero, Val.asBool]
          rw [hs1, hs2, hs3, hand32, hze1, hsel, hult2])
      rfl
      (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
          rw [hs1, hs2, hs3, hand32, hze1, hsel, hze2])
      ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hcont off hoff255 (hfit_of_le off hoff_le)

private theorem cyc_blk41_arith {g : Pure.GroupDesc} {idx req : Nat}
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT) :
    (g.groupAddr + 16#64) + BitVec.ofNat 64 g.stride * BitVec.ofNat 64 idx = g.slotAddr idx ∧
    BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req - 4#64 = BitVec.ofNat 64 (g.stride - 4 - req) ∧
    (BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req - 4#64) >>> 4 =
      BitVec.ofNat 64 ((g.stride - 4 - req) / 16) ∧
    g.slotAddr idx + (BitVec.ofNat 64 g.stride - 4#64) = g.slotEndAddr idx := by
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hmul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right g.stride (by omega)
  have hstr_le : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left _ (by omega)
  have hstr_lt : g.stride < 2 ^ 64 := by omega
  have hidx_lt : idx < 2 ^ 64 := by
    have : 4 ≤ g.stride := by omega
    have : idx * 4 ≤ idx * g.stride := Nat.mul_le_mul_left idx this
    omega
  have hslot : (g.groupAddr + 16#64) + BitVec.ofNat 64 g.stride * BitVec.ofNat 64 idx = g.slotAddr idx := by
    dsimp only [Pure.GroupDesc.slotAddr]
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hmc : g.stride * idx = idx * g.stride := Nat.mul_comm _ _
    simp [BitVec.toNat_add, BitVec.toNat_mul, hmc, Nat.mod_eq_of_lt hstr_lt,
      Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt (by omega : idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64)]
  have hsub : BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req - 4#64 =
      BitVec.ofNat 64 (g.stride - 4 - req) := by
    have h1 : BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req = BitVec.ofNat 64 (g.stride - req) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)]; omega))]
      simp [Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.stride - req < 2 ^ 64)]
    rw [h1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp [Nat.mod_eq_of_lt (by omega : g.stride - req < 2 ^ 64)]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : g.stride - req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 - req < 2 ^ 64)]; omega
  have hlsr : (BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req - 4#64) >>> 4 =
      BitVec.ofNat 64 ((g.stride - 4 - req) / 16) := by
    rw [hsub]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : g.stride - 4 - req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (g.stride - 4 - req) / 16 < 2 ^ 64)]
  have hend : g.slotAddr idx + (BitVec.ofNat 64 g.stride - 4#64) = g.slotEndAddr idx := by
    dsimp only [Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr]
    have hsub4 : BitVec.ofNat 64 g.stride - 4#64 = BitVec.ofNat 64 (g.stride - 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt hstr_lt]; omega))]
      simp [Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64)]
    rw [hsub4, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hsm : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + (g.stride - 4) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64)]
    omega
  exact ⟨hslot, hsub, hlsr, hend⟩

/-- V4 slot-offset cycling (`BLK 41 -> 42/43 -> 45/46 -> 47`) over the 4-byte slot header only
    (framing the slot payload untouched in `F`), supporting both `hdr3 = none` (uninit reads at
    `@0x368` and `@0x370`) and `hdr3 = some (b3, off16)` (initialized reads) with zero `|==>`. -/
theorem step_cycling_blk41 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {F : SepProp} {g : Pure.GroupDesc} {idx req : Nat} {v19 : BitVec 64}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hcont : ∀ (off : Nat) (b3 : BitVec 8) (o2 : Option (BitVec 16)),
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        slotHdr3OutSep (g.slotAddr idx) b3 o2 ∗ F) ⊢
        miWp envCtx cfg ab post tailPost onExit 47
          [.int .w64 (g.slotAddr idx),
           .int .w64 (BitVec.ofNat 64 req),
           .int .w64 (g.groupAddr + 16#64),
           .int .w64 (BitVec.ofNat 64 off),
           .int .w64 g.metaAddr,
           .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 0#64,
           .int .w64 (g.slotEndAddr idx)]) :
    (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
      slotHdr3Sep (g.slotAddr idx) hdr3 ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 41
        [.int .w64 (BitVec.ofNat 64 req),
         .int .w64 v19,
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 g.stride)] := by
  have ⟨hslot, hsub, hlsr, hend⟩ := cyc_blk41_arith hidx_le hfit0 hva
  let off0 := (BitVec.zeroExtend 64 (BitVec.truncate 32 v19 &&& 0xff#32)).toNat
  have hoff0_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 v19 &&& 0xff#32) =
      BitVec.ofNat 64 off0 := bv64_eq_ofNat_toNat _
  have hoff0_256 : off0 < 256 := ze64_tr32_and_ff_lt256 v19
  have hgo43 : ∀ (b3 : BitVec 8) (o2 : Option (BitVec 16)) (rawOff : Nat), rawOff < 256 →
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        slotHdr3OutSep (g.slotAddr idx) b3 o2 ∗ F) ⊢
        miWp envCtx cfg ab post tailPost onExit 43
          [.int .w64 (g.slotAddr idx),
           .int .w64 (BitVec.ofNat 64 req),
           .int .w64 (g.groupAddr + 16#64),
           .int .w64 (BitVec.ofNat 64 rawOff),
           .int .w64 g.metaAddr,
           .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
           .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
           .int .w64 (g.slotEndAddr idx)] :=
    fun b3 o2 rawOff hraw => by
      refine Entails.trans
        (Q := ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
          (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            slotHdr3OutSep (g.slotAddr idx) b3 o2 ∗ F)) (by sep_perm) ?_
      exact step_cycling_blk43 hidx_le hfit0 hva hraw fun off h255 hfit =>
        Entails.trans (by sep_perm) (hcont off b3 o2 h255 hfit)
  wp_erased_enter_l2
  mi_v4_pures
  refine wpOps_load_u64_erased rfl ?_
  mi_v4_pures
  cases hdr3 with
  | none =>
      unfold slotHdr3Sep
      let r1 : SepProp :=
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        ptsToUninit (g.slotAddr idx - 2#64) 2 ∗ F
      refine Entails.trans (Q := ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ r1)
        (by dsimp only [r1]; sep_perm)
        (wpOps_cons_load_uninit_w8_erased (by dsimp only [mi_envGet_zero, Val.as64]; rw [hslot, cyc_add_neg3]) fun b3 => ?_)
      mi_v4_pures
      apply wpOps_nil_erased
      refine wpTerm_condBr_eq
        (c := (BitVec.zeroExtend 32 b3 == 0#32))
        (tVals := [.int .w64 (g.slotAddr idx),
                   .int .w64 (BitVec.ofNat 64 req),
                   .int .w64 (g.groupAddr + 16#64),
                   .int .w64 (BitVec.ofNat 64 off0),
                   .int .w64 g.metaAddr,
                   .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
                   .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
                   .int .w64 (g.slotEndAddr idx)])
        (fVals := [.int .w64 (g.slotAddr idx),
                   .int .w64 (BitVec.ofNat 64 req),
                   .int .w64 (g.groupAddr + 16#64),
                   .int .w64 g.metaAddr,
                   .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
                   .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
                   .int .w64 (g.slotEndAddr idx)])
        rfl
        (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
            rw [hslot, hoff0_eq, hlsr, hsub, hend])
        (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
            rw [hslot, hlsr, hsub, hend])
        ?_
      by_cases hb3 : (BitVec.zeroExtend 32 b3 == 0#32) = true
      · simp only [hb3, ↓reduceIte]
        refine Entails.trans ?_ (hgo43 b3 none off0 hoff0_256)
        unfold slotHdr3OutSep; dsimp only [r1]; sep_perm
      · rw [show (BitVec.zeroExtend 32 b3 == 0#32) = false from Bool.eq_false_iff.mpr hb3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2
        mi_v4_pures
        let r2 : SepProp :=
          ptsToU8 (g.slotAddr idx - 3#64) .full b3 ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ F
        refine Entails.trans (Q := ptsToUninit (g.slotAddr idx - 2#64) 2 ∗ r2)
          (by dsimp only [r1, r2]; sep_perm)
          (wpOps_cons_load_uninit_w16_erased (by dsimp only [mi_envGet_zero, Val.as64]; exact cyc_add_neg2 _) fun off16 => ?_)
        mi_v4_pures
        apply wpOps_nil_erased
        let ro1 := (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 off16 + 1#32) &&& 0xff#32)).toNat
        have hro1_eq : BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 off16 + 1#32) &&& 0xff#32) =
            BitVec.ofNat 64 ro1 := bv64_eq_ofNat_toNat _
        have hro1_256 : ro1 < 256 := ze64_u16_inc_and_ff_lt256 off16
        refine mi_wpTerm_br_eq
          (argVals := [.int .w64 (g.slotAddr idx),
                       .int .w64 (BitVec.ofNat 64 req),
                       .int .w64 (g.groupAddr + 16#64),
                       .int .w64 (BitVec.ofNat 64 ro1),
                       .int .w64 g.metaAddr,
                       .int .w64 (BitVec.ofNat 64 idx),
                       .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
                       .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
                       .int .w64 (g.slotEndAddr idx)])
          (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hro1_eq])
          ?_
        refine Entails.trans ?_ (hgo43 b3 (some off16) ro1 hro1_256)
        unfold slotHdr3OutSep; dsimp only [r2]; sep_perm
  | some p =>
      rcases p with ⟨b3, off16⟩
      unfold slotHdr3Sep
      let r1 : SepProp :=
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        ptsToU16 (g.slotAddr idx - 2#64) .full off16 ∗ F
      refine Entails.trans (Q := ptsToU8 (g.slotAddr idx - 3#64) .full b3 ∗ r1)
        (by dsimp only [r1]; sep_perm)
        (wpOps_load_u8_erased (by dsimp only [mi_envGet_zero, Val.as64]; rw [hslot, cyc_add_neg3]) ?_)
      mi_v4_pures
      apply wpOps_nil_erased
      refine wpTerm_condBr_eq
        (c := (BitVec.zeroExtend 32 b3 == 0#32))
        (tVals := [.int .w64 (g.slotAddr idx),
                   .int .w64 (BitVec.ofNat 64 req),
                   .int .w64 (g.groupAddr + 16#64),
                   .int .w64 (BitVec.ofNat 64 off0),
                   .int .w64 g.metaAddr,
                   .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
                   .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
                   .int .w64 (g.slotEndAddr idx)])
        (fVals := [.int .w64 (g.slotAddr idx),
                   .int .w64 (BitVec.ofNat 64 req),
                   .int .w64 (g.groupAddr + 16#64),
                   .int .w64 g.metaAddr,
                   .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
                   .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
                   .int .w64 (g.slotEndAddr idx)])
        rfl
        (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
            rw [hslot, hoff0_eq, hlsr, hsub, hend])
        (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
            rw [hslot, hlsr, hsub, hend])
        ?_
      by_cases hb3 : (BitVec.zeroExtend 32 b3 == 0#32) = true
      · simp only [hb3, ↓reduceIte]
        refine Entails.trans ?_ (hgo43 b3 (some off16) off0 hoff0_256)
        unfold slotHdr3OutSep; dsimp only [r1]; sep_perm
      · rw [show (BitVec.zeroExtend 32 b3 == 0#32) = false from Bool.eq_false_iff.mpr hb3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2
        mi_v4_pures
        let r2 : SepProp :=
          ptsToU8 (g.slotAddr idx - 3#64) .full b3 ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ F
        refine Entails.trans (Q := ptsToU16 (g.slotAddr idx - 2#64) .full off16 ∗ r2)
          (by dsimp only [r1, r2]; sep_perm)
          (wpOps_load_u16_erased (by dsimp only [mi_envGet_zero, Val.as64]; exact cyc_add_neg2 _) ?_)
        mi_v4_pures
        apply wpOps_nil_erased
        let ro1 := (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 off16 + 1#32) &&& 0xff#32)).toNat
        have hro1_eq : BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 off16 + 1#32) &&& 0xff#32) =
            BitVec.ofNat 64 ro1 := bv64_eq_ofNat_toNat _
        have hro1_256 : ro1 < 256 := ze64_u16_inc_and_ff_lt256 off16
        refine mi_wpTerm_br_eq
          (argVals := [.int .w64 (g.slotAddr idx),
                       .int .w64 (BitVec.ofNat 64 req),
                       .int .w64 (g.groupAddr + 16#64),
                       .int .w64 (BitVec.ofNat 64 ro1),
                       .int .w64 g.metaAddr,
                       .int .w64 (BitVec.ofNat 64 idx),
                       .int .w64 (BitVec.ofNat 64 (g.stride - 4 - req)),
                       .int .w64 (BitVec.ofNat 64 ((g.stride - 4 - req) / 16)),
                       .int .w64 (g.slotEndAddr idx)])
          (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hro1_eq])
          ?_
        refine Entails.trans ?_ (hgo43 b3 (some off16) ro1 hro1_256)
        unfold slotHdr3OutSep; dsimp only [r2]; sep_perm

end VerifiedLibraries.Mallocng
end
