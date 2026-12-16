/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaSlow

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Anonymous `PROT_NONE` `mmap` Fallback & `brk` Merge (`AllocMetaMmap`)

Verifies three mid-level slow-path V4 blocks of `allocMetaV4L2` (`__malloc_alloc_meta`):
1. Block 22 (`0x1fc` -> Block 34): stores `avail_meta_areas := 1` and `ctx.brk := newBrkCur`
   after a successful `SYS_brk` growth.
2. Blocks 18, 19 (`0x144`, `0x178` -> Block 33 -> Block 24): allocates `2 << meta_alloc_shift`
   `PROT_NONE` pages via anonymous `__mmap`, drops page 0 as a guard page, updates
   `avail_meta_areas`, `meta_alloc_shift`, and `avail_meta_area_brk`, and chains into
   `allocMetaV4_blk33_mprotect`.
3. Block 17 (`0x130` -> Block 18): disables `brk` (`ctx.brk := -1`) and falls through to
   anonymous `PROT_NONE` `mmap`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4

local macro "v4_pures" : tactic =>
  `(tactic| (wp_erased_pure; try v4_eval))

/-! ## 1. Shift & VA-Granularity Arithmetic Helpers -/

private theorem pow2_succ_ge (n : Nat) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

private theorem pow2_succ_ge_two_mul (n : Nat) : 2 * n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

private theorem pow2_mono_le23 {sh : Nat} (h : sh ≤ 23) :
    2 ≤ 2 ^ (sh + 1) ∧ 2 ^ (sh + 1) ≤ 2 ^ 24 := by
  exact ⟨by have := pow2_succ_ge sh; omega, Nat.pow_le_pow_right (by decide) (by omega)⟩

private theorem pow2_mono_le35 {sh : Nat} (h : sh ≤ 35) :
    2 ≤ 2 ^ (sh + 1) ∧ 2 ^ (sh + 1) ≤ 2 ^ 36 := by
  exact ⟨by have := pow2_succ_ge sh; omega, Nat.pow_le_pow_right (by decide) (by omega)⟩

private theorem pageAlignUp_mul_4096 (k : Nat) :
    Arm64.pageAlignUp (4096 * k) = 4096 * k := by
  unfold Arm64.pageAlignUp
  change ((4096 * k + 4095) / 4096) * 4096 = 4096 * k
  omega

private theorem shift_mmap_bv {sh : Nat} (hsh : sh ≤ 35) :
    let cnt := 2 ^ (sh + 1)
    let shBv := BitVec.ofNat 64 sh
    let cntBv := 2#64 <<< (shBv.toNat % 64)
    cntBv = BitVec.ofNat 64 cnt ∧
    0x1000#64 * cntBv = BitVec.ofNat 64 (4096 * cnt) ∧
    (0x1000#64 * cntBv).toNat = 4096 * cnt ∧
    cntBv - 1#64 = BitVec.ofNat 64 (cnt - 1) ∧
    shBv + 1#64 = BitVec.ofNat 64 (sh + 1) := by
  intro cnt shBv cntBv
  dsimp only [cnt, shBv, cntBv]
  match sh with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
    12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
    24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => decide
  | _ + 36 => omega

private theorem mprotectMetaCount_slots_le_numSlots (vg : VaGranularity) (hvg_ne : vg ≠ .gib64)
    (secret : BitVec 64) (areas : List Pure.MetaAreaDesc) :
    ∀ {acc : Nat}, 0 < acc →
      (sepList (metaAreaSep secret) areas ∗ vaSlotsAt vg acc) ⊢
        ⌜2 * Pure.mprotectMetaCount areas + acc ≤ vg.numSlots⌝ := by
  induction areas with
  | nil =>
    intro acc _hacc
    rw [sepList_nil, emp_sepConj, Pure.mprotectMetaCount_nil]
    simpa using vaSlotsAt_le_numSlots vg acc hvg_ne
  | cons hd tl ih =>
    intro acc hacc
    cases hfm : hd.fromMmap with
    | false =>
      have hmc : Pure.mprotectMetaCount (hd :: tl) = Pure.mprotectMetaCount tl := by
        simp [Pure.mprotectMetaCount, hfm]
      rw [sepList_cons, hmc]
      exact Entails.trans (by sep_frame) (ih hacc)
    | true =>
      have hmc : Pure.mprotectMetaCount (hd :: tl) = 1 + Pure.mprotectMetaCount tl := by
        simp [Pure.mprotectMetaCount, hfm]; omega
      have hhd_va : metaAreaSep secret hd ⊢ vaSlotsAt (metaAreaVg hd.vgTag) 2 := by
        unfold metaAreaSep; rw [hfm]; simp only [↓reduceIte]; sep_frame
      rw [sepList_cons, sepConj_assoc, hmc]
      by_cases hvg : metaAreaVg hd.vgTag = vg
      · rw [hvg] at hhd_va
        have hcomb :
            (metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl ∗ vaSlotsAt vg acc) ⊢
              (sepList (metaAreaSep secret) tl ∗ vaSlotsAt vg (2 + acc)) := by
          rw [vaSlotsAt_add vg 2 acc]
          exact Entails.trans (sepConj_mono_left _ hhd_va) (by sep_perm)
        exact Entails.trans hcomb (Entails.trans (ih (by omega)) (pure_elim fun h => pure_intro (by omega)))
      · have hdisj :
            (metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl ∗ vaSlotsAt vg acc) ⊢
              (vaSlotsAt (metaAreaVg hd.vgTag) 2 ∗ vaSlotsAt vg acc) :=
          Entails.trans (sepConj_mono_left _ hhd_va) (by sep_frame)
        exact Entails.trans hdisj
          (Entails.trans (vaSlotsAt_disjoint (k1 := 2) hvg (by decide) hacc) (false_elim _))

private theorem sepList_metaAreaSep_split_vaSlots_gib64 (secret : BitVec 64)
    (areas : List Pure.MetaAreaDesc) :
    ∀ {acc : Nat}, 0 < acc →
      (sepList (metaAreaSep secret) areas ∗ vaSlots acc) ⊢
        vaSlots (2 * Pure.mprotectMetaCount areas + acc) ∗
        (vaSlots (2 * Pure.mprotectMetaCount areas) -∗ sepList (metaAreaSep secret) areas) := by
  induction areas with
  | nil =>
    intro acc _hacc
    rw [sepList_nil, emp_sepConj, Pure.mprotectMetaCount_nil, Nat.mul_zero, Nat.zero_add]
    refine Entails.trans (by sep_frame : vaSlots acc ⊢ vaSlots acc ∗ emp) ?_
    refine sepConj_mono_right _ (sepImp_intro ?_)
    sep_frame
  | cons hd tl ih =>
    intro acc hacc
    cases hfm : hd.fromMmap with
    | false =>
      have hmc : Pure.mprotectMetaCount (hd :: tl) = Pure.mprotectMetaCount tl := by
        simp [Pure.mprotectMetaCount, hfm]
      rw [sepList_cons, hmc]
      refine Entails.trans (by sep_perm :
          (metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ∗ vaSlots acc ⊢
            metaAreaSep secret hd ∗ (sepList (metaAreaSep secret) tl ∗ vaSlots acc)) ?_
      refine Entails.trans (sepConj_mono_right _ (ih hacc)) ?_
      refine Entails.trans (Q := vaSlots (2 * Pure.mprotectMetaCount tl + acc) ∗
          (metaAreaSep secret hd ∗
            (vaSlots (2 * Pure.mprotectMetaCount tl) -∗ sepList (metaAreaSep secret) tl))) (by sep_perm) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      have hwand :
          (vaSlots (2 * Pure.mprotectMetaCount tl) -∗ sepList (metaAreaSep secret) tl) ∗
            vaSlots (2 * Pure.mprotectMetaCount tl) ⊢
          sepList (metaAreaSep secret) tl :=
        sepImp_elim Entails.rfl
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ hwand)
    | true =>
      have hmc : Pure.mprotectMetaCount (hd :: tl) = 1 + Pure.mprotectMetaCount tl := by
        simp [Pure.mprotectMetaCount, hfm]; omega
      by_cases hvg : metaAreaVg hd.vgTag = .gib64
      · have hhd_split :
            metaAreaSep secret hd ⊢
              vaSlots 2 ∗ (vaSlots 2 -∗ metaAreaSep secret hd) := by
          unfold metaAreaSep; rw [hfm, hvg, vaSlotsAt_gib64]; simp only [↓reduceIte]
          refine Entails.trans (Q := vaSlots 2 ∗
              (ptsToU64 hd.base .full secret ∗
                (if hd.next == 0#64 then ptsToUninit (hd.base + 8#64) 8
                 else ptsToU64 (hd.base + 8#64) .full hd.next) ∗
                ptsToU32 (hd.base + 16#64) .full 101#32 ∗
                ptsToUninit (hd.base + 20#64) 4 ∗
                ptsToUninit (hd.base + BitVec.ofNat 64 (24 + 40 * hd.carvedSlots))
                  (40 * (Pure.META_AREA_NSLOTS - hd.carvedSlots)) ∗
                ptsToUninit (hd.base + 4064#64) 32)) (by sep_perm) ?_
          refine sepConj_mono_right _ (sepImp_intro ?_)
          sep_perm
        rw [sepList_cons, hmc]
        have hcomb :
            ((metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ∗ vaSlots acc) ⊢
              (vaSlots 2 -∗ metaAreaSep secret hd) ∗
                (sepList (metaAreaSep secret) tl ∗ vaSlots (2 + acc)) := by
          rw [vaSlots_add 2 acc]
          refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hhd_split)) ?_
          sep_perm
        refine Entails.trans hcomb ?_
        refine Entails.trans (sepConj_mono_right _ (ih (by omega))) ?_
        have harith : 2 * Pure.mprotectMetaCount tl + (2 + acc) =
            2 * (1 + Pure.mprotectMetaCount tl) + acc := by omega
        have harith2 : 2 * (1 + Pure.mprotectMetaCount tl) =
            2 + 2 * Pure.mprotectMetaCount tl := by omega
        rw [harith]
        refine Entails.trans (Q := vaSlots (2 * (1 + Pure.mprotectMetaCount tl) + acc) ∗
            ((vaSlots 2 -∗ metaAreaSep secret hd) ∗
              (vaSlots (2 * Pure.mprotectMetaCount tl) -∗ sepList (metaAreaSep secret) tl))) (by sep_perm) ?_
        refine sepConj_mono_right _ (sepImp_intro ?_)
        rw [harith2, vaSlots_add 2 (2 * Pure.mprotectMetaCount tl)]
        have h1 :
            ((vaSlots 2 -∗ metaAreaSep secret hd) ∗
              (vaSlots (2 * Pure.mprotectMetaCount tl) -∗ sepList (metaAreaSep secret) tl)) ∗
              (vaSlots 2 ∗ vaSlots (2 * Pure.mprotectMetaCount tl)) ⊢
            ((vaSlots 2 -∗ metaAreaSep secret hd) ∗ vaSlots 2) ∗
              ((vaSlots (2 * Pure.mprotectMetaCount tl) -∗ sepList (metaAreaSep secret) tl) ∗
                vaSlots (2 * Pure.mprotectMetaCount tl)) := by sep_perm
        exact Entails.trans h1 (sepConj_mono (sepImp_elim (by sep_perm)) (sepImp_elim (by sep_perm)))
      · have hhd_va : metaAreaSep secret hd ⊢ vaSlotsAt (metaAreaVg hd.vgTag) 2 := by
          unfold metaAreaSep; rw [hfm]; simp only [↓reduceIte]; sep_frame
        rw [sepList_cons]
        have hdisj :
            ((metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ∗ vaSlots acc) ⊢
              (vaSlotsAt (metaAreaVg hd.vgTag) 2 ∗ vaSlotsAt .gib64 acc) := by
          rw [vaSlotsAt_gib64]
          exact Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hhd_va)) (by sep_frame)
        exact Entails.trans hdisj
          (Entails.trans (vaSlotsAt_disjoint (k1 := 2) hvg (by decide) hacc) (false_elim _))

private theorem metaAllocShift_slotBytes_bound_at {vg : VaGranularity} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hav0 : st.availMetaAreas = 0)
    (hmguard : metaShiftGuardAt vg st 0)
    (hmprot_le : 2 * Pure.mprotectMetaCount st.metaAreas + 2 ≤ vg.numSlots) :
    st.metaAllocShift ≤ 23 ∧
    4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.slotBytes := by
  have hsh23 : st.metaAllocShift ≤ 23 :=
    Pure.metaAllocShift_le_23_of_avail0 hinv hav0
      (by cases vg <;> (dsimp [VaGranularity.numSlots] at hmprot_le; omega))
  have hm_le_len := Pure.mprotectMetaCount_le_length st.metaAreas
  refine ⟨hsh23, ?_⟩
  cases vg with
  | gib64 =>
    obtain ⟨_, hcnt_le⟩ := pow2_mono_le23 hsh23
    have hsb : VaGranularity.gib64.slotBytes = 68719476736 := rfl
    have hpow24 : (2 : Nat) ^ 24 = 16777216 := by decide
    omega
  | gib2 =>
    have hsh18 : st.metaAllocShift ≤ 18 := by
      apply Classical.byContradiction; intro hgt
      have hlb := hinv.shift_area_lb (by omega); rw [hav0, Nat.add_zero] at hlb
      have hpow20 : 2 ^ 20 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hnum20 : (2 : Nat) ^ 20 = 1048576 := by decide
      have hns2 : VaGranularity.gib2.numSlots = 131068 := rfl
      omega
    have hcnt_le19 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow19 : (2 : Nat) ^ 19 = 524288 := by decide
    have hsb2 : VaGranularity.gib2.slotBytes = 2147483648 := rfl
    omega
  | gib1 =>
    have hsh17 : st.metaAllocShift ≤ 17 := by
      apply Classical.byContradiction; intro hgt
      have hlb := hinv.shift_area_lb (by omega); rw [hav0, Nat.add_zero] at hlb
      have hpow19 : 2 ^ 19 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hnum19 : (2 : Nat) ^ 19 = 524288 := by decide
      have hns1 : VaGranularity.gib1.numSlots = 262140 := rfl
      omega
    have hcnt_le18 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow18 : (2 : Nat) ^ 18 = 262144 := by decide
    have hsb1 : VaGranularity.gib1.slotBytes = 1073741824 := rfl
    omega
  | mib512 =>
    have hsh16 : st.metaAllocShift ≤ 16 := by
      apply Classical.byContradiction; intro hgt
      have hlb := hinv.shift_area_lb (by omega); rw [hav0, Nat.add_zero] at hlb
      simp only [metaShiftGuardAt_mib512] at hmguard
      by_cases heq17 : st.metaAllocShift = 17
      · rw [heq17] at hlb
        have h18 : (2 : Nat) ^ 18 - 2 - 2 * 17 = 262108 := by decide
        omega
      · have hpow19 : 2 ^ 19 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hnum19 : (2 : Nat) ^ 19 = 524288 := by decide
        omega
    have hcnt_le17 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow17 : (2 : Nat) ^ 17 = 131072 := by decide
    have hsb512 : VaGranularity.mib512.slotBytes = 536870912 := rfl
    omega
  | mib256 =>
    have hsh15 : st.metaAllocShift ≤ 15 := by
      apply Classical.byContradiction; intro hgt
      have hlb := hinv.shift_area_lb (by omega); rw [hav0, Nat.add_zero] at hlb
      simp only [metaShiftGuardAt_mib256] at hmguard
      by_cases heq16 : st.metaAllocShift = 16
      · rw [heq16] at hlb
        have h17 : (2 : Nat) ^ 17 - 2 - 2 * 16 = 131038 := by decide
        omega
      · have hpow18 : 2 ^ 18 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hnum18 : (2 : Nat) ^ 18 = 262144 := by decide
        omega
    have hcnt_le16 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow16 : (2 : Nat) ^ 16 = 65536 := by decide
    have hsb256 : VaGranularity.mib256.slotBytes = 268435456 := rfl
    omega
  | mib64 =>
    have hsh13 : st.metaAllocShift ≤ 13 := by
      apply Classical.byContradiction; intro hgt
      have hlb := hinv.shift_area_lb (by omega); rw [hav0, Nat.add_zero] at hlb
      simp only [metaShiftGuardAt_mib64] at hmguard
      by_cases heq14 : st.metaAllocShift = 14
      · rw [heq14] at hlb
        have h15 : (2 : Nat) ^ 15 - 2 - 2 * 14 = 32738 := by decide
        omega
      · have hpow16 : 2 ^ 16 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hnum16 : (2 : Nat) ^ 16 = 65536 := by decide
        omega
    have hcnt_le14 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow14 : (2 : Nat) ^ 14 = 16384 := by decide
    have hsb64 : VaGranularity.mib64.slotBytes = 67108864 := rfl
    omega

/-! ## 2. V4 Block 22 (`0x1fc` -> Block 34): Post-`SYS_brk` Merge -/

/-- Block 22 (`0x1fc`): stores `ctx.avail_meta_areas = 1` and `ctx.brk = newBrkCur`, then
    branches into Block 34 (`0x2a0`). -/
theorem allocMetaV4_blk22
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {p oldCtxBrk newBrkCur : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hbrk_pg : newBrkCur.toNat % 4096 = 0)
    (hbrk_nz : newBrkCur ≠ 0#64)
    (hphys_eq : 4096 + physBudget' = physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToUninit p 4096 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
        st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk oldCtxBrk ∗
      brkOwn st.brkStart newBrkCur ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget' ∗
      vaSlotsAt vg slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 22
        [.int .w64 ctxPage, .int .w64 p, .int .w64 newBrkCur, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  have h30' : (0x28#64 : BitVec 64) + 8#64 = 0x30#64 := rfl
  have hsh_le : st.metaAllocShift ≤ 35 := hinv.2.2.2.1
  have hsh_lb : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + st.availMetaAreas := hinv.shift_area_lb
  have hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_max vg; omega
  have hsh_lb_new : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        (Pure.mprotectMetaCount st.metaAreas + (if false then 1 else 0)) + 0 := by
    intro hpos; have := hsh_lb hpos; rw [hav0] at this; simpa using this
  rw [allocMetaSlowCtxMutSep_def]
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30']
  wp_erased_enter
  v4_pures; rw [hpage]
  have hlsr : (0x1000#64 : BitVec 64) >>> ((0x0c#64 : BitVec 64).toNat % 64) = 1#64 := rfl
  try rw [hlsr]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x28#64) (newV := 1#64) rfl rfl ?_
  v4_pures
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x398#64) .full oldCtxBrk ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x398#64) (newV := newBrkCur) rfl rfl ?_
  wp_erased_term
  refine Entails.trans ?_
    (allocMetaV4_blk34 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      (p := p) (oldAvailBrk := st.availMetaAreaBrk) (fromMmap := false)
      (newAvailAreas := 0) (newShift := st.metaAllocShift) (newCtxBrk := newBrkCur)
      (newBrkCur := newBrkCur) (physBudget' := physBudget') (slotsBudget' := slotsBudget')
      hA hinv hinit hring havc0 hp_pg hp_min (by omega) hsh_le hbrk_ge hbrk_le hbrk_nz
      (fun _ => ⟨rfl, hbrk_pg⟩) hphys_new hsh_lb_new hphys_eq hslots_lo hslots_hi hphys_cap')
  have hprot0 : protNoneRange (p + 4096#64) (4096 * 0) = emp := by
    change protNoneRange (p + 4096#64) 0 = emp; exact protNoneRange_zero _
  rw [allocMetaSlowCtxMutSep_def]
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30', hprot0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sep_perm

/-! ## 3. V4 Blocks 18, 19 (`0x144`, `0x178` -> Block 33): Anonymous `PROT_NONE` `mmap` -/

/-- Block 18 (`0x144`) through Block 19 (`0x178`) -> Block 33 -> Block 24: allocates
    `2 << meta_alloc_shift` `PROT_NONE` pages via `__mmap`, drops page 0 as a guard page,
    updates `avail_meta_areas`, `meta_alloc_shift`, and `avail_meta_area_brk`, and chains
    into `allocMetaV4_blk33_mprotect`. -/
theorem allocMetaV4_blk18
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
        st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk (-1#64) ∗
      brkOwn st.brkStart st.brkCur ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget ∗
      vaSlotsAt vg slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 18 [.int .w64 ctxPage, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hsh35 : st.metaAllocShift ≤ 35 := hinv.2.2.2.1
  obtain ⟨hcnt_ge, hcnt_le⟩ := pow2_mono_le35 hsh35
  obtain ⟨hcnt_bv, _, hmul_nat, hsub_bv, hadd_sh⟩ := shift_mmap_bv hsh35
  let cnt := 2 ^ (st.metaAllocShift + 1)
  have hcnt_ge' : 2 ≤ cnt := hcnt_ge
  have hcnt_le' : cnt ≤ 2 ^ 36 := hcnt_le
  have hbrk_ge : st.brkStart.toNat ≤ st.brkCur.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_le : st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsh_lb : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + st.availMetaAreas := hinv.shift_area_lb
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  have h30' : (0x28#64 : BitVec 64) + 8#64 = 0x30#64 := rfl
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  have hlen_nat : (0x1000#64 * BitVec.ofNat 64 cnt).toNat = 4096 * cnt := by
    rw [← hcnt_bv]; exact hmul_nat
  have hpg_len : Arm64.pageAlignUp (0x1000#64 * BitVec.ofNat 64 cnt).toNat = 4096 * cnt := by
    rw [hlen_nat, pageAlignUp_mul_4096]
  rw [allocMetaSlowCtxMutSep_def]
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30', hslots_split]
  wp_erased_enter
  -- ops 0..13
  v4_pures; rw [hpage]
  -- op 14: load ctx.meta_alloc_shift
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x30#64) rfl ?_
  -- ops 15..19
  v4_pures
  rw [hcnt_bv]
  suffices hAfter : ∀ (base : BitVec 64),
      ((⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
          base.toNat + 4096 * cnt ≤ USER_VA_LIMIT⌝ ∗
        protNoneRange base (4096 * cnt) ∗ anonRange base (4096 * cnt)) ∗
        (ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        ptsToU64 ctxAddr .full st.secret ∗
        ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
        ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
        ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
        ptsToU64 (ctxAddr + 0x398#64) .full (-1#64) ∗
        brkOwn st.brkStart st.brkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg (slotsBudget - 2) ∗ A)) ⊢
      wpOps arm64V4Arch LeakModel.erased (allocMetaEnvCtx vg pl) cfg ab onExit
        [Op.pure (CorePureOp.const W.w64 1#64) [],
          Op.pure (CorePureOp.bin BinOp.add W.w64) [1, 0],
          Op.pure (CorePureOp.const W.w64 0#64) [],
          Op.pure (CorePureOp.cmp CmpPred.eq W.w64) [1, 0]]
        (Val.int W.w64 base ::
          [Val.int W.w64 (4096#64 * BitVec.ofNat 64 (2 ^ (st.metaAllocShift + 1))),
            Val.int W.w64 (4096#64 * BitVec.ofNat 64 (2 ^ (st.metaAllocShift + 1))), Val.int W.w64 0#64,
            Val.int W.w64 (BitVec.ofNat 64 (2 ^ (st.metaAllocShift + 1))), Val.int W.w64 0#64,
            Val.int W.w64 (BitVec.ofNat 64 st.metaAllocShift), Val.int W.w64 (ctxAddr + 48#64), Val.int W.w64 48#64,
            Val.int W.w64 0#64, Val.int W.w32 0#32, Val.int W.w64 34#64, Val.int W.w32 34#32, Val.int W.w64 4294967295#64,
            Val.int W.w32 4294967295#32, Val.int W.w64 0#64, Val.int W.w64 2#64, Val.int W.w64 ctxAddr,
            Val.int W.w64 (pl.atomAddr malloc_contextAtomId &&& 4095#64), Val.int W.w64 4095#64,
            Val.int W.w64 (pl.atomAddr malloc_contextAtomId), Val.int W.w64 4096#64, Val.int W.w64 ctxPage])
        (fun env' =>
          wpTerm arm64V4Arch LeakModel.erased (allocMetaEnvCtx vg pl) 18
            (wpBlockTerm arm64V4Arch LeakModel.erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab post post onExit)
            post post (Term.condBr 0 26 [] 19 [4, 26, 8, 21, 25]) env') by
    by_cases hvg : vg = .gib64
    · subst hvg
      let extraSlots := 2 * Pure.mprotectMetaCount st.metaAreas
      have hCallMmapFlex : (allocMetaEnvCtx .gib64 pl).calls 1 ccId6_1
          (ofAbiSpec1 ccId6_1 cc6_1 (mmapAnonProtNoneFlexSpec extraSlots)) :=
        Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, extraSlots, rfl⟩)⟩)
      have hSplit :
          (ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            allocMetaSlowFrameSep ctxAddr st ∗
            ptsToU64 ctxAddr .full st.secret ∗
            ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
            ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
            ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
            ptsToU64 (ctxAddr + 0x398#64) .full (-1#64) ∗
            brkOwn st.brkStart st.brkCur ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            physMem physBudget ∗
            vaSlotsAt .gib64 2 ∗ vaSlotsAt .gib64 (slotsBudget - 2) ∗ A) ⊢
          (vaSlots (extraSlots + 2) ∗
            ((vaSlots extraSlots -∗ sepList (metaAreaSep st.secret) st.metaAreas) ∗
            ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            allocMetaSlowFrameSep ctxAddr st ∗
            ptsToU64 ctxAddr .full st.secret ∗
            ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
            ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
            ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
            ptsToU64 (ctxAddr + 0x398#64) .full (-1#64) ∗
            brkOwn st.brkStart st.brkCur ∗
            physMem physBudget ∗
            vaSlotsAt .gib64 (slotsBudget - 2) ∗ A)) := by
        rw [vaSlotsAt_gib64]
        refine Entails.trans (Q := (sepList (metaAreaSep st.secret) st.metaAreas ∗ vaSlots 2) ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (sepList_metaAreaSep_split_vaSlots_gib64 st.secret st.metaAreas (by decide))) ?_
        sep_perm
      refine Entails.trans hSplit ?_
      refine Entails.trans ?_
        (wpOps_cons_call_1_erased
          (P := (vaSlots extraSlots -∗ sepList (metaAreaSep st.secret) st.metaAreas) ∗
            ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            allocMetaSlowFrameSep ctxAddr st ∗
            ptsToU64 ctxAddr .full st.secret ∗
            ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
            ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
            ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
            ptsToU64 (ctxAddr + 0x398#64) .full (-1#64) ∗
            brkOwn st.brkStart st.brkCur ∗
            physMem physBudget ∗
            vaSlotsAt .gib64 (slotsBudget - 2) ∗ A)
          (QPost := fun base =>
            ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
              base.toNat + 4096 * cnt ≤ USER_VA_LIMIT⌝ ∗
            vaSlots extraSlots ∗ protNoneRange base (4096 * cnt) ∗ anonRange base (4096 * cnt))
          hCallMmapFlex ?_ ofAbiSpec1_postOther ?_)
      · v4_eval; unfold ofAbiSpec1; dsimp only
        rw [writeCallConvLocs_cc6_1]
        unfold mmapAnonProtNoneFlexSpec; dsimp only
        have hva_lim : USER_VA_LIMIT = 4096 * 2 ^ 36 := by decide
        have hcond_strict : extraSlots + 2 ≤ VaGranularity.gib64.numSlots →
            Arm64.pageAlignUp (0x1000#64 * BitVec.ofNat 64 cnt).toNat ≤ 2 ^ 36 := by
          intro hle
          rw [hpg_len]
          exact (metaAllocShift_slotBytes_bound_at (vg := .gib64) hinv hav0 hmguard hle).2
        have hcond : (0#64 : BitVec 64) = 0#64 ∧
            0 < (0x1000#64 * BitVec.ofNat 64 cnt).toNat ∧
            (0x1000#64 * BitVec.ofNat 64 cnt).toNat ≤ USER_VA_LIMIT ∧
            (extraSlots + 2 ≤ VaGranularity.gib64.numSlots →
              Arm64.pageAlignUp (0x1000#64 * BitVec.ofNat 64 cnt).toNat ≤ 2 ^ 36) ∧
            BitVec.truncate 32 0#64 = 0#32 ∧
            (BitVec.truncate 32 0x22#64 = 0x22#32 ∨ BitVec.truncate 32 0x22#64 = 0x20022#32) ∧
            BitVec.truncate 32 0xffffffff#64 = 0xffffffff#32 ∧ (0#64 : BitVec 64) = 0#64 :=
          ⟨rfl, by rw [hlen_nat]; omega, by rw [hlen_nat, hva_lim]; omega, hcond_strict, rfl, Or.inl rfl, rfl, rfl⟩
        have _ := hcond; sep_frame
      · intro base; v4_eval; unfold ofAbiSpec1; dsimp only
        rw [writeCallConvLocs_cc6_1]
        unfold mmapAnonProtNoneFlexSpec; dsimp only
        rw [hpg_len]; sep_frame
      · intro base
        have hwand :
            (vaSlots extraSlots -∗ sepList (metaAreaSep st.secret) st.metaAreas) ∗
              vaSlots extraSlots ⊢
            sepList (metaAreaSep st.secret) st.metaAreas :=
          sepImp_elim Entails.rfl
        refine Entails.trans
          (Q := ((vaSlots extraSlots -∗ sepList (metaAreaSep st.secret) st.metaAreas) ∗
            vaSlots extraSlots) ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hwand) ?_
        exact Entails.trans (by sep_perm) (hAfter base)
    · have hmprot_ent :
          (ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            allocMetaSlowFrameSep ctxAddr st ∗
            ptsToU64 ctxAddr .full st.secret ∗
            ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
            ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
            ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
            ptsToU64 (ctxAddr + 0x398#64) .full (-1#64) ∗
            brkOwn st.brkStart st.brkCur ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            physMem physBudget ∗
            vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2) ∗ A) ⊢
          ⌜2 * Pure.mprotectMetaCount st.metaAreas + 2 ≤ vg.numSlots⌝ :=
        Entails.trans (by sep_frame) (mprotectMetaCount_slots_le_numSlots vg hvg st.secret st.metaAreas (by decide))
      refine Entails.trans (assert_pure_left hmprot_ent) (pure_sepConj_elim_left fun hmprot_le => ?_)
      obtain ⟨_, hslot_bnd⟩ := metaAllocShift_slotBytes_bound_at (vg := vg) hinv hav0 hmguard hmprot_le
      have hCallMmap : (allocMetaEnvCtx vg pl).calls 1 ccId6_1
          (ofAbiSpec1 ccId6_1 cc6_1 (mmapAnonProtNoneSpecAt vg)) :=
        Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
      refine Entails.trans ?_
        (wpOps_cons_call_1_erased
          (P := ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            allocMetaSlowFrameSep ctxAddr st ∗
            ptsToU64 ctxAddr .full st.secret ∗
            ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
            ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
            ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
            ptsToU64 (ctxAddr + 0x398#64) .full (-1#64) ∗
            brkOwn st.brkStart st.brkCur ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            physMem physBudget ∗
            vaSlotsAt vg (slotsBudget - 2) ∗ A)
          (QPost := fun base =>
            ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
              base.toNat + 4096 * cnt ≤ USER_VA_LIMIT⌝ ∗
            protNoneRange base (4096 * cnt) ∗ anonRange base (4096 * cnt))
          hCallMmap ?_ ofAbiSpec1_postOther ?_)
      · v4_eval; unfold ofAbiSpec1; dsimp only
        rw [writeCallConvLocs_cc6_1]
        unfold mmapAnonProtNoneSpecAt; dsimp only
        have hcond : (0#64 : BitVec 64) = 0#64 ∧ 0 < (0x1000#64 * BitVec.ofNat 64 cnt).toNat ∧
            Arm64.pageAlignUp (0x1000#64 * BitVec.ofNat 64 cnt).toNat ≤ vg.slotBytes ∧
            BitVec.truncate 32 0#64 = 0#32 ∧
            (BitVec.truncate 32 0x22#64 = 0x22#32 ∨ BitVec.truncate 32 0x22#64 = 0x20022#32) ∧
            BitVec.truncate 32 0xffffffff#64 = 0xffffffff#32 ∧ (0#64 : BitVec 64) = 0#64 :=
          ⟨rfl, by rw [hlen_nat]; omega, by rw [hpg_len]; exact hslot_bnd, rfl, Or.inl rfl, rfl, rfl⟩
        have _ := hcond; sep_frame
      · intro base; v4_eval; unfold ofAbiSpec1; dsimp only
        rw [writeCallConvLocs_cc6_1]
        unfold mmapAnonProtNoneSpecAt; dsimp only
        rw [hpg_len]; sep_frame
      · exact hAfter
  intro base
  refine Entails.trans (assert_pure_left (by sep_frame : _ ⊢
    ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + 4096 * cnt ≤ USER_VA_LIMIT⌝))
    (pure_sepConj_elim_left fun ⟨hbase_min, hbase_pg, hbase_lim⟩ => ?_)
  have hsh34 : st.metaAllocShift ≤ 34 := by
    apply Classical.byContradiction; intro hgt
    have hpow36 : 2 ^ 36 ≤ 2 ^ (st.metaAllocShift + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmin_v : MMAP_MIN_ADDR = 65536 := rfl
    have hlim_v : USER_VA_LIMIT = 281474976710656 := rfl
    dsimp only [cnt] at hbase_lim
    omega
  -- ops 21..24: base + 1 == 0
  v4_pures
  wp_erased_term
  have hva_eq : USER_VA_LIMIT = 281474976710656 := rfl
  have hpow_va : (281474976710656 : Nat) + 4096 < 2 ^ 64 := by decide
  have hadd_nz : base + 1#64 ≠ 0#64 := by
    intro hz
    have hzn : (base + 1#64).toNat = 0 := by rw [hz]; rfl
    rw [BitVec.toNat_add] at hzn
    change (base.toNat + 1) % 2 ^ 64 = 0 at hzn
    rw [Nat.mod_eq_of_lt (by omega)] at hzn; omega
  rw [beq_false_of_ne hadd_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 19 (`0x178`): update avail_meta_areas, meta_alloc_shift, avail_meta_area_brk
  wp_erased_enter
  -- ops 0..5
  v4_pures
  -- op 6: load ctx.meta_alloc_shift
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x30#64) rfl ?_
  -- ops 7..21
  v4_pures
  let p := base + 0x1000#64
  have hp_nat : p.toNat = base.toNat + 4096 := by
    dsimp only [p]; rw [BitVec.toNat_add]
    change (base.toNat + 4096) % 2 ^ 64 = base.toNat + 4096
    exact Nat.mod_eq_of_lt (by omega)
  have hp_pg : p.toNat % 4096 = 0 := by have : base.toNat % 4096 = 0 := hbase_pg; rw [hp_nat]; omega
  have hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat := by
    have hm : Pure.PURE_MMAP_MIN_ADDR = MMAP_MIN_ADDR := rfl; rw [hm, hp_nat]; omega
  have hp_lim : p.toNat + 4096 + 4096 * (cnt - 2) ≤ Pure.PURE_USER_VA_LIMIT := by
    have hu : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl; rw [hu, hp_nat]; omega
  have h4095 : (0x1000#64 : BitVec 64) - 1#64 = 4095#64 := rfl
  have hlsr : (0x1000#64 : BitVec 64) >>> 12 = 1#64 := rfl
  have hand0 : (base + 0x1000#64) &&& 4095#64 = 0#64 := page_aligned_and_4095 hp_pg
  have h22_val : (BitVec.ofNat 64 cnt - 1#64) * 1#64 = BitVec.ofNat 64 ((cnt - 2) + 1) := by
    have hcnt_eq : cnt - 1 = (cnt - 2) + 1 := by omega
    rw [← hcnt_bv, hsub_bv, BitVec.mul_one, hcnt_eq]
  try rw [h4095]
  rw [hlsr, hand0, h22_val, hadd_sh]
  have hne0 : ((0#64 : BitVec 64) != 0#64) = false := rfl
  try rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; try v4_eval
  have hzext1 : BitVec.zeroExtend 64 1#32 = 1#64 := rfl
  try rw [hzext1]
  -- op 22: store (cnt - 2 + 1) to [ctxAddr + 0x28]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x28#64) (newV := BitVec.ofNat 64 ((cnt - 2) + 1)) rfl rfl ?_
  -- ops 23..24: (ctxAddr + 0x28) + 8 = ctxAddr + 0x30
  v4_pures
  have h30_add : (ctxAddr + 0x28#64) + 0x08#64 = ctxAddr + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  rw [h30_add]
  -- op 25: store (shift + 1) to [ctxAddr + 0x30]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x30#64) .full (BitVec.ofNat 64 st.metaAllocShift) ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x30#64) (newV := BitVec.ofNat 64 (st.metaAllocShift + 1)) rfl rfl ?_
  -- ops 26..27: ctxAddr + 0x48
  v4_pures
  -- op 28: store p to [ctxAddr + 0x48]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x48#64) (newV := p) rfl rfl ?_
  wp_erased_term
  have hcnt_mul_eq : 4096 * cnt = 4096 + (4096 + 4096 * (cnt - 2)) := by omega
  have hprot_guard : protNoneRange base (4096 * cnt) =
      (protNoneRange base 4096 ∗ protNoneRange p (4096 + 4096 * (cnt - 2))) := by
    rw [hcnt_mul_eq]; exact protNoneRange_add (by omega)
  have hsh_lb_new : 0 < st.metaAllocShift + 1 →
      2 ^ ((st.metaAllocShift + 1) + 1) - 2 - 2 * (st.metaAllocShift + 1) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if false then 1 else 0)) + (cnt - 2) := by
    intro _; simp only [Bool.false_eq_true, ↓reduceIte]
    have hpow_step : 2 ^ ((st.metaAllocShift + 1) + 1) = 2 ^ (st.metaAllocShift + 1) + cnt := by
      dsimp only [cnt]; rw [Nat.pow_succ]; omega
    by_cases h0 : st.metaAllocShift = 0
    · dsimp only [cnt]; rw [h0]; omega
    · have hlb0 := hsh_lb (by omega); rw [hav0] at hlb0
      have hge2 := pow2_succ_ge_two_mul st.metaAllocShift
      dsimp only [cnt] at hpow_step ⊢; omega
  refine Entails.trans ?_
    (allocMetaV4_blk33_mprotect (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      (p := p) (fromMmap := false) (oldAvailBrk := p)
      (newAvailAreas := cnt - 2) (newShift := st.metaAllocShift + 1)
      (newCtxBrk := -1#64) (newBrkCur := st.brkCur) (slotsBudget' := slotsBudget - 2)
      hA hinv hinit hring havc0 hp_pg hp_min hp_lim (by omega) hbrk_ge (by omega)
      (by decide) (fun h => absurd rfl h) hsh_lb_new hphys_ge (Nat.le_refl _) (by omega) hphys_cap)
  rw [allocMetaSlowCtxMutSep_def]
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30', hprot_guard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sep_frame

/-! ## 4. V4 Block 17 (`0x130` -> Block 18): Disable `brk` & Fall Through to `mmap` -/

/-- Block 17 (`0x130`): sets `ctx.brk := -1` and (since `availMetaAreas = 0`) falls through
    to `allocMetaV4_blk18`. -/
theorem allocMetaV4_blk17
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {oldCtxBrk : BitVec 64} {physBudget slotsBudget : Nat} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
        st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk oldCtxBrk ∗
      brkOwn st.brkStart st.brkCur ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget ∗
      vaSlotsAt vg slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 17 [.int .w64 ctxPage, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  have h30' : (0x28#64 : BitVec 64) + 8#64 = 0x30#64 := rfl
  rw [allocMetaSlowCtxMutSep_def]
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30']
  wp_erased_enter
  v4_pures; rw [hpage]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 0) ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x28#64) rfl ?_
  v4_pures
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x398#64) .full oldCtxBrk ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x398#64) (newV := 0xffffffffffffffff#64) rfl rfl ?_
  v4_pures
  wp_erased_term
  refine Entails.trans ?_
    (allocMetaV4_blk18 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      hA hinv hinit hring havc0 hav0 hphys_ge hslots_ge hphys_cap hmguard)
  rw [allocMetaSlowCtxMutSep_def]
  rw [ptsTo_pair64_split_off (off := 0x28#64), h30']
  have hm1 : (0xffffffffffffffff#64 : BitVec 64) = -1#64 := rfl
  rw [hm1]
  sep_perm

end VerifiedLibraries.Mallocng
end
