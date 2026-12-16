/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Realloc
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import VerifiedLibraries.Mallocng.Generated.CallocAllzeropDecomp
import VerifiedLibraries.Mallocng.Generated.MallocAllzeropDecomp
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Verification of `__malloc_allzerop` & Extended Placement (`VerifiedLibraries.Mallocng.Proofs.Allzerop`)

Provides:
1. Additive link-placement hypotheses `MallocngExtPlacement pl` (all fields defaulting to
   `:= by decide`) and persistent code context `MallocngExtCodeCtx pl` covering `__malloc_allzerop`,
   `calloc`, `aligned_alloc`, and `posix_memalign` without modifying `MallocngPlacement` or
   `MallocngCodeCtx`.
2. Pure characterization `allzeropGroupResult g` and `slottedOpenIdStepAt_allzerop_zero` showing
   that `malloc(req)` for `1 ≤ req ≤ CALLOC_ALLZEROP_ZERO_MAX` (`10,908`, `sc ≤ 33`) always lands
   in a slotted group whose stride satisfies `allzeropGroupResult g = 0#64`.
3. ProofLib V4 verification of both the weak stub `mallocng_calloc_malloc_allzeropAtom`
   (`mov w0, #0; ret`) and the strong `malloc_allzeropAtom` (`0x00 .. 0x168`), plus
   `@[fn_spec "__malloc_allzerop"]`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.Generated.CallocAllzeropDecomp
open VerifiedLibraries.Mallocng.Generated.MallocAllzeropDecomp

/-! ## 1. Additive Placement & Persistent Code Context for Extended Allocator Entrypoints -/

/-- Additive link-placement hypotheses for `__malloc_allzerop`, `calloc`, `aligned_alloc`, and
    `posix_memalign`. Keeping these separate from `MallocngPlacement` preserves compatibility for
    linked binaries that garbage-collect `calloc` / `aligned_alloc` / `posix_memalign`. -/
structure MallocngExtPlacement (pl : LinkPlacement) : Prop where
  sym_allzerop : pl.symAddr "__malloc_allzerop" = pl.atomAddr malloc_allzeropAtom.id := by decide
  ndef_allzerop : pl.undefWeak "__malloc_allzerop" = false := by decide
  sym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id := by decide
  sym_aligned_alloc : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id := by decide
  sym_posix_memalign : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id := by decide
  ven_calloc_malloc : pl.veneerAt callocAtom.id 0x20 = none := by decide
  ven_calloc_memset1 : pl.veneerAt callocAtom.id 0x58 = none := by decide
  ven_calloc_errno : pl.veneerAt callocAtom.id 0x98 = none := by decide
  ven_calloc_allzerop : pl.veneerAt callocAtom.id 0xac = none := by decide
  ven_calloc_memset2 : pl.veneerAt callocAtom.id 0xdc = none := by decide
  ven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none := by decide
  ven_aa_errno1 : pl.veneerAt aligned_allocAtom.id 0x90 = none := by decide
  ven_aa_errno2 : pl.veneerAt aligned_allocAtom.id 0xac = none := by decide
  ven_pm_aa : pl.veneerAt posix_memalignAtom.id 0x24 = none := by decide
  ven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none := by decide

/-- Persistent code-atom context for `__malloc_allzerop`, `calloc`, `aligned_alloc`, and
    `posix_memalign`. -/
@[expose] def MallocngExtCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded malloc_allzeropAtom pl ∗
  CodeAtomLoaded callocAtom pl ∗
  CodeAtomLoaded aligned_allocAtom pl ∗
  CodeAtomLoaded posix_memalignAtom pl

instance instSepPersistentMallocngExtCodeCtx (pl : LinkPlacement) :
    SepPersistent (MallocngExtCodeCtx pl) := by
  unfold MallocngExtCodeCtx
  infer_instance

/-! ## 2. Pure `__malloc_allzerop` Group Result & `CALLOC_ALLZEROP_ZERO_MAX` Bound -/

/-- Exact maximum request size (`sizeClassStride 33 - 4 = 682 * 16 - 4 = 10,908`) for which strong
    `__malloc_allzerop` is guaranteed to return `0#64` on a block freshly returned by `malloc(req)`
    (covering both the `1 .. 4095` fast path and `4096 .. 10,908` multi-page `mal0_clear` loop). -/
@[expose] def CALLOC_ALLZEROP_ZERO_MAX : Nat := 10908

/-- Exact `0#64` / `1#64` return value computed by `malloc_allzeropAtom` for a live block in `g`. -/
@[expose] def allzeropGroupResult (g : Pure.GroupDesc) : BitVec 64 :=
  if g.sc = Pure.MMAP_SC ∨
      (g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc) then
    1#64
  else
    0#64

theorem allzeropGroupResult_zero_or_one (g : Pure.GroupDesc) :
    allzeropGroupResult g = 0#64 ∨ allzeropGroupResult g = 1#64 := by
  unfold allzeropGroupResult; split <;> simp

/-- For any slotted group (`g.sc < 48`), `allzeropGroupResult g` is `1#64` iff
    `isTrimmedSingleMmapGroup g = true` and `0#64` otherwise. -/
theorem allzeropGroupResult_eq_of_sc_lt48 {g : Pure.GroupDesc} (hsc48 : g.sc < 48) :
    allzeropGroupResult g = if isTrimmedSingleMmapGroup g then 1#64 else 0#64 := by
  unfold allzeropGroupResult isTrimmedSingleMmapGroup
  have hne63 : g.sc ≠ Pure.MMAP_SC := by unfold Pure.MMAP_SC; omega
  by_cases h : g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc
  · simp [hne63, hsc48, h]
  · simp [hne63, hsc48, h]

/-- Every group in `MallocngStateInv` with `g.sc < 28` has `allzeropGroupResult g = 0#64`. -/
theorem allzeropGroupResult_eq_zero_of_sc_lt28 {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hg : g ∈ st.groups) (hsc28 : g.sc < 28) :
    allzeropGroupResult g = 0#64 := by
  unfold allzeropGroupResult
  refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
  rcases hcond with h63 | ⟨hl0, hmp, hlt⟩
  · rw [h63] at hsc28; exact absurd hsc28 (by decide)
  · rcases hinv.single_mmap_sc_ge28 g hg (by omega) hl0 hmp with hge28 | ⟨hsc27, hmp1⟩
    · omega
    · rw [hsc27, hmp1] at hlt
      exact absurd hlt (by decide)

private theorem sizeToClass_le27_of_le4076 (req : Nat) (hle : req ≤ 4076) :
    Pure.sizeToClass req ≤ 27 := by
  have hfin : ∀ a : Fin 8, ∀ b : Fin 32,
      a.val * 32 + b.val ≤ 254 → Pure.sizeToClassFromQ (a.val * 32 + b.val) ≤ 27 := by decide
  let q := (req + 3) / 16
  have hq : q ≤ 254 := by dsimp only [q]; omega
  have heq : (q / 32) * 32 + q % 32 = q := by omega
  simpa only [Pure.sizeToClass, heq] using hfin ⟨q / 32, by omega⟩ ⟨q % 32, by omega⟩ (by dsimp only; omega)

private theorem sizeToClass_le31_of_le8172 (req : Nat) (hle : req ≤ 8172) :
    Pure.sizeToClass req ≤ 31 := by
  have hfin : ∀ a : Fin 16, ∀ b : Fin 32,
      a.val * 32 + b.val ≤ 510 → Pure.sizeToClassFromQ (a.val * 32 + b.val) ≤ 31 := by decide
  let q := (req + 3) / 16
  have hq : q ≤ 510 := by dsimp only [q]; omega
  have heq : (q / 32) * 32 + q % 32 = q := by omega
  simpa only [Pure.sizeToClass, heq] using hfin ⟨q / 32, by omega⟩ ⟨q % 32, by omega⟩ (by dsimp only; omega)

private theorem sizeToClass_le33_of_le10908 (req : Nat) (hle : req ≤ CALLOC_ALLZEROP_ZERO_MAX) :
    Pure.sizeToClass req ≤ 33 := by
  unfold CALLOC_ALLZEROP_ZERO_MAX at hle
  have hfin : ∀ a : Fin 22, ∀ b : Fin 32,
      a.val * 32 + b.val ≤ 681 → Pure.sizeToClassFromQ (a.val * 32 + b.val) ≤ 33 := by decide
  let q := (req + 3) / 16
  have hq : q ≤ 681 := by dsimp only [q]; omega
  have heq : (q / 32) * 32 + q % 32 = q := by omega
  simpa only [Pure.sizeToClass, heq] using hfin ⟨q / 32, by omega⟩ ⟨q % 32, by omega⟩ (by dsimp only; omega)

private theorem slottedChoice_bounds_10908 {req sc : Nat}
    (hle : req ≤ CALLOC_ALLZEROP_ZERO_MAX) (hch : SlottedSizeClassChoice req sc) :
    sc ≤ 33 ∧ (28 ≤ sc → 4077 ≤ req) ∧ (32 ≤ sc → 8173 ≤ req) := by
  have h33 := sizeToClass_le33_of_le10908 req hle
  rcases hch with rfl | ⟨hlt32, _, _, rfl⟩
  · refine ⟨h33, fun h28 => ?_, fun h32 => ?_⟩
    · exact Classical.byContradiction fun h => by
        have := sizeToClass_le27_of_le4076 req (by omega); omega
    · exact Classical.byContradiction fun h => by
        have := sizeToClass_le31_of_le8172 req (by omega); omega
  · refine ⟨by omega, fun h28 => ?_, fun _ => by omega⟩
    exact Classical.byContradiction fun h => by
      have := sizeToClass_le27_of_le4076 req (by omega); omega

private theorem no_userAlloc_ge_nextAllocId {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups)
    {idx aid req off : Nat} (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc aid req off) :
    aid < st.nextAllocId := by
  have hgw := inv_groups_wf hinv g hg
  have hslot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hslot
  exact hslot.2.1

/-- For `1 ≤ req ≤ CALLOC_ALLZEROP_ZERO_MAX` (`10,908`), any `SlottedOpenIdStepAt` commits `allocId`
    into a group `g` with `allzeropGroupResult g = 0#64`. -/
theorem slottedOpenIdStepAt_allzerop_zero {vg : VaGranularity}
    {req physBudget slotsBudget allocId physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hle : req ≤ CALLOC_ALLZEROP_ZERO_MAX)
    (hstep : SlottedOpenIdStepAt vg false req physBudget slotsBudget st st'' allocId physRem slotsRem)
    {gPos idx off : Nat} (hgPos : gPos < st''.groups.length)
    (hidx : idx < (st''.groups[gPos]'hgPos).slots.length)
    (hsl : (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    allzeropGroupResult (st''.groups[gPos]'hgPos) = 0#64 := by
  obtain ⟨_, _, _, _, _, _, sc, gPos0, st', hgPos0, off0,
    haid, hsc48, hchoice, hok, _, _, _, hst''⟩ := hstep
  dsimp only at hst''
  subst hst''
  obtain ⟨hsc33, hge28_req, hge32_req⟩ := slottedChoice_bounds_10908 hle hchoice
  let g0 := st'.groups[gPos0]'hgPos0
  let g0' : Pure.GroupDesc :=
    { g0 with availMask := Pure.popLowestBit32 g0.availMask
              slots := g0.slots.set (Pure.ctz32Pure g0.availMask) (.userAlloc st'.nextAllocId req off0) }
  have hgPos' : gPos < st'.groups.length := by
    simpa [Pure.commitUserAllocState] using hgPos
  rcases hok with ⟨hinv', hgPos_ok, hsc_eq, hav_ne, _⟩ |
      ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, htrim, hst', hgPos0_eq⟩
  · have hg_eq : gPos = gPos0 := Classical.byContradiction fun hne => by
      have hg_unch : (Pure.commitUserAllocState st' gPos0 g0').groups[gPos]'hgPos =
          st'.groups[gPos]'hgPos' := by
        dsimp only [Pure.commitUserAllocState]
        exact List.getElem_set_ne (Ne.symm hne) hgPos
      have hsl' : (st'.groups[gPos]'hgPos').slots[idx]'(hg_unch ▸ hidx) = .userAlloc allocId req off := by
        change (Pure.commitUserAllocState st' gPos0 g0').groups[gPos].slots[idx] = _ at hsl
        simpa [hg_unch] using hsl
      have hlt := no_userAlloc_ge_nextAllocId hinv' (List.getElem_mem hgPos') _ hsl'
      omega
    subst hg_eq
    have hg''_eq : (Pure.commitUserAllocState st' gPos g0').groups[gPos]'hgPos = g0' := by
      simp [Pure.commitUserAllocState]
    rw [hg''_eq]
    have hgw0 := inv_groups_wf hinv' g0 (List.getElem_mem hgPos0)
    have hstr_ge : Pure.sizeClassStride g0.sc ≤ g0.stride :=
      hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hsc_eq ▸ hsc48) (Or.inl hav_ne)
    unfold allzeropGroupResult
    dsimp only [g0']
    refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
    rcases hcond with h63 | ⟨hl0, hmp, hlt⟩
    · unfold Pure.MMAP_SC at h63; rw [hsc_eq] at h63; omega
    · have hstr_mp : g0.stride = g0.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride; simp [hl0, hmp]
      omega
  · rcases htrim with ⟨hsc28, _, hinv₁, _, _, _, _, _, _, _, _, _, _, hmp_pos, hfit_trim, _, _⟩
    have hg_eq : gPos = gPos0 := Classical.byContradiction fun hne => by
      have hg_unch : (Pure.commitUserAllocState st' gPos0 g0').groups[gPos]'hgPos =
          st'.groups[gPos]'hgPos' := by
        dsimp only [Pure.commitUserAllocState]
        exact List.getElem_set_ne (Ne.symm hne) hgPos
      have hlt_len1 : gPos < st₁.groups.length := by
        have hlen' : st'.groups.length = st₁.groups.length + 1 := by
          rw [hst']; simp [Pure.insertRootMmapGroupState]
        omega
      have hg1_eq : st'.groups[gPos]'hgPos' = st₁.groups[gPos]'hlt_len1 := by
        simp [hst', Pure.insertRootMmapGroupState, List.getElem_append_left hlt_len1]
      have hsl1 : (st₁.groups[gPos]'hlt_len1).slots[idx]'(by
          change idx < (Pure.commitUserAllocState st' gPos0 g0').groups[gPos].slots.length at hidx
          rwa [← hg1_eq, ← hg_unch]) = .userAlloc allocId req off := by
        change (Pure.commitUserAllocState st' gPos0 g0').groups[gPos].slots[idx] = _ at hsl
        simpa [hg_unch, hg1_eq] using hsl
      have haid1 : st'.nextAllocId = st₁.nextAllocId := by
        rw [hst']; rfl
      have hlt := no_userAlloc_ge_nextAllocId hinv₁ (List.getElem_mem hlt_len1) _ hsl1
      omega
    subst hg_eq
    have hg0_eq : g0 = Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3 := by
      dsimp only [g0]
      subst hgPos0_eq
      simp [hst', Pure.insertRootMmapGroupState]
    have hg''_eq : (Pure.commitUserAllocState st' gPos g0').groups[gPos]'hgPos = g0' := by
      simp [Pure.commitUserAllocState]
    rw [hg''_eq]
    have hfit_mp : req + 20 ≤ mapPages * 4096 := by
      unfold Pure.groupStride at hfit_trim
      simp [hmp_pos] at hfit_trim
      omega
    unfold allzeropGroupResult
    simp only [g0', hg0_eq, Pure.mkRootMmapGroup]
    refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
    rcases hcond with h63 | ⟨_, _, hlt⟩
    · unfold Pure.MMAP_SC at h63; omega
    · by_cases h32 : 32 ≤ sc
      · have hreq8173 := hge32_req h32
        have hmp3 : 3 ≤ mapPages := by omega
        have hstr_le : Pure.sizeClassStride sc ≤ 10912 :=
          (by decide : ∀ s : Fin 34, Pure.sizeClassStride s.val ≤ 10912) ⟨sc, by omega⟩
        omega
      · have hreq4077 := hge28_req hsc28
        have hmp2 : 2 ≤ mapPages := by omega
        have hstr_le : Pure.sizeClassStride sc ≤ 8176 :=
          (by decide : ∀ s : Fin 32, Pure.sizeClassStride s.val ≤ 8176) ⟨sc, by omega⟩
        omega

/-! ## 3. `__malloc_allzerop` Specifications & V4 Weak Stub Proof -/

/-- Open-state `AbiSpec` for `__malloc_allzerop(ptr)` (`stackNeed := 0`) exposing `allzeropGroupResult`. -/
@[expose] def mallocAllzeropOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ Pure.MallocngStateInv st⌝ ∗
    MallocngBlockWithId γ allocId ptr req ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun _ rb' =>
    ∃ₛ (gPos : Nat) (hgPos : gPos < st.groups.length)
       (idx : Nat) (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat),
      ⌜(st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off ∧
        rb'.x0 = allzeropGroupResult (st.groups[gPos]'hgPos)⌝ ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget

#derive_abi_frames mallocAllzeropOpenSpecAt

/-- Closed `AbiSpec` for `__malloc_allzerop(ptr)` returning `0#64 ∨ 1#64` over any live block. -/
@[expose] def mallocAllzeropSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ ∗ block ptr req ∗ heap physAvail slotsAvail

#derive_abi_frames mallocAllzeropSpec

/-- Closed `AbiSpec` for `__malloc_allzerop(ptr)` deterministically returning `0#64`. -/
@[expose] def mallocAllzeropZeroSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ block ptr req ∗ heap physAvail slotsAvail

#derive_abi_frames mallocAllzeropZeroSpec

private def weakAllzeropPureSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

private theorem mallocng_calloc_malloc_allzerop_pure_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl) :
    AbiCallOk onExit (pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id) ctx weakAllzeropPureSpec := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False,
      callConvs := callocAllzerop_ccTable }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun _ => emp
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded mallocng_calloc_malloc_allzeropAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp)
      (ABI.V2.atomVeneersLoaded_of_noCallRelocs (atom := mallocng_calloc_malloc_allzeropAtom) (pl := pl) (by decide))
  have hLower := callocAllzerop_lowerSound onExit pl ctx envCtx hcode hVen
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := v4Spec) rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _)
    (fun _ rb' => by
      change ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 0#64]⌝ ⊢ ⌜rb'.x0 = 0#64⌝
      refine pure_elim fun h => ?_
      have hx0 : rb'.x0 = 0#64 := by simpa using h
      exact pure_intro hx0)
    hLower fun args _ => ?_
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  dsimp only [v4Spec]
  sep_frame

/-- Weak `allzerop` stub (`mallocng_calloc_malloc_allzeropAtom`: `0x00: mov w0, #0; 0x04: ret`)
    unconditionally returns `0#64` for every `(ptr, req)`. -/
theorem mallocng_calloc_malloc_allzerop_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl) :
    AbiCallOk onExit (pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id) ctx
      (mallocAllzeropZeroSpec heap block ptr req physAvail slotsAvail) := by
  intro rb cap hsp hcap
  dsimp only [mallocAllzeropZeroSpec]
  have hpure := mallocng_calloc_malloc_allzerop_pure_ok (onExit := onExit) hcode rb cap hsp hcap
  have hfr := Reaches.frame (R := block ptr req ∗ heap physAvail slotsAvail) hpure
  refine Reaches.mono_pre
    (by dsimp only [weakAllzeropPureSpec]; sep_frame)
    (Reaches.mono_post ?_ hfr)
  intro pc'
  dsimp only [weakAllzeropPureSpec]
  rw [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun rb' => by sep_frame

/-- Symbol-level weak `allzerop` stub contract when `__malloc_allzerop` resolves to
    `mallocng_calloc_malloc_allzeropAtom`. -/
theorem mallocng_calloc_malloc_allzerop_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropZeroSpec heap block ptr req physAvail slotsAvail) := by
  rw [hsym]
  exact mallocng_calloc_malloc_allzerop_atom_ok heap block ptr req physAvail slotsAvail hcode

/-! ## 4. Strong `malloc_allzeropAtom` Proof (`0x00 .. 0x168`) via ProofLib V4 -/

private theorem and_0xf_zero_allzerop {v : BitVec 64} (h : v.toNat % 16 = 0) :
    v &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 from rfl, h]; rfl

private theorem az_bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have h1 : a &&& 0xfffffffffffff000#64 = Arm64.Obj.pageOf a := rfl
  have h2 : a &&& 0xfff#64 = Arm64.Obj.lo12Of a := rfl
  rw [h1, h2]
  exact add_pageOf_lo12Of a

private theorem bv64_add_neg4 (p : BitVec 64) : p + 0xfffffffffffffffc#64 = p - 4#64 := by bv_omega
private theorem bv64_add_neg3 (p : BitVec 64) : p + 0xfffffffffffffffd#64 = p - 3#64 := by bv_omega
private theorem bv64_add_neg2 (p : BitVec 64) : p + 0xfffffffffffffffe#64 = p - 2#64 := by bv_omega

private theorem bv64_ashr32_shl32_of_lt48 {n : Nat} (h : n < 48) :
    (BitVec.ofNat 64 n <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 64 n <<< 32 = BitVec.ofNat 64 (n * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n * 2 ^ 32 < 2 ^ 64)]
  rw [h1]
  have hmsb : (BitVec.ofNat 64 (n * 2 ^ 32)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n * 2 ^ 32 < 2 ^ 64)]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight_of_msb_false hmsb]
  simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : n * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_sext32_shl1_of_lt48 {n : Nat} (h : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 =
      BitVec.ofNat 64 (2 * n) := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [htr]
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 2,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]

private theorem bv32_zext8_and1f_ibHdr {idx remSlack : Nat} (hidx : idx < 32) :
    (Pure.ibHdrByte idx remSlack).zeroExtend 32 &&& 0x1f#32 = BitVec.ofNat 32 idx := by
  have h := ibHdrByte_and1f_w32 (idx := idx) (remSlack := remSlack) hidx
  have h1 : (Pure.ibHdrByte idx remSlack).zeroExtend 32 =
      BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
  rw [h1]
  simpa [truncate32_and] using h

private theorem bv32_zext8_and1f_flags {lastIdx : Nat} {freeable : Bool} {sc mapPages : Nat}
    (hlast : lastIdx < 32) :
    ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8).zeroExtend 32 &&& 0x1f#32 =
      BitVec.ofNat 32 lastIdx := by
  have h1f := realloc_packMetaFlags_lo8_and1f (freeable := freeable) (sc := sc)
    (mapPages := mapPages) hlast
  have htr : ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8).zeroExtend 32 =
      BitVec.truncate 32
        (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
  rw [htr, show (0x1f#32 : BitVec 32) = BitVec.truncate 32 0x1f#64 from rfl, ← truncate32_and, h1f]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]

private theorem bv32_zext16_and_fc0_63 {lastIdx : Nat} {freeable : Bool} {mapPages : Nat} :
    ((Pure.packMetaFlags lastIdx freeable Pure.MMAP_SC mapPages).extractLsb' 0 16).zeroExtend 32 &&&
      0xfc0#32 = 0xfc0#32 := by
  have h := realloc_packMetaFlags_lo16_and_fc0 (lastIdx := lastIdx) (freeable := freeable)
    (mapPages := mapPages)
  have htr := congrArg (BitVec.truncate 32) h
  have hze : BitVec.truncate 32
      (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16)) =
      ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
  simpa [Pure.MMAP_SC, truncate32_and, hze] using htr

private def mallocAllzeropOpenRoSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    (mallocAllzeropOpenSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget).pre rb
  post := (mallocAllzeropOpenSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget).post

private theorem malloc_allzerop_open_ro_atom_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr malloc_allzeropAtom.id) ctx
      (mallocAllzeropOpenRoSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym == 0 then pl.atomAddr malloc_contextAtomId
        else if sym == 1 then pl.atomAddr malloc_size_classesAtomId
        else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := mallocAllzerop_ccTable }
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded malloc_allzeropAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp)
      (ABI.V2.atomVeneersLoaded_of_noCallRelocs (atom := malloc_allzeropAtom) (pl := pl) (by decide))
  have hLower := mallocAllzerop_lowerSoundWith onExit pl ctx envCtx hcode hVen (by
    intro desc hd
    simp only [mallocAllzerop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
  let postV4 : MachineRegs → List Val → SepProp := fun _ rets =>
    ∃ₛ (gPos : Nat) (hgPos : gPos < st.groups.length)
       (idx : Nat) (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat),
      ⌜(st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off ∧
        rets = [.int .w64 (allzeropGroupResult (st.groups[gPos]'hgPos))]⌝ ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  refine abiCallOk_of_v4_noTpidrWith_rb (post := postV4) (Nat.le_refl 0)
    (fun rb rb' _ => by
      change postV4 rb [Val.int .w64 rb'.x0] ⊢ _
      dsimp only [postV4, mallocAllzeropOpenRoSpecAt, mallocAllzeropOpenSpecAt]
      refine sepExists_mono fun gPos => sepExists_mono fun hgPos =>
        sepExists_mono fun idx => sepExists_mono fun hidx => sepExists_mono fun off => ?_
      refine pure_sepConj_elim_left fun ⟨hsl, hret⟩ => ?_
      have hx0 : rb'.x0 = allzeropGroupResult (st.groups[gPos]'hgPos) := by simpa using hret
      exact pure_sepConj_intro_left ⟨hsl, hx0⟩ (Entails.refl _))
    hLower fun rb0 ab _ => ?_
  change ((RODataAtomLoaded malloc_size_classesAtom pl ∗
      ⌜rb0.x0 = ptr ∧ Pure.MallocngStateInv st⌝ ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } mallocAllzerop_l2 ab
      (fun rets => |==> (emp ∗ postV4 rb0 rets))
      (fun rets => |==> (emp ∗ postV4 rb0 rets))
      (fun out _ => onExit out) 0 [Val.int .w64 rb0.x0]
  rw [sepConj_emp]
  simp only [MallocngBlockWithId, sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun info => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb0.x0 = ptr ∧ Pure.MallocngStateInv st⌝ ∗
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        info.ptr = ptr ∧ info.reqSize = req⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hinv⟩ =>
    pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ => ?_
  rw [hx0]
  unfold mmapOpenHeapSepAt
  refine Entails.trans (Q := ⌜st.allocTable allocId = some (Pure.encodeBlockInfo info)⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        sepList (groupSepAt vg) st.groups)) ?_ ?_
  · refine Entails.trans ?_ (Entails.of_eq (pers_and_eq_sepConj _ _))
    refine sepAnd_intro ?_ (Entails.refl _)
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ghostNatMapAuth γ st.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          sepList (groupSepAt vg) st.groups))
      (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup)
  refine pure_sepConj_elim_left fun htbl => ?_
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw_raw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  let g := st.groups[gPos]'hgPos
  have hgw : Pure.GroupWf st g := hgw_raw
  have hsl : g.slots[idx]'hidx = .userAlloc allocId req off := by
    dsimp only [g]; rwa [hinfo_req] at hsl_raw
  have hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    dsimp only [g]; rwa [hinfo_ptr] at hptr_raw
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hoff16_le : offset16 ≤ 65535 := hsf.offset16_le
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = ptr + BitVec.ofNat 64 req := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp; rw [hexp, hpEnd, sepConj_assoc]
  obtain ⟨HdrRest, hhdr_eq⟩ : ∃ HdrRest : SepProp,
      groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ : ∃ CtxRest : SepProp,
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) := ⟨_, rfl⟩
  obtain ⟨MaRest, hma_eq⟩ : ∃ MaRest : SepProp,
      metaAreaSep st.secret ma = (ptsToU64 ma.base .full st.secret ∗ MaRest) := ⟨_, rfl⟩
  let Rest : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    HdrRest ∗ CtxRest ∗ MaRest ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) (Pure.eraseAt st.metaAreas maIdx) ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    physMem physBudget ∗ vaSlotsAt vg slotsBudget ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)
  let Active : SepProp :=
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
    ptsToU64 g.groupAddr .full g.metaAddr ∗
    ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
    ptsToU64 (g.metaAddr + 32#64) .full flags ∗
    ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
    ptsToU64 ma.base .full st.secret ∗
    Rest
  have hUnpack :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        sepList (groupSepAt vg) st.groups) ⊢ Active := by
    dsimp only [Active, Rest]
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos,
      groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
    unfold allocMetaStateSepAt groupMetaOnlySep
    rw [hhdr_eq, hctx_eq, sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx,
      hma_get, hma_eq]
    sep_frame
  have hRepack : Active ⊢
      (MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) := by
    dsimp only [Active, Rest]
    have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
        MallocngBlockWithId γ allocId ptr req := by
      unfold MallocngBlockWithId
      refine Entails.trans ?_ (sepExists_intro _ info)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
    have hma_reasm : (ptsToU64 ma.base .full st.secret ∗ MaRest ∗
        sepList (metaAreaSep st.secret) (Pure.eraseAt st.metaAreas maIdx)) =
        sepList (metaAreaSep st.secret) st.metaAreas := by
      rw [← sepConj_assoc, ← hma_eq, ← hma_get]
      exact (sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx).symm
    have hgrp_reasm :
        (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
          (ptsToU64 g.metaAddr .full g.prevMeta ∗
            ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            ptsToU64 (g.metaAddr + 32#64) .full flags) ∗
          (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
        sepList (groupSepAt vg) st.groups := by
      change (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗
          (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) = _
      rw [← hhdr_eq, sepList_extract (groupSepAt vg) st.groups gPos hgPos,
        groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
      ac_rfl
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    rw [hctx_eq, ← hma_reasm, ← hgrp_reasm]
    refine Entails.trans ?_ (sepConj_mono_left _ hblk_intro)
    sep_frame
  -- Shared block 21 (`ret [0]`):
  have hBlk21 : ∀ rv : BitVec 64, rv = allzeropGroupResult g →
      Active ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } mallocAllzerop_l2 ab
        (fun rets => |==> (emp ∗ postV4 rb0 rets))
        (fun rets => |==> (emp ∗ postV4 rb0 rets))
        (fun out _ => onExit out) 21 [.int .w64 rv] := by
    intro rv hrv
    wp_erased_enter_l2
    wp_erased_term
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    change Active ⊢ postV4 rb0 [.int .w64 rv]
    dsimp only [postV4]
    refine Entails.trans hRepack ?_
    refine Entails.trans ?_ (sepExists_intro _ gPos)
    refine Entails.trans ?_ (sepExists_intro _ hgPos)
    refine Entails.trans ?_ (sepExists_intro _ idx)
    refine Entails.trans ?_ (sepExists_intro _ hidx)
    refine Entails.trans ?_ (sepExists_intro _ off)
    exact pure_sepConj_intro_left ⟨hsl, by rw [hrv]⟩ (Entails.refl _)
  refine Entails.trans hUnpack ?_
  -- Block 0 (`ands x4, x0, #0xf; b.ne 0x58`):
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [and_0xf_zero_allzerop hptr_al]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (IB header loads `ptr - 4`, `ptr - 3`, `ptr - 2`):
  wp_erased_enter_l2
  have hib_split :
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
        (ptsToU8 (ptr - 4#64) .full 0#8 ∗
         ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
         ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16)) :=
    ibHeaderBytes_split_b3 ptr idx remSlack offset16
  let ActiveNoIb : SepProp :=
    ptsToU64 g.groupAddr .full g.metaAddr ∗
    ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
    ptsToU64 (g.metaAddr + 32#64) .full flags ∗
    ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
    ptsToU64 ma.base .full st.secret ∗
    Rest
  have hActive_ib : Active =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ActiveNoIb) := by
    dsimp only [Active, ActiveNoIb]; rw [hib_split]; ac_rfl
  refine Entails.trans (Entails.of_eq hActive_ib) ?_
  wp_erased_pure
  refine wpOps_load_u8_erased (addr := ptr - 4#64) (by exact bv64_add_neg4 ptr) ?_
  refine Entails.trans (Q := ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
        ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗ ActiveNoIb)) (by sep_perm) ?_
  wp_erased_pure
  refine wpOps_load_u8_erased (addr := ptr - 3#64) (by exact bv64_add_neg3 ptr) ?_
  refine Entails.trans (Q := ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ActiveNoIb)) (by sep_perm) ?_
  wp_erased_pure
  refine wpOps_load_u16_erased (addr := ptr - 2#64) (by exact bv64_add_neg2 ptr) ?_
  refine Entails.trans (by rw [hActive_ib]; sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  wp_erased_term
  have hb0_eq : (BitVec.zeroExtend 32 (0#8) == 0#32) = true := rfl
  rw [hb0_eq]; simp only [↓reduceIte]
  rw [bv32_zext8_and1f_ibHdr hidx_lt32]
  have hw1_idx : (BitVec.ofNat 32 idx).zeroExtend 64 = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  have hw2_off : (BitVec.ofNat 16 offset16).zeroExtend 64 = BitVec.ofNat 64 offset16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : offset16 < 65536)]
  rw [hw1_idx, hw2_off]
  -- Block 5 (`g = ptr + (-16 - (offset16 << 4))`, load `meta = [g]`, load `meta->mem = [meta + 16]`):
  wp_erased_enter_l2
  have hlsl_off :
      ((BitVec.ofNat 64 offset16).truncate 32 <<< 4).signExtend 64 =
        BitVec.ofNat 64 (16 * offset16) := by
    have htr : (BitVec.ofNat 64 offset16).truncate 32 = BitVec.ofNat 32 offset16 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]
    have hsh : BitVec.ofNat 32 offset16 <<< 4 = BitVec.ofNat 32 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]
    rw [hsh]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  have hptr_grp : ptr + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = g.groupAddr := by
    have hmul16 : 16 * offset16 = idx * g.stride + 16 * off := hsf.offset16_mul16
    have hp_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
      dsimp only [g] at hptr hmul16 ⊢
      rw [hptr]; unfold Pure.GroupDesc.slotAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc 16, ← hmul16]
    rw [hp_g]; bv_omega
  wp_erased_pure
  refine Entails.trans (Q := ptsToU64 g.groupAddr .full g.metaAddr ∗ _)
    (by dsimp only [Active]; sep_perm) ?_
  refine wpOps_load_u64_erased (addr := g.groupAddr) (by
    change ptr + (0xfffffffffffffff0#64 -
      ((BitVec.ofNat 64 offset16).truncate 32 <<< 4).signExtend 64) = _
    rw [hlsl_off, hptr_grp]) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ _)
    (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := g.metaAddr + 16#64) rfl ?_
  refine Entails.trans (by dsimp only [Active]; sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  rw [hlsl_off, hptr_grp, beq_self_eq_true]
  wp_erased_term
  -- Block 7 (`ldrb w5, [x0, #0x20]; cmp idx, lastIdx; b.gt`):
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (Q := ptsToU8 (g.metaAddr + 32#64) .full (flags.extractLsb' 0 8) ∗ _) (by
    dsimp only [Active]
    rw [realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
    sep_perm) ?_
  refine wpOps_load_u8_erased (addr := g.metaAddr + 32#64) rfl ?_
  refine Entails.trans (by
    dsimp only [Active]
    rw [realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
    sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  wp_erased_term
  rw [bv32_zext8_and1f_flags hlast_lt32]
  have hsgt_false : BitVec.slt (BitVec.ofNat 32 g.lastIdx)
      ((BitVec.ofNat 64 idx).truncate 32) = false := by
    have htr : (BitVec.ofNat 64 g.lastIdx).truncate 32 = BitVec.ofNat 32 g.lastIdx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [← htr]
    exact slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last
  rw [hsgt_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 8 (`availMask` bit check):
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (Q := ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ _)
    (by dsimp only [Active]; sep_perm) ?_
  refine wpOps_load_u32_erased (addr := g.metaAddr + 24#64) rfl ?_
  refine Entails.trans (by dsimp only [Active]; sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  wp_erased_term
  have hav_bit0 :
      ((g.availMask >>> (((BitVec.ofNat 64 idx).truncate 32).toNat % 32)).zeroExtend 64 &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have htr : ((BitVec.ofNat 64 idx).truncate 32).toNat % 32 = idx := by
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx_lt32]
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, htr]
    have hmod : (g.availMask.toNat >>> idx) % 2 ^ 64 % 2 = if g.availMask.getLsbD idx then 1 else 0 := by
      have hlt : g.availMask.toNat >>> idx < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.lt_trans g.availMask.isLt (by decide))
      rw [Nat.mod_eq_of_lt hlt]
      simp only [BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two]
      cases Nat.mod_two_eq_zero_or_one (g.availMask.toNat >>> idx) with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    rw [show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 1 = 2 from rfl, hmod, hsf.avail_false]
    rfl
  rw [hav_bit0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 9 (`freedMask` bit check):
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (Q := ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ _)
    (by dsimp only [Active]; sep_perm) ?_
  refine wpOps_load_u32_erased (addr := g.metaAddr + 28#64) rfl ?_
  refine Entails.trans (by dsimp only [Active]; sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  wp_erased_term
  have hfr_bit0 :
      ((g.freedMask >>> (((BitVec.ofNat 64 idx).truncate 32).toNat % 32)).zeroExtend 64 &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have htr : ((BitVec.ofNat 64 idx).truncate 32).toNat % 32 = idx := by
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx_lt32]
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, htr]
    have hmod : (g.freedMask.toNat >>> idx) % 2 ^ 64 % 2 = if g.freedMask.getLsbD idx then 1 else 0 := by
      have hlt : g.freedMask.toNat >>> idx < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.lt_trans g.freedMask.isLt (by decide))
      rw [Nat.mod_eq_of_lt hlt]
      simp only [BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two]
      cases Nat.mod_two_eq_zero_or_one (g.freedMask.toNat >>> idx) with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    rw [show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 1 = 2 from rfl, hmod, hsf.freed_false]
    rfl
  rw [hfr_bit0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 10 (`secret` comparison between `metaArea.base` and `malloc_context`):
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]
    exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (Q := ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ _)
    (by dsimp only [Active]; sep_perm) ?_
  refine wpOps_load_u64_erased (addr := pl.atomAddr malloc_contextAtom.id) (by
    change ((pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) +
      (pl.atomAddr malloc_contextAtom.id &&& 0xfff#64)) = _
    exact az_bv64_page_add_lo12 _) ?_
  refine Entails.trans (Q := ptsToU64 ma.base .full st.secret ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ma.base) (by exact hpage_ma) ?_
  refine Entails.trans (by dsimp only [Active]; sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  wp_erased_term
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 11 (`ldrh w3, [x0, #0x20]; ubfx sc; cmp sc, #0x2f; b.hi 18`):
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h
    · omega
    · change g.sc = 63 at h; omega
  have hubfx_sc :
      ((flags.extractLsb' 0 16).zeroExtend 64 >>> 6) &&& 0x3f#64 =
        BitVec.ofNat 64 g.sc :=
    realloc_packMetaFlags_lo16_ubfx6 hsc_lt64
  have hmp_lt52 : g.mapPages < 2 ^ 52 := by
    by_cases hmp : 0 < g.mapPages
    · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2
      unfold Pure.PURE_USER_VA_LIMIT at this; omega
    · omega
  have hsxtw_w2 : ((BitVec.ofNat 64 offset16).truncate 32).signExtend 64 = BitVec.ofNat 64 offset16 := by
    have htr : (BitVec.ofNat 64 offset16).truncate 32 = BitVec.ofNat 32 offset16 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (Q := ptsToU16 (g.metaAddr + 32#64) .full (flags.extractLsb' 0 16) ∗ _) (by
    dsimp only [Active]
    rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
    sep_perm) ?_
  refine wpOps_load_u16_erased (addr := g.metaAddr + 32#64) rfl ?_
  refine Entails.trans (by
    dsimp only [Active]
    rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
    sep_perm : _ ⊢ Active) ?_
  wp_erased_pure
  wp_erased_term
  rw [hubfx_sc]
  rcases hsf.sc_cases with hsc48 | hsc63
  · -- Case `g.sc < 48`: `ugt sc 47 = false` -> Block 12!
    have hugt_false : BitVec.ult 0x2f#32 ((BitVec.ofNat 64 g.sc).truncate 32) = false := by
      simp only [BitVec.ult, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32), decide_eq_false_iff_not]; omega
    rw [hugt_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) :=
      Entails.trans (Entails.of_eq (pers_dup _))
        (sepConj_mono_right _ (roData_sizeClass_u16 hsc48))
    have hActive_ro : Active ⊢
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) ∗ Active := by
      dsimp only [Active, Rest]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hro_u) (by sep_perm))
    refine Entails.trans hActive_ro ?_
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 := by
      calc (idx + 1) * u ≤ 32 * 65535 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 21 := by decide
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hu_ze : (BitVec.ofNat 16 u).zeroExtend 64 = BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    have hu_ze32 : (BitVec.ofNat 16 u).zeroExtend 32 = BitVec.ofNat 32 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    -- Block 12 (load `size_classes[sc]`, check `offset16 >= idx * u`):
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_load_u16_erased
      (addr := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) (by
        change ((pl.atomAddr malloc_size_classesAtomId &&& 0xfffffffffffff000#64) +
          (pl.atomAddr malloc_size_classesAtomId &&& 0xfff#64)) +
          (((BitVec.ofNat 64 g.sc).truncate 32).signExtend 64 <<< 1) = _
        rw [az_bv64_page_add_lo12, bv64_sext32_shl1_of_lt48 hsc48]) ?_
    wp_erased_pure
    wp_erased_term
    rw [hu_ze32, hu_ze, bv64_ashr32_shl32_of_lt48 hsc48]
    have hmul_iu32 : (BitVec.ofNat 64 idx).truncate 32 * BitVec.ofNat 32 u = BitVec.ofNat 32 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_mul,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32)]
    rw [hmul_iu32]
    have hslt_u_false : BitVec.slt ((BitVec.ofNat 64 offset16).truncate 32) (BitVec.ofNat 32 (idx * u)) = false := by
      have htr : (BitVec.ofNat 64 (idx * u)).truncate 32 = BitVec.ofNat 32 (idx * u) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      rw [← htr]
      exact slt32_ofNat_false_of_le (Nat.lt_of_le_of_lt hiu_le (Nat.lt_trans hiu1_lt (by decide)))
        (by omega) hu_lo
    rw [hslt_u_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul_iu64 : (BitVec.ofNat 32 (idx * u)).zeroExtend 64 = BitVec.ofNat 64 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32)]
    rw [hmul_iu64]
    -- Block 13 (check `offset16 < (idx + 1) * u`):
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    have hadd_iu32 :
        (BitVec.ofNat 64 u).truncate 32 + (BitVec.ofNat 64 (idx * u)).truncate 32 =
          (BitVec.ofNat 64 ((idx + 1) * u)).truncate 32 := by
      have heq_n : u + idx * u = (idx + 1) * u := by rw [Nat.succ_mul, Nat.add_comm]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_add, heq_n,
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32)]
    rw [hadd_iu32]
    have hsge_false :
        BitVec.sle ((BitVec.ofNat 64 ((idx + 1) * u)).truncate 32)
          ((BitVec.ofNat 64 offset16).truncate 32) = false :=
      sle32_ofNat_false_of_lt (by omega : offset16 < 2 ^ 31)
        (Nat.lt_trans hiu1_lt (by decide)) hu_hi
    rw [hsge_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Shared Block 15 continuation (`0xe8 .. 0x118`):
    have hBlk15 :
        (ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
            .discarded (BitVec.ofNat 16 u) ∗ Active) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } mallocAllzerop_l2 ab
          (fun rets => |==> (emp ∗ postV4 rb0 rets))
          (fun rets => |==> (emp ∗ postV4 rb0 rets))
          (fun out _ => onExit out) 15
          [.int .w64 flags,
           .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
           .int .w64 (pl.atomAddr malloc_size_classesAtomId &&& 0xfffffffffffff000#64),
           .int .w64 (BitVec.ofNat 64 g.sc)] := by
      wp_erased_enter_l2
      wp_erased_pure
      have hlsl1_sc : (BitVec.ofNat 64 g.sc <<< 1) = BitVec.ofNat 64 (2 * g.sc) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 2,
          Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * g.sc < 2 ^ 64)]
      refine wpOps_load_u16_erased
        (addr := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) (by
          change ((pl.atomAddr malloc_size_classesAtomId &&& 0xfffffffffffff000#64) +
            (pl.atomAddr malloc_size_classesAtomId &&& 0xfff#64)) +
            (BitVec.ofNat 64 g.sc <<< 1) = _
          rw [az_bv64_page_add_lo12, hlsl1_sc]) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      wp_erased_pure
      wp_erased_term
      rw [realloc_packMetaFlags_lo8_and1f hlast_lt32, hu_ze]
      have hstr_eq : BitVec.ofNat 64 u <<< 4 =
          BitVec.ofNat 64 (Pure.sizeClassStride g.sc) := by
        apply BitVec.eq_of_toNat_eq
        unfold Pure.sizeClassStride Pure.UNIT
        change (BitVec.ofNat 64 u <<< 4).toNat = (BitVec.ofNat 64 (u * 16)).toNat
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : u * 16 < 2 ^ 64)]
      rw [hstr_eq]
      by_cases hlast0 : g.lastIdx = 0
      · rw [hlast0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 16 (`tst flags, #0xfffffffffffff000; b.eq 21`):
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
        by_cases hmp0 : g.mapPages = 0
        · rw [hmp0]; simp only [Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
          refine hBlk21 0#64 ?_
          unfold allzeropGroupResult
          refine (ite_eq_right_iff.mpr fun hcond => False.elim ?_).symm
          rcases hcond with h63 | ⟨_, hmp, _⟩
          · unfold Pure.MMAP_SC at h63; omega
          · omega
        · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
          have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
          have hmp_ne0 : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            have htn := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
            omega
          rw [hmp_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          -- Block 17 (`(mapPages*4096 - 16) < sizeClassStride g.sc`):
          wp_erased_enter_l2
          wp_erased_pure
          wp_erased_term
          rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
          have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 =
              BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
          rw [hsub16_mp]
          have hstr_bnd := (Pure.sizeClassStride_bounds hsc48).2
          have hnot63 : g.sc ≠ Pure.MMAP_SC := by unfold Pure.MMAP_SC; omega
          by_cases hlt : g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc
          · have huge : BitVec.ule (BitVec.ofNat 64 (Pure.sizeClassStride g.sc))
                (BitVec.ofNat 64 (g.mapPages * 4096 - 16)) = false := by
              rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
              simp [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride g.sc < 2 ^ 64)]; omega
            rw [huge]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine hBlk21 1#64 ?_
            unfold allzeropGroupResult
            exact (ite_eq_left_iff.mpr fun h => absurd (Or.inr ⟨hlast0, hmp_pos, hlt⟩) h).symm
          · have huge : BitVec.ule (BitVec.ofNat 64 (Pure.sizeClassStride g.sc))
                (BitVec.ofNat 64 (g.mapPages * 4096 - 16)) = true := by
              rw [BitVec.ule_eq_decide, decide_eq_true_eq]
              simp [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride g.sc < 2 ^ 64)]; omega
            rw [huge]; simp only [↓reduceIte]
            refine hBlk21 0#64 ?_
            unfold allzeropGroupResult
            exact (ite_eq_right_iff.mpr fun hcond => by
              rcases hcond with h63 | ⟨_, _, h⟩
              · exact absurd h63 hnot63
              · exact absurd h hlt).symm
      · have hlast_ne0 : (BitVec.ofNat 64 g.lastIdx != 0#64) = true := by
          rw [bne_iff_ne]; intro heq
          have htn := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn
          exact hlast0 htn
        rw [hlast_ne0]; simp only [↓reduceIte]
        refine hBlk21 0#64 ?_
        unfold allzeropGroupResult
        refine (ite_eq_right_iff.mpr fun hcond => False.elim ?_).symm
        rcases hcond with h63 | ⟨hl0, _⟩
        · unfold Pure.MMAP_SC at h63; omega
        · exact hlast0 hl0
    -- Block 14 (`ldr flags, [meta + 0x20]; tst flags, #0xfffffffffffff000; b.ne 22`):
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans (Q := ptsToU64 (g.metaAddr + 32#64) .full flags ∗ _)
      (by dsimp only [Active]; sep_perm) ?_
    refine wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_
    refine Entails.trans (by dsimp only [Active]; sep_perm : _ ⊢
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
        .discarded (BitVec.ofNat 16 u) ∗ Active) ?_
    wp_erased_pure
    wp_erased_term
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
    by_cases hmp0 : g.mapPages = 0
    · rw [hmp0]; simp only [Nat.zero_mul, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_size_classesAtomId := rfl
      rw [hsym1]; exact hBlk15
    · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
      have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
      have hmp_ne0 : (BitVec.ofNat 64 (g.mapPages * 4096) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have htn := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
        omega
      rw [hmp_ne0]; simp only [↓reduceIte]
      -- Block 22 (`mapPages > 0` offset check -> Block 23 -> Block 15):
      have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
      have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
          BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
        apply BitVec.eq_of_toNat_eq
        have h1 : BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 =
            BitVec.ofNat 64 (g.mapPages * 256) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
        rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_term
      rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hlsr_mp, hsxtw_w2]
      have hult_false :
          BitVec.ult (BitVec.ofNat 64 (g.mapPages * 256 - 1)) (BitVec.ofNat 64 offset16) = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
        simp [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]; omega
      rw [hult_false]; simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2
      wp_erased_term
      have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_size_classesAtomId := rfl
      rw [hsym1]; exact hBlk15
  · -- Case `g.sc = 63` (`MMAP_SC`): `ugt 63 47 = true` -> Block 18 -> 19 -> 24 -> 20 -> 21!
    have hugt_true : BitVec.ult 0x2f#32 ((BitVec.ofNat 64 g.sc).truncate 32) = true := by
      rw [hsc63]; decide
    rw [hugt_true]; simp only [↓reduceIte]
    have hmp_pos : 0 < g.mapPages := (hgw.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
    have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
    have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
    -- Block 18 (`flags_lo16 & 0xfc0 == 0xfc0`):
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    have hfc0 : ((flags.extractLsb' 0 16).zeroExtend 64).truncate 32 &&& 0xfc0#32 = 0xfc0#32 := by
      have htr : ((flags.extractLsb' 0 16).zeroExtend 64).truncate 32 =
          (flags.extractLsb' 0 16).zeroExtend 32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
      rw [htr]; dsimp only [flags]; rw [hsc63]; exact bv32_zext16_and_fc0_63
    rw [hfc0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 19 (`ldr flags, [meta + 0x20]; tst flags, #0xfffffffffffff000; b.ne 24`):
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans (Q := ptsToU64 (g.metaAddr + 32#64) .full flags ∗ _)
      (by dsimp only [Active]; sep_perm) ?_
    refine wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_
    refine Entails.trans (by dsimp only [Active]; sep_perm : _ ⊢ Active) ?_
    wp_erased_pure
    wp_erased_term
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
    have hmp_ne0 : (BitVec.ofNat 64 (g.mapPages * 4096) != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
      omega
    rw [hmp_ne0]; simp only [↓reduceIte]
    -- Block 24 (`(mapPages * 256 - 1) >= offset16` -> Block 20 -> Block 21 returning `1#64`):
    have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
        BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 =
          BitVec.ofNat 64 (g.mapPages * 256) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
      rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hlsr_mp, hsxtw_w2]
    have huge_true :
        BitVec.ule (BitVec.ofNat 64 offset16) (BitVec.ofNat 64 (g.mapPages * 256 - 1)) = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq]
      simp [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]; omega
    rw [huge_true]; simp only [↓reduceIte]
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    refine hBlk21 1#64 ?_
    unfold allzeropGroupResult
    exact (ite_eq_left_iff.mpr fun h => absurd (Or.inl hsc63) h).symm

/-- Open-state `AbiCallOk` for strong `malloc_allzeropAtom` (`0x00 .. 0x168`). -/
theorem malloc_allzerop_open_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (_hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr malloc_allzeropAtom.id) ctx
      (mallocAllzeropOpenSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget) := by
  intro rb cap hsp hcap
  have hro_dup : ctx ⊢ ctx ∗ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hsc_ro)
  refine Reaches.mono_pre ?_
    (malloc_allzerop_open_ro_atom_ok_at hcode st retiredIds allocId ptr req physBudget slotsBudget
      rb cap hsp hcap)
  dsimp only [mallocAllzeropOpenRoSpecAt]
  exact Entails.trans (sepConj_mono_left _ hro_dup) (by sep_perm)

/-! ## 5. Symbol-Level & Closed `MallocngHeapPAt` / `@[fn_spec]` Contracts -/

/-- Symbol-level open-state `AbiCallOk` for `__malloc_allzerop(ptr)` (`malloc_allzeropAtom`). -/
theorem malloc_allzerop_open_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropOpenSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget) := by
  rw [hplExt.sym_allzerop]
  exact malloc_allzerop_open_atom_ok_at hpl hcode hsc_ro st retiredIds allocId ptr req physBudget slotsBudget

/-- Closed `MallocngHeapPAt vg` contract for `__malloc_allzerop(ptr)` returning `0#64 ∨ 1#64`
    for any live block `MallocngBlock γ ptr req`. -/
theorem malloc_allzerop_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocAllzeropSpec]
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (⌜rb0.x0 = ptr⌝ ∗ MallocngBlock γ ptr req ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail)) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (⌜rb0.x0 = ptr⌝ ∗ (∃ₛ allocId, MallocngBlockWithId γ allocId ptr req) ∗
          MallocngHeapPAt vg P γ pl physAvail slotsAvail))
      by rw [MallocngBlock_eq_exists_withId]; exact Entails.rfl) ?_
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocId => ?_
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := rb0.x0 = ptr ∧ Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hx0, hinv, hcap, hP⟩ => ?_
  have hopen := malloc_allzerop_open_sym_ok_at (vg := vg) (onExit := onExit) (γ := γ) hpl hplExt hcode hsc_ro
    st retiredIds allocId ptr req (physAvail + pe) (slotsAvail + se) rb0 0 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [mallocAllzeropOpenSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp : rb0.x0 = ptr ∧ Pure.MallocngStateInv st := ⟨hx0, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocAllzeropOpenSpecAt]
    refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
      sepExists_elim fun idx => sepExists_elim fun _ => sepExists_elim fun _ => ?_
    refine Entails.trans ?_ (sepConj_mono_right _
      (sepConj_mono (MallocngBlockWithId_to_block (allocId := allocId))
        (mmapOpenHeapSepAt_to_heapPAt (retiredIds := retiredIds) hinv hcap hP)))
    refine pure_sepConj_elim_left fun ⟨_, hx0'⟩ => ?_
    rw [hx0']
    exact pure_sepConj_intro_left (allzeropGroupResult_zero_or_one _) Entails.rfl

/-- Granularity-parameterized `MallocngHeapAt vg` contract for `__malloc_allzerop(ptr)`. -/
theorem malloc_allzerop_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact malloc_allzerop_p_sym_ok_at hpl hplExt hcode hsc_ro ptr req physAvail slotsAvail

/-- `.gib64` `@[fn_spec "__malloc_allzerop"]` contract for `malloc_allzeropAtom`. -/
@[fn_spec "__malloc_allzerop"]
theorem malloc_allzerop_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail) := by
  simpa only [MallocngHeapAt_gib64] using
    malloc_allzerop_sym_ok_at (vg := .gib64) hpl hplExt hcode hsc_ro ptr req physAvail slotsAvail

end VerifiedLibraries.Mallocng

end
