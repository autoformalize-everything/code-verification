/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V4.Upper
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringGrowDecomp
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp
import VerifiedLibraries.Libcxx.Proofs.V4.StringGrowWp

/-!
# LLVM `libc++` `basic_string<char>::__grow_by_and_replace` Proof

Machine-code `AbiCallOk` proof over abstract `pl : LinkPlacement` for
`std::__1::basic_string<char>::__grow_by_and_replace(size_t, size_t, size_t, size_t, size_t, size_t, const char*)`
(`std_1_basic_string_grow_by_and_replaceAtom`, 83 instructions, 6 relocations), verified via
ProofLib V4 (`arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers` + `stringGrow_atom_ok` +
`stringGrow_wp` + `abiCallOk_of_v4_noTpidr`):

- Computes `newCap = growByAndReplaceCap curCap (old_cap + delta_cap)` where `curCap` is read
  from `*this` (`22` in SSO mode, `cap - 1` in Long mode) and rounded up via `Pure.alignAllocSize`.
- Discharges `_Znwm`, both conditional `memmove` calls (prefix `bs.take n_copy` and suffix
  `bs.drop (n_copy + n_del)`), the conditional `memcpy` call (`srcBs`), and the Long-mode
  `_ZdlPvm` call while proving `__throw_length_error` unreachable under `growByAndReplaceGuard`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust

/-! ## 1. Growth Capacity, Budget Bounds, & Capacity-Bounded Predicate -/

/-- Allocation byte capacity chosen by LLVM `22.1.8` `libc++`
    `basic_string<char>::__grow_by_and_replace` given current usable capacity `curCap`
    (`22` in SSO mode, `cap - 1` in Long mode) and requested minimum usable capacity `reqCap`
    (`old_cap + delta_cap`): rounds `max reqCap (2 * curCap) + 1` up via `Pure.alignAllocSize`. -/
@[expose] def growByAndReplaceCap (curCap reqCap : Nat) : Nat :=
  Pure.alignAllocSize (max reqCap (2 * curCap))

theorem growByAndReplaceCap_eq {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    growByAndReplaceCap curCap reqCap = (max reqCap (2 * curCap) / 8 + 1) * 8 := by
  unfold growByAndReplaceCap Pure.alignAllocSize Pure.alignUp8
  have hge : 44 ≤ max reqCap (2 * curCap) := by omega
  have hne : (max reqCap (2 * curCap) + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right hne]
  omega

theorem growByAndReplaceCap_even (curCap reqCap : Nat) :
    growByAndReplaceCap curCap reqCap % 2 = 0 :=
  Pure.alignAllocSize_even _

theorem growByAndReplaceCap_ge_48 {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    48 ≤ growByAndReplaceCap curCap reqCap := by
  rw [growByAndReplaceCap_eq hcur]
  omega

theorem growByAndReplaceCap_gt_req (curCap reqCap : Nat) :
    reqCap < growByAndReplaceCap curCap reqCap := by
  have h := Pure.alignAllocSize_ge (max reqCap (2 * curCap))
  unfold growByAndReplaceCap
  omega

theorem growByAndReplaceCap_le_double {curCap reqCap : Nat} (hcur : curCap ≤ reqCap) :
    growByAndReplaceCap curCap reqCap ≤ Pure.alignAllocSize (2 * reqCap) := by
  unfold growByAndReplaceCap Pure.alignAllocSize Pure.alignUp8
  have hle : max reqCap (2 * curCap) ≤ 2 * reqCap := by omega
  split <;> split <;> omega

/-- Worst-case physical-memory budget consumed by `__grow_by_and_replace` for any string
    whose current usable capacity satisfies `curCap ≤ req`: upper-bounds
    `Mallocng.Pure.mallocPhysCost c` over all `req < c ≤ Pure.alignAllocSize (2 * req)`,
    accounting for the drop in `mallocPhysCost` at `MMAP_THRESHOLD`. -/
@[expose] def growByAndReplaceMaxPhysCost (req : Nat) : Nat :=
  let maxNewCap := Pure.alignAllocSize (2 * req)
  if Mallocng.Pure.MMAP_THRESHOLD ≤ req then
    Mallocng.Pure.mallocPhysCost maxNewCap
  else
    max (min 1081344 (131072 + 48 * maxNewCap)) (Mallocng.Pure.mallocPhysCost maxNewCap)

/-- Worst-case VA-slot budget consumed by `__grow_by_and_replace` for any string whose
    current usable capacity satisfies `curCap ≤ req`: `12` when `req ≥ MMAP_THRESHOLD`
    (guaranteed individual `mmap`), `32` otherwise. -/
@[expose] def growByAndReplaceMaxSlotsCost (req : Nat) : Nat :=
  if Mallocng.Pure.MMAP_THRESHOLD ≤ req then 12 else 32

/-- Allocation budget guard for `__grow_by_and_replace` given available physical bytes
    `physAvail`, available VA slots `slotsAvail`, and requested minimum usable capacity `req`
    (`rb.x1.toNat + rb.x2.toNat`, with current usable capacity `≤ req`). -/
@[expose] def growByAndReplaceGuard (physAvail slotsAvail req : Nat) : Prop :=
  Pure.alignAllocSize (2 * req) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  growByAndReplaceMaxPhysCost req ≤ physAvail ∧
  growByAndReplaceMaxSlotsCost req ≤ slotsAvail

theorem mallocPhysCost_le_growByAndReplaceMaxPhysCost {req c : Nat}
    (hgt : req < c) (hle : c ≤ Pure.alignAllocSize (2 * req)) :
    Mallocng.Pure.mallocPhysCost c ≤ growByAndReplaceMaxPhysCost req := by
  unfold growByAndReplaceMaxPhysCost Mallocng.Pure.mallocPhysCost
  have hpage : ∀ a b : Nat, a ≤ b → Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
    intro a b hab
    unfold Arm64.Process.pageAlignUp Obj.pageSize
    omega
  by_cases hreq : Mallocng.Pure.MMAP_THRESHOLD ≤ req
  · rw [ite_eq_left hreq]
    have hc : ¬ c < Mallocng.Pure.MMAP_THRESHOLD := by omega
    have hm : ¬ Pure.alignAllocSize (2 * req) < Mallocng.Pure.MMAP_THRESHOLD := by omega
    rw [ite_eq_right hc, ite_eq_right hm]
    have hp := hpage (c + 20) (Pure.alignAllocSize (2 * req) + 20) (by omega)
    omega
  · rw [ite_eq_right hreq]
    by_cases hc : c < Mallocng.Pure.MMAP_THRESHOLD
    · rw [ite_eq_left hc]
      have h1 : min 1081344 (131072 + 48 * c) ≤
          min 1081344 (131072 + 48 * Pure.alignAllocSize (2 * req)) := by omega
      exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · rw [ite_eq_right hc]
      have hm : ¬ Pure.alignAllocSize (2 * req) < Mallocng.Pure.MMAP_THRESHOLD := by omega
      rw [ite_eq_right hm]
      have hp := hpage (c + 20) (Pure.alignAllocSize (2 * req) + 20) (by omega)
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem mallocSlotsCost_le_growByAndReplaceMaxSlotsCost {req c : Nat} (hgt : req < c) :
    Mallocng.Pure.mallocSlotsCost c ≤ growByAndReplaceMaxSlotsCost req := by
  unfold growByAndReplaceMaxSlotsCost Mallocng.Pure.mallocSlotsCost
  by_cases hreq : Mallocng.Pure.MMAP_THRESHOLD ≤ req
  · rw [ite_eq_left hreq, ite_eq_right (by omega)]
    exact Nat.le_refl _
  · rw [ite_eq_right hreq]
    split <;> omega

/-- Owning LLVM `libc++` `std::string` at `strPtr` whose current usable capacity (`22` in SSO
    mode, `cap - 1` in Long mode) is at most `capBound`.
    Required by `__grow_by_and_replace`, which reads `this->capacity()` from `*this` and allocates
    `alignAllocSize (max (old_cap + delta_cap) (2 * this->capacity()))`. -/
@[expose] def LibcxxStringCapLeAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) : SepProp :=
  LibcxxStringSsoAt strPtr bs ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜cap - 1 ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

theorem libcxxStringCapLeAt_of_sso (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringCapLeAt block strPtr bs capBound :=
  sepOr_intro_left _ _

theorem libcxxStringCapLeAt_of_long (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) {cap capBound : Nat} (dataPtr : BitVec 64)
    (hle : cap - 1 ≤ capBound) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢
      LibcxxStringCapLeAt block strPtr bs capBound := by
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ dataPtr)
  exact pure_sepConj_intro_left hle Entails.rfl

theorem libcxxStringCapLeAt_to_stringAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) :
    LibcxxStringCapLeAt block strPtr bs capBound ⊢ LibcxxStringAt block strPtr bs := by
  refine sepOr_elim (sepOr_intro_left _ _) ?_
  refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun _ => ?_
  exact libcxxStringAt_of_long block strPtr bs cap dataPtr

theorem libcxxStringCapLeAt_mono (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) {b1 b2 : Nat} (hle : b1 ≤ b2) :
    LibcxxStringCapLeAt block strPtr bs b1 ⊢ LibcxxStringCapLeAt block strPtr bs b2 := by
  refine sepOr_elim (sepOr_intro_left _ _) ?_
  refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun h => ?_
  exact libcxxStringCapLeAt_of_long block strPtr bs dataPtr (Nat.le_trans h hle)

/-! ## 2. Public `AbiSpec` Contracts -/

/-- Budgeted AAPCS64 contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(oldCap, deltaCap, oldSz, nCopy, nDel, nAdd, pNew)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc`,
    83 insns). Guarantees the resulting string is Long with `cap' > rb.x1 + rb.x2` and preserves
    the exact worst-case heap budget slack. -/
@[expose] def libcxxStringGrowByAndReplaceBudgetSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max newStack deleteStack
  pre := fun rb =>
    let req := rb.x1.toNat + rb.x2.toNat
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ req ∧
      22 < req ∧
      req < 2 ^ 64 ∧
      growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs req ∗
    ptsTo rb.x7 dq srcBs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let req := rb.x1.toNat + rb.x2.toNat
    let newBs := bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)
    (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
      ⌜req < cap'⌝ ∗ LibcxxStringLongAt block rb.x0 newBs cap' dataPtr') ∗
    ptsTo rb.x7 dq srcBs ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
        slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames libcxxStringGrowByAndReplaceBudgetSpec

/-- Parametric AAPCS64 contract for `__grow_by_and_replace` over caller-chosen `heapPre`/`heapPost`
    and `growGuard : Nat → Prop`, using `LibcxxStringCapLeAt` to bound the existing usable capacity
    by `rb.x1.toNat + rb.x2.toNat` (satisfied automatically at every `basic_string::append` call
    site, where `old_cap = this->capacity() < bs.length + srcBs.length = rb.x1 + rb.x2`). -/
@[expose] def libcxxStringGrowByAndReplaceCappedSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ rb.x1.toNat + rb.x2.toNat ∧
      22 < rb.x1.toNat + rb.x2.toNat ∧
      rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧
      growGuard (rb.x1.toNat + rb.x2.toNat)⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs (rb.x1.toNat + rb.x2.toNat) ∗
    ptsTo rb.x7 dq srcBs ∗
    heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0
      (bs.take rb.x4.toNat ++ srcBs ++ bs.drop (rb.x4.toNat + rb.x5.toNat)) ∗
    ptsTo rb.x7 dq srcBs ∗
    heapPost

#derive_abi_frames libcxxStringGrowByAndReplaceCappedSpec

/-! ## 3. Private V4 Boundary Materialization Helpers -/

private theorem reaches_libcxxStringCapLeAt_materialize
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {capBound : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (LibcxxStringCapLeMatAt block strPtr bs capBound ∗ R) post) :
    Reaches onExit pc (LibcxxStringCapLeAt block strPtr bs capBound ∗ R) post := by
  have hSso : Reaches onExit pc (LibcxxStringSsoAt strPtr bs ∗ R) post := by
    unfold LibcxxStringSsoAt
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜bs.length ≤ 22⌝ ∗
       (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
        ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ R))) ?_
    refine Reaches.pure_left fun hlen => ?_
    refine Reaches.materialize_uninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)
      fun slack hslack => ?_
    refine Reaches.mono_pre ?_ h
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗ R)) ?_
    refine sepConj_mono_left R ?_
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    refine Entails.trans ?_ (sepExists_intro _ slack)
    unfold LibcxxStringSsoMatAt
    exact pure_sepConj_intro_left ⟨hlen, hslack⟩ (Entails.refl _)
  have hLong : ∀ cap dataPtr,
      Reaches onExit pc
        ((⌜cap - 1 ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr) ∗ R) post := by
    intro cap dataPtr
    refine Reaches.mono_pre ?_ h
    refine sepConj_mono_left R ?_
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact sepExists_intro
      (fun dataPtr => ⌜cap - 1 ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr) dataPtr
  unfold LibcxxStringCapLeAt
  rw [sepOr_sepConj_left]
  refine Reaches.or_left hSso ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun dataPtr => hLong cap dataPtr

private theorem abiCallOk_materialize_libcxxStringCapLeAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp} {bs : List (BitVec 8)}
    {capBound : MachineRegs → Nat} {s1 s2 : AbiSpec} {frame : MachineRegs → SepProp}
    (hStack : s2.stackNeed ≤ s1.stackNeed)
    (hPre1 : ∀ rb, s1.pre rb ⊢ LibcxxStringCapLeAt block rb.x0 bs (capBound rb) ∗ frame rb)
    (hPre2 : ∀ rb, (LibcxxStringCapLeMatAt block rb.x0 bs (capBound rb) ∗ frame rb) ⊢ s2.pre rb)
    (hPost : ∀ rb rb', s2.post rb rb' ⊢ s1.post rb rb')
    (h : AbiCallOk onExit entry ctx s2) :
    AbiCallOk onExit entry ctx s1 := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap halign hcap
  refine Reaches.mono_pre (P' := LibcxxStringCapLeAt block rb.x0 bs (capBound rb) ∗
      (frame rb ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre1 rb))))
      (by sep_perm)) ?_
  refine reaches_libcxxStringCapLeAt_materialize ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s2.pre rb)
    (Entails.trans (by sep_perm : _ ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (LibcxxStringCapLeMatAt block rb.x0 bs (capBound rb) ∗ frame rb)))
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre2 rb))))) ?_
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _
    (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (hPost rb rb'))))) ?_
  exact h rb cap halign (Nat.le_trans hStack hcap)

/-! ## 4. Public Atom & `@[fn_spec]` Symbol Theorems -/

/-- Budgeted `AbiCallOk` theorem for `std_1_basic_string_grow_by_and_replaceAtom`
    (`basic_string<char>::__grow_by_and_replace`, 83 insns). -/
theorem libcxx_string_grow_by_and_replace_budget_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧ spec = cxxNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ ccId = 2 ∧ ∃ slice : List (BitVec 8), spec = memcpyBupdV4Spec .full slice) ∨
        (sym = 2 ∧ ccId = 2 ∧ spec = memcpyBupdV4Spec dq srcBs) ∨
        (sym = 3 ∧ ccId = 3 ∧ ∃ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
          spec = freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter)
      callsInd := fun _ _ _ => False }
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 strPtr, .int .w64 oldCapBv, .int .w64 deltaCapBv, .int .w64 oldSzBv,
           .int .w64 nCopyBv, .int .w64 nDelBv, .int .w64 nAddBv, .int .w64 pNew] =>
            let req := oldCapBv.toNat + deltaCapBv.toNat
            ⌜oldSzBv.toNat = bs.length ∧
              nCopyBv.toNat + nDelBv.toNat ≤ bs.length ∧
              nAddBv.toNat = srcBs.length ∧
              bs.length - nDelBv.toNat + srcBs.length ≤ req ∧
              22 < req ∧
              req < 2 ^ 64 ∧
              growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
            LibcxxStringCapLeMatAt block strPtr bs req ∗
            ptsTo pNew dq srcBs ∗
            heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 strPtr, .int .w64 oldCapBv, .int .w64 deltaCapBv, _,
           .int .w64 nCopyBv, .int .w64 nDelBv, _, .int .w64 pNew], [] =>
            let req := oldCapBv.toNat + deltaCapBv.toNat
            let newBs := bs.take nCopyBv.toNat ++ srcBs ++ bs.drop (nCopyBv.toNat + nDelBv.toNat)
            (∃ₛ cap' : Nat, ∃ₛ dataPtr' : BitVec 64,
              ⌜req < cap'⌝ ∗ LibcxxStringLongAt block strPtr newBs cap' dataPtr') ∗
            ptsTo pNew dq srcBs ∗
            (∃ₛ phys' slots' : Nat,
              ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
                slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
              heap phys' slots')
        | _, _ => ⌜False⌝ }
  let matSpec : AbiSpec :=
    { stackNeed := 112 + Nat.max newStack deleteStack
      pre := fun rb =>
        let req := rb.x1.toNat + rb.x2.toNat
        ⌜rb.x3.toNat = bs.length ∧
          rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
          rb.x6.toNat = srcBs.length ∧
          bs.length - rb.x5.toNat + srcBs.length ≤ req ∧
          22 < req ∧
          req < 2 ^ 64 ∧
          growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
        LibcxxStringCapLeMatAt block rb.x0 bs req ∗
        ptsTo rb.x7 dq srcBs ∗
        heap physAvail slotsAvail
      post := (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack).post }
  have hVen : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded
      std_1_basic_string_grow_by_and_replaceAtom
      VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_hints pl := by
    have hRel : std_1_basic_string_grow_by_and_replaceAtom.relocs.all
        (fun r => r.offset == 0xa0 || r.offset == 0xc4 || r.offset == 0xd8 ||
          r.offset == 0xfc || r.offset == 0x118 || r.offset == 0x148) = true := by decide
    have hDead : ¬ ProofLib.Arm64.V4.isLiveAtomOffset
        VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_hints 0x148 := by
      unfold ProofLib.Arm64.V4.isLiveAtomOffset; decide
    refine Entails.trans (affine_elim ctx)
      (ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => ?_)
    have hmem := List.all_eq_true.mp hRel r hr
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with ((((h | h) | h) | h) | h) | h <;> rw [h] at hlive ⊢
    · exact hven_new
    · exact hven_memmove1
    · exact hven_memcpy
    · exact hven_memmove2
    · exact hven_del
    · exact absurd hlive hDead
  let calleeStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat := fun d =>
    match d.sym with
    | 0 => newStack
    | 3 => deleteStack
    | _ => 0
  have hLowerWith :=
    ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit std_1_basic_string_grow_by_and_replaceAtom pl ctx
      VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_ccTable
      VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_cc
      VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_hints
      VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_l1
      envCtx (Nat.max newStack deleteStack) calleeStack
      rfl
      (fun _ h => h)
      (by decide)
      hcode hVen
      VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_atom_ok
      (fun d hd => by
        simp only [VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact Nat.le_max_left _ _
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exact Nat.le_max_right _ _)
      (fun desc calleeCc sig spec hMem hLookup hSig hCall => by
        simp only [VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · have hCc : calleeCc = lcxxCc1_1 := Option.some.inj hLookup.symm
          subst hCc
          have hS : sig = AtomSep.ABI.V2.CallSig.c 1 1 newStack .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_lcxxCc1_1 newStack))
          subst hS
          rcases hCall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using
              fnSpecAt_cxxNewV4 heap block physAvail slotsAvail newStack hnew
          · cases h
          · cases h
          · cases h
        · have hCc : calleeCc = lcxxCc3_1 := Option.some.inj hLookup.symm
          subst hCc
          have hS : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_lcxxCc3_1 0))
          subst hS
          rcases hCall with ⟨h, _⟩ | ⟨_, _, slice, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using
              fnSpecAt_memcpyBupdV4 .full slice (hmemmove slice)
          · cases h
          · cases h
        · have hCc : calleeCc = lcxxCc3_1 := Option.some.inj hLookup.symm
          subst hCc
          have hS : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_lcxxCc3_1 0))
          subst hS
          rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩
          · cases h
          · cases h
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using
              fnSpecAt_memcpyBupdV4 dq srcBs hmemcpy
          · cases h
        · have hCc : calleeCc = lcxxCc2_0 := Option.some.inj hLookup.symm
          subst hCc
          have hS : sig = AtomSep.ABI.V2.CallSig.c 2 0 deleteStack .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_lcxxCc2_0 deleteStack))
          subst hS
          rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ptr, cap, physAfter, slotsAfter, rfl⟩
          · cases h
          · cases h
          · cases h
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using
              fnSpecAt_freeBlockBupdV4 heap block ptr cap physAfter slotsAfter deleteStack
                (hdel ptr cap physAfter slotsAfter))
  have hLower := hLowerWith.forget
  have hMat : AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      matSpec := by
    refine abiCallOk_of_v4_noTpidr
      (cc := VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_cc)
      (fn := VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_l1)
      (v4Spec := v4Spec)
      (Nat.le_refl _) (fun rb => Entails.refl _) (fun rb rb' => Entails.refl _) hLower ?_
    intro args ab
    dsimp only [v4Spec]
    split
    · rename_i strPtr oldCapBv deltaCapBv oldSzBv nCopyBv nDelBv nAddBv pNew
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜oldSzBv.toNat = bs.length ∧
          nCopyBv.toNat + nDelBv.toNat ≤ bs.length ∧
          nAddBv.toNat = srcBs.length ∧
          bs.length - nDelBv.toNat + srcBs.length ≤ oldCapBv.toNat + deltaCapBv.toNat ∧
          22 < oldCapBv.toNat + deltaCapBv.toNat ∧
          oldCapBv.toNat + deltaCapBv.toNat < 2 ^ 64 ∧
          growByAndReplaceGuard physAvail slotsAvail (oldCapBv.toNat + deltaCapBv.toNat)⌝ ∗
         (LibcxxStringCapLeMatAt block strPtr bs (oldCapBv.toNat + deltaCapBv.toNat) ∗
          ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
          ProofLib.Arm64.V4.allocaRes
            VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_l1.allocas ab))) ?_
      refine pure_sepConj_elim_left fun
          ⟨hOldSz, hSlice, hAddSz, hNewSzLeReq, hReqGt22, hReq64, hMaxReq, hPhysAvail, hSlotsAvail⟩ => ?_
      have hWp := stringGrow_wp (envCtx := envCtx) (tp := 0#64) (ab := ab)
        (onExit := fun out _ => onExit out)
        heap block dq bs srcBs physAvail slotsAvail
        (growByAndReplaceMaxPhysCost (oldCapBv.toNat + deltaCapBv.toNat))
        (growByAndReplaceMaxSlotsCost (oldCapBv.toNat + deltaCapBv.toNat))
        strPtr oldCapBv deltaCapBv oldSzBv nCopyBv nDelBv nAddBv pNew
        hOldSz hSlice hAddSz hReqGt22 hReq64 hNewSzLeReq hMaxReq
        (fun _ hgt hle => mallocPhysCost_le_growByAndReplaceMaxPhysCost hgt hle)
        (fun _ hgt => mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hgt)
        hPhysAvail hSlotsAvail
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (fun slice => Or.inr (Or.inl ⟨rfl, rfl, slice, rfl⟩))
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        (fun ptr cap physAfter slotsAfter =>
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩)))
      refine Entails.trans hWp ?_
      refine ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx
        { tlsBase := 0#64 } VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_l1 ab
        ?_ ?_ (fun _ _ h => h) _
      · intro rets
        refine bupd_mono ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜rets = []⌝ ∗
            (ProofLib.Arm64.V4.allocaRes
               VerifiedLibraries.Libcxx.Generated.StringGrowDecomp.stringGrow_l1.allocas ab ∗
             (∃ₛ cap' dataPtr', ⌜oldCapBv.toNat + deltaCapBv.toNat < cap'⌝ ∗
               LibcxxStringLongAt block strPtr
                 (bs.take nCopyBv.toNat ++ srcBs ++ bs.drop (nCopyBv.toNat + nDelBv.toNat))
                 cap' dataPtr') ∗
             ptsTo pNew dq srcBs ∗
             (∃ₛ phys' slots',
               ⌜physAvail - growByAndReplaceMaxPhysCost (oldCapBv.toNat + deltaCapBv.toNat) ≤ phys' ∧
                 slotsAvail - growByAndReplaceMaxSlotsCost (oldCapBv.toNat + deltaCapBv.toNat) ≤ slots'⌝ ∗
               heap phys' slots')))) ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        exact Entails.refl _
      · intro _
        exact pure_elim False.elim
    · exact pure_sepConj_elim_left False.elim
  exact abiCallOk_materialize_libcxxStringCapLeAt
    (block := block) (bs := bs) (s2 := matSpec)
    (capBound := fun rb => rb.x1.toNat + rb.x2.toNat)
    (frame := fun rb =>
      let req := rb.x1.toNat + rb.x2.toNat
      ⌜rb.x3.toNat = bs.length ∧
        rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
        rb.x6.toNat = srcBs.length ∧
        bs.length - rb.x5.toNat + srcBs.length ≤ req ∧
        22 < req ∧
        req < 2 ^ 64 ∧
        growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
      ptsTo rb.x7 dq srcBs ∗
      heap physAvail slotsAvail)
    (Nat.le_refl _)
    (fun rb => by dsimp only [libcxxStringGrowByAndReplaceBudgetSpec]; sep_perm)
    (fun rb => by dsimp only [matSpec]; sep_perm)
    (fun rb rb' => Entails.refl _)
    hMat

/-- Budgeted symbol-level `AbiCallOk` theorem for `__grow_by_and_replace`. -/
theorem libcxx_string_grow_by_and_replace_budget_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx
      (libcxxStringGrowByAndReplaceBudgetSpec heap block dq bs srcBs
        physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ libcxx_string_grow_by_and_replace_budget_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel

/-- Adapter from `libcxxStringGrowByAndReplaceBudgetSpec` to the existential-heap
    `libcxxStringGrowByAndReplaceCappedSpec` contract. -/
theorem libcxx_string_grow_by_and_replace_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      (libcxxStringGrowByAndReplaceCappedSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStack deleteStack)) := by
  have hbud := libcxx_string_grow_by_and_replace_budget_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  have h := hbud rb0 (112 + Nat.max newStack deleteStack) hsp (Nat.le_refl _)
  refine Reaches.conseq Entails.rfl ?_ h
  intro pc'
  refine sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [libcxxStringGrowByAndReplaceBudgetSpec, libcxxStringGrowByAndReplaceCappedSpec]
  refine sepConj_mono ?_ (sepConj_mono Entails.rfl ?_)
  · refine sepExists_elim fun cap' => sepExists_elim fun dataPtr' => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact libcxxStringAt_of_long block rb0.x0 _ cap' dataPtr'
  · refine sepExists_elim fun phys' => sepExists_elim fun slots' => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact Entails.trans (sepExists_intro (heap phys') slots')
      (sepExists_intro (fun p => ∃ₛ s, heap p s) phys')

/-- Registered `@[fn_spec]` contract for
    `std::__1::basic_string<char>::__grow_by_and_replace(size_t, size_t, size_t, size_t, size_t, size_t, const char*)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc"]
theorem libcxx_string_grow_by_and_replace_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none)
    (hven_memmove1 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none)
    (hven_memcpy : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none)
    (hven_memmove2 : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none)
    (hven_del : pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx
      (libcxxStringGrowByAndReplaceCappedSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_grow_by_and_replace_atom_ok
    heap block dq bs srcBs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove1 hven_memcpy hven_memmove2 hven_del
    hnew hmemmove hmemcpy hdel

end VerifiedLibraries.Libcxx

end
