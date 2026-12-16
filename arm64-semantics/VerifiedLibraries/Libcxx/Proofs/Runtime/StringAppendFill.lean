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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Sep.Tactics
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.Libcxx.Generated.StringAppendFillDecomp
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.StringAppendFillWp

/-!
# LLVM `libc++` `std::__1::basic_string<char>::append(size_t count, char c)` Proof

Machine-code `AbiCallOk` proof over abstract `pl : LinkPlacement` for
`std_1_basic_string_appendAtom` (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc`,
87 insns), proved end-to-end via ProofLib V4 (`StringAppendFillDecomp` + `StringAppendFillWp` +
`arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers` + `abiCallOk_of_v4_noTpidr`), covering
all paths:
- `count = 0` immediate no-op return (`this`);
- SSO in-place fill (`bs.length + count ≤ 22`) via `memset`;
- Long in-place fill (`bs.length + count < cap`) via `memset`;
- SSO-to-Long growth (`_Znwm` → conditional `memmove` → Long header → `memset`);
- Long-to-Long growth (`_Znwm` → conditional `memmove` → `_ZdlPvm` → Long header → `memset`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Growth Budget Guard & Return-Value Specification -/

/-- Sufficient heap-budget guard for `std::__1::basic_string<char>::append(count, c)` that works
    uniformly across SSO and Long strings without exposing internal capacity `cap`:
    - `count = 0` or `bsLen + count ≤ 22` never allocates;
    - otherwise, any grown capacity `c ≤ alignAllocSize (2 * (bsLen + count))` (covering both
      `bsLen + count` and doubled Long capacity `2 * (cap - 1) < 2 * (bsLen + count)`) fits within
      `MAX_MALLOC_REQ` and the available physical-memory and VA-slot budgets. -/
@[expose] def libcxxStringAppendFillGuard (bsLen physAvail slotsAvail : Nat)
    (count : Nat) : Prop :=
  count = 0 ∨
  bsLen + count ≤ 22 ∨
  (Pure.alignAllocSize (2 * (bsLen + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
   ∀ c, c ≤ Pure.alignAllocSize (2 * (bsLen + count)) →
     Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
     Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)

/-- Stronger AAPCS64 contract for `std::__1::basic_string<char>::append(size_t count, char c)`
    that also records the returned `this` pointer (`rb'.x0 = rb.x0`). -/
@[expose] def libcxxStringAppendFillRetSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜countGuard rb.x1.toNat⌝ ∗ LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ List.replicate rb.x1.toNat (rb.x2.truncate 8)) ∗
    heapPost

#derive_abi_frames libcxxStringAppendFillRetSpec

/-! ## 2. Internal Live-Veneer & SSO Slack Materialization Helpers -/

private abbrev appendFillDeadSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev"

private theorem appendFill_relocs_eq :
    std_1_basic_string_appendAtom.relocs = [
      { offset := 0xb4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0xe4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0x118, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x158, kind := .call26, target := .sym appendFillDeadSym true, addend := 0 }
    ] := by decide

private theorem appendFill_dead_off_not_live :
    ¬ ProofLib.Arm64.V4.isLiveAtomOffset
        Generated.StringAppendFillDecomp.stringAppendFill_hints 0x158 := by
  rintro ⟨b, hb, hdead, hlo, hhi⟩
  dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_hints] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all

private theorem atomLiveVeneersLoaded_appendFill {ctx : SepProp} (pl : LinkPlacement)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none) :
    ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded std_1_basic_string_appendAtom
      Generated.StringAppendFillDecomp.stringAppendFill_hints pl := by
  have hEmp : emp ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded std_1_basic_string_appendAtom
      Generated.StringAppendFillDecomp.stringAppendFill_hints pl :=
    ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => by
      rw [appendFill_relocs_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact hven_new
      · exact hven_memmove
      · exact hven_del
      · exact hven_memset
      · exact absurd hlive appendFill_dead_off_not_live
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem reaches_materialize_libcxxStringAt {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc (LibcxxStringMatAt block strPtr bs ∗ R) Q) :
    Reaches onExit pc (LibcxxStringAt block strPtr bs ∗ R) Q := by
  dsimp only [LibcxxStringAt]
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt strPtr bs ∗ R) ∨ₛ
      ((∃ₛ cap dataPtr, LibcxxStringLongAt block strPtr bs cap dataPtr) ∗ R))
    (by rw [← sepOr_sepConj_left]; exact Entails.refl _) (Reaches.or_left ?_ ?_)
  · dsimp only [LibcxxStringSsoAt]
    refine Reaches.mono_pre (P' := ⌜bs.length ≤ 22⌝ ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗ R))
      (by sep_perm) (Reaches.pure_left fun hlen => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    refine Reaches.mono_pre ?_ h
    refine Entails.trans (Q := (∃ₛ s : List (BitVec 8), LibcxxStringSsoMatAt strPtr bs s) ∗ R) ?_
      (sepConj_mono (sepOr_intro_left _ _) (Entails.refl R))
    refine Entails.trans ?_
      (sepConj_mono (sepExists_intro (fun s => LibcxxStringSsoMatAt strPtr bs s) slack) (Entails.refl R))
    dsimp only [LibcxxStringSsoMatAt]
    sep_frame
  · exact Reaches.mono_pre (sepConj_mono (sepOr_intro_right _ _) (Entails.refl R)) h

/-! ## 3. Main `AbiCallOk` Proofs (End-to-End via ProofLib V4) -/

/-- Full `AbiCallOk` proof for `std_1_basic_string_appendAtom`
    (`std::__1::basic_string<char>::append(size_t count, char c)`, 87 insns),
    recording the returned `this` pointer (`rb'.x0 = rb.x0`), proved end-to-end via ProofLib V4. -/
theorem libcxx_string_append_fill_ret_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (libcxxStringAppendFillRetSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧ spec = cxxNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ ccId = 2 ∧ spec = memcpyBupdV4Spec .full bs) ∨
        (sym = 2 ∧ ccId = 3 ∧ ∃ ptr cap physAfter slotsAfter,
          spec = freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter) ∨
        (sym = 3 ∧ ccId = 2 ∧ spec = memsetBupdV4Spec)
      callsInd := fun _ _ _ => False }
  let calleeStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat := fun d =>
    match d.sym with
    | 0 => newStack
    | 2 => deleteStack
    | _ => 0
  have hLowerWith :=
    ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit std_1_basic_string_appendAtom pl ctx
      Generated.StringAppendFillDecomp.stringAppendFill_ccTable
      Generated.StringAppendFillDecomp.stringAppendFill_cc
      Generated.StringAppendFillDecomp.stringAppendFill_hints
      Generated.StringAppendFillDecomp.stringAppendFill_l1
      envCtx (Nat.max newStack deleteStack) calleeStack
      rfl (fun _ h => h) (by decide)
      hcode
      (atomLiveVeneersLoaded_appendFill pl hven_new hven_memmove hven_del hven_memset)
      (Bool.and_eq_true _ _ |>.mp Generated.StringAppendFillDecomp.stringAppendFill_atom_no_tpidr_ok).1
      (fun d hd => by
        dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_hints] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact Nat.le_max_left newStack deleteStack
        · exact Nat.zero_le _
        · exact Nat.le_max_right newStack deleteStack
        · exact Nat.zero_le _)
      (fun desc calleeCc sig spec hmem hccLk hSig hCall => by
        dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_hints] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · -- sym = 0: `_Znwm`, ccId = 1
          have hCc : calleeCc = lcxxCc1_1 := by
            dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_ccTable,
              Generated.StringAppendFillDecomp.stringAppendFill_ccEntries,
              ProofLib.V4.CallConvTable.lookup, List.lookup] at hccLk
            exact (Option.some.inj hccLk).symm
          subst hCc
          rw [callConvToCallSig?_lcxxCc1_1] at hSig
          cases hSig
          rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, calleeStack]
            rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact ⟨rfl, fnSpecAt_cxxNewV4 heap block physAvail slotsAvail newStack hnew⟩
          all_goals cases h0
        · -- sym = 1: `memmove`, ccId = 2
          have hCc : calleeCc = lcxxCc3_1 := by
            dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_ccTable,
              Generated.StringAppendFillDecomp.stringAppendFill_ccEntries,
              ProofLib.V4.CallConvTable.lookup, List.lookup] at hccLk
            exact (Option.some.inj hccLk).symm
          subst hCc
          rw [callConvToCallSig?_lcxxCc3_1] at hSig
          cases hSig
          rcases hCall with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · cases h0
          · dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, calleeStack]
            rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact ⟨rfl, fnSpecAt_memcpyBupdV4 .full bs hmemmove⟩
          all_goals cases h0
        · -- sym = 2: `_ZdlPvm`, ccId = 3
          have hCc : calleeCc = lcxxCc2_0 := by
            dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_ccTable,
              Generated.StringAppendFillDecomp.stringAppendFill_ccEntries,
              ProofLib.V4.CallConvTable.lookup, List.lookup] at hccLk
            exact (Option.some.inj hccLk).symm
          subst hCc
          rw [callConvToCallSig?_lcxxCc2_0] at hSig
          cases hSig
          rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, ptr, cap, physAfter, slotsAfter, rfl⟩ | ⟨h0, _⟩
          · cases h0
          · cases h0
          · dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, calleeStack]
            rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact ⟨rfl, fnSpecAt_freeBlockBupdV4 heap block ptr cap physAfter slotsAfter deleteStack
              (hdel ptr cap physAfter slotsAfter)⟩
          · cases h0
        · -- sym = 3: `memset`, ccId = 2
          have hCc : calleeCc = lcxxCc3_1 := by
            dsimp only [Generated.StringAppendFillDecomp.stringAppendFill_ccTable,
              Generated.StringAppendFillDecomp.stringAppendFill_ccEntries,
              ProofLib.V4.CallConvTable.lookup, List.lookup] at hccLk
            exact (Option.some.inj hccLk).symm
          subst hCc
          rw [callConvToCallSig?_lcxxCc3_1] at hSig
          cases hSig
          rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, calleeStack]
            rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact ⟨rfl, fnSpecAt_memsetBupdV4 hmemset⟩)
  have hLower := hLowerWith.forget
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun
        | [.int .w64 strPtr, .int .w64 countBv, .int .w64 _cBv] =>
            ⌜libcxxStringAppendFillGuard bs.length physAvail slotsAvail countBv.toNat⌝ ∗
            LibcxxStringMatAt block strPtr bs ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv], [.int .w64 rv] =>
            ⌜rv = strPtr⌝ ∗
            LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
            (∃ₛ phys' slots', heap phys' slots')
        | _, _ => ⌜False⌝ }
  let matAbiSpec : AbiSpec :=
    { stackNeed := 96 + Nat.max newStack deleteStack
      pre := fun rb =>
        ⌜libcxxStringAppendFillGuard bs.length physAvail slotsAvail rb.x1.toNat⌝ ∗
        LibcxxStringMatAt block rb.x0 bs ∗ heap physAvail slotsAvail
      post := fun rb rb' =>
        ⌜rb'.x0 = rb.x0⌝ ∗
        LibcxxStringAt block rb.x0 (bs ++ List.replicate rb.x1.toNat (rb.x2.truncate 8)) ∗
        (∃ₛ phys' slots', heap phys' slots') }
  have hMat : AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx matAbiSpec := by
    refine abiCallOk_of_v4_noTpidr (cc := Generated.StringAppendFillDecomp.stringAppendFill_cc)
      (v4Spec := v4Spec) (Nat.le_refl _)
      (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _)
      hLower ?_
    intro args ab
    by_cases hArgs : ∃ strPtr countBv cBv : BitVec 64,
        args = [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv]
    · rcases hArgs with ⟨strPtr, countBv, cBv, rfl⟩
      have hAl : ProofLib.Arm64.V4.allocaRes
          Generated.StringAppendFillDecomp.stringAppendFill_l1.allocas ab = emp := rfl
      rw [hAl, sepConj_emp]
      dsimp only [v4Spec]
      refine pure_sepConj_elim_left fun hguard => ?_
      have hWp := stringAppendFill_wp (onExit := fun out _ => onExit out)
        (envCtx := envCtx) (tp := 0#64) (ab := ab)
        heap block bs physAvail slotsAvail strPtr countBv cBv hguard
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun ptr cap physAfter slotsAfter =>
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩)))
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
      refine Entails.trans hWp
        (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx
          { tlsBase := 0#64 } Generated.StringAppendFillDecomp.stringAppendFill_l1 ab ?_ ?_ (fun _ _ h => h) _)
      · intro rets
        refine bupd_mono (pure_sepConj_elim_left fun hEq => ?_)
        subst hEq
        rw [emp_sepConj]
        exact pure_sepConj_intro_left rfl (Entails.refl _)
      · intro _
        exact pure_elim False.elim
    · have hPre : v4Spec.pre args = ⌜False⌝ := by
        dsimp only [v4Spec]
        split
        · rename_i strPtr countBv cBv
          exact absurd ⟨strPtr, countBv, cBv, rfl⟩ hArgs
        · rfl
      rw [hPre]
      exact pure_sepConj_elim_left False.elim
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [libcxxStringAppendFillRetSpec]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_materialize_libcxxStringAt
      (block := block) (strPtr := rb0.x0) (bs := bs)
      (R := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
        ⌜libcxxStringAppendFillGuard bs.length physAvail slotsAvail rb0.x1.toNat⌝ ∗
        heap physAvail slotsAvail) ?_)
  exact Reaches.mono_pre (by dsimp only [matAbiSpec]; sep_perm) (hMat rb0 stackCap hsp hcap)

/-- Symbol-addressed `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc`
    recording the returned `this` pointer (`rb'.x0 = rb.x0`). -/
theorem libcxx_string_append_fill_ret_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
      pl.atomAddr std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillRetSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_append_fill_ret_atom_ok heap block bs physAvail slotsAvail newStack
    deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset

/-- Full `AbiCallOk` proof for `std_1_basic_string_appendAtom` directly targeting
    `libcxxStringAppendFillSpec` (plugs directly into `libcxx_string_resize_atom_ok`). -/
theorem libcxx_string_append_fill_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (libcxxStringAppendFillSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) := by
  refine AbiCallOk.conseq
    (spec := libcxxStringAppendFillRetSpec
      (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
      block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
      (96 + Nat.max newStack deleteStack))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
    (libcxx_string_append_fill_ret_atom_ok heap block bs physAvail slotsAvail newStack
      deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset)
  dsimp only [libcxxStringAppendFillRetSpec, libcxxStringAppendFillSpec]
  sep_frame

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::append(size_t count, char c)`
    directly targeting `libcxxStringAppendFillSpec` (plugs directly into
    `libcxx_string_resize_sym_ok`). -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc"]
theorem libcxx_string_append_fill_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
      pl.atomAddr std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_append_fill_atom_ok heap block bs physAvail slotsAvail newStack
    deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset

end VerifiedLibraries.Libcxx

end
