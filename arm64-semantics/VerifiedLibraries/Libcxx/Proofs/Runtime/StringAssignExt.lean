/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Sep.Tactics
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::basic_string<char>::__assign_external(const char*, size_t)` Proof

ProofLib V4 (0 TCB) machine-code `AbiCallOk` proofs for `string_std_1_basic_string_assign_externalAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm`,
73 insns):
- Fast path (`newBs.length ≤ oldCap` in SSO or Long): copies `newBs` in place via `memmove`,
  updates length and NUL terminator, returns `this` with zero heap allocation.
- Slow growth path (`oldCap < newBs.length`): allocates `newCap = alignAllocSize (max newLen (2 * oldCap))`
  via `_Znwm`, copies `newBs` via `memcpy`, writes NUL terminator, frees any previous Long buffer
  via `_ZdlPvm`, installs the new Long header, and returns `this`.
-/

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp

/-! ## 1. Public Budget Guard -/

/-- Allocation budget guard for `basic_string<char>::__assign_external(const char*, size_t)`:
    whenever `newLen > 22` (the only case that can take the heap-growth path), every candidate
    allocation capacity `c ≤ Pure.alignAllocSize (2 * newLen)` fits within `MAX_MALLOC_REQ`
    and the available physical-memory and slot budgets. -/
@[expose] def libcxxStringAssignExtGuard (newLen physAvail slotsAvail : Nat) : Prop :=
  22 < newLen →
    ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newLen) →
      c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail

/-- Any SSO-length string (`newLen ≤ 22`) satisfies `libcxxStringAssignExtGuard` vacuously
    because both SSO (`cap = 22`) and Long (`cap - 1 ≥ 23`) take the zero-allocation fast path. -/
theorem libcxxStringAssignExtGuard_of_sso {newLen physAvail slotsAvail : Nat}
    (hle : newLen ≤ 22) :
    libcxxStringAssignExtGuard newLen physAvail slotsAvail := by
  intro hgt; omega

/-! ## 2. Public `AbiCallOk` Theorems (ProofLib V4) -/

/-- `NoTpidr` V4 lowering for `string_std_1_basic_string_assign_externalAtom` requiring only
    `veneerAt = none` on live call sites (`0x94`, `0xa8`, `0xbc`, `0xe4`), ignoring dead
    throw site `0x120` via `AtomLiveVeneersLoaded`. -/
private theorem stringAssignExt_lower_l2_noVeneers
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hNew : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv) spec)))
    (hMemcpy : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 2 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)))
    (hDel : ∀ (spec : V4CallSpec SepProp), envCtx.calls 2 3 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv) spec)))
    (hMemmove : ∀ (spec : V4CallSpec SepProp), envCtx.calls 3 2 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id) ctx envCtx stringAssignExt_cc
      (80 + Nat.max newStack deleteStack) .sysv stringAssignExt_l1 := by
  have hVenEmp : emp ⊢ AtomLiveVeneersLoaded string_std_1_basic_string_assign_externalAtom
      stringAssignExt_hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hOffs : r.offset = 0x94 ∨ r.offset = 0xa8 ∨ r.offset = 0xbc ∨ r.offset = 0xe4 ∨ r.offset = 0x120 := by
        have hall : string_std_1_basic_string_assign_externalAtom.relocs.all
            (fun r => r.offset == 0x94 || r.offset == 0xa8 || r.offset == 0xbc ||
              r.offset == 0xe4 || r.offset == 0x120) = true := by decide
        have := List.all_eq_true.mp hall r hr
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using this
      rcases hOffs with h94 | ha8 | hbc | he4 | h120
      · rw [h94]; exact hven_new
      · rw [ha8]; exact hven_memcpy
      · rw [hbc]; exact hven_del
      · rw [he4]; exact hven_memmove
      · rw [h120] at hLive
        have hDead : ¬ isLiveAtomOffset stringAssignExt_hints 0x120 := by
          unfold isLiveAtomOffset
          decide
        exact (hDead hLive).elim
  have hVen : ctx ⊢ AtomLiveVeneersLoaded string_std_1_basic_string_assign_externalAtom
      stringAssignExt_hints pl :=
    Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
      (Entails.trans (sepConj_mono_left ctx hVenEmp) (sepConj_elim_left _ _))
  have hChk : checkArm64Atom string_std_1_basic_string_assign_externalAtom
      stringAssignExt_ccTable stringAssignExt_hints stringAssignExt_l1 = true :=
    ((Bool.and_eq_true _ _).mp stringAssignExt_atom_no_tpidr_ok).1
  exact (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      string_std_1_basic_string_assign_externalAtom pl ctx stringAssignExt_ccTable stringAssignExt_cc
      stringAssignExt_hints stringAssignExt_l1 envCtx (Nat.max newStack deleteStack)
      (fun d => match d.sym with | 0 => newStack | 1 => 0 | 2 => deleteStack | 3 => 0 | _ => 0)
      rfl (fun _ h => h) (by decide) hCode hVen hChk
      (by
        intro d hd
        simp only [stringAssignExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact Nat.le_max_left newStack deleteStack
        · exact Nat.zero_le _
        · exact Nat.le_max_right newStack deleteStack
        · exact Nat.zero_le _)
      (by
        intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [stringAssignExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · cases hCc
          change callConvToCallSig? lcxxCc1_1 newStack .sysv = some sig at hSig
          rw [callConvToCallSig?_lcxxCc1_1] at hSig; cases hSig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hNew spec hCall⟩
        · cases hCc
          change callConvToCallSig? lcxxCc3_1 0 .sysv = some sig at hSig
          rw [callConvToCallSig?_lcxxCc3_1] at hSig; cases hSig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemcpy spec hCall⟩
        · cases hCc
          change callConvToCallSig? lcxxCc2_0 deleteStack .sysv = some sig at hSig
          rw [callConvToCallSig?_lcxxCc2_0] at hSig; cases hSig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hDel spec hCall⟩
        · cases hCc
          change callConvToCallSig? lcxxCc3_1 0 .sysv = some sig at hSig
          rw [callConvToCallSig?_lcxxCc3_1] at hSig; cases hSig
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemmove spec hCall⟩)).forget

/-- Full fast + growth `AbiCallOk` proof for `string_std_1_basic_string_assign_externalAtom`
    (`basic_string<char>::__assign_external(const char*, size_t)`, 73 insns),
    composing directly with `CxxAbi` `_Znwm` / `_ZdlPvm` and `MuslRust` `memcpy` / `memmove`. -/
theorem libcxx_string_assign_external_ptr_len_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignExternalPtrLenSpec
        (heap physAvail slotsAvail)
        (∃ₛ phys' slots', heap phys' slots')
        block dq oldBs newBs
        (80 + Nat.max newStack deleteStack)) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cxxNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = memcpyBupdV4Spec dq newBs) ∨
        (sym = 2 ∧ cc = 3 ∧ ∃ ptr cap physAfter slotsAfter,
          spec = freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter) ∨
        (sym = 3 ∧ cc = 2 ∧ spec = memcpyBupdV4Spec dq newBs)
      callsInd := fun _ _ _ => False }
  have hLower := stringAssignExt_lower_l2_noVeneers pl ctx envCtx newStack deleteStack
    hcode hven_new hven_memcpy hven_del hven_memmove
    (fun _ hCall => by
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact fnSpecAt_cxxNewV4 heap block physAvail slotsAvail newStack hnew
      · cases h
      · cases h
      · cases h)
    (fun _ hCall => by
      rcases hCall with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · cases h
      · exact fnSpecAt_memcpyBupdV4 dq newBs hmemcpy
      · cases h
      · cases h)
    (fun _ hCall => by
      rcases hCall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, ptr, cap, physAfter, slotsAfter, rfl⟩ | ⟨h, _, _⟩
      · cases h
      · cases h
      · exact fnSpecAt_freeBlockBupdV4 heap block ptr cap physAfter slotsAfter deleteStack
          (hdel ptr cap physAfter slotsAfter)
      · cases h)
    (fun _ hCall => by
      rcases hCall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      · cases h
      · exact fnSpecAt_memcpyBupdV4 dq newBs hmemmove)
  let v4MatSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun
        | [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 len] =>
            ⌜len = BitVec.ofNat 64 newBs.length⌝ ∗
            LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 strPtr, .int .w64 srcPtr, _], [.int .w64 rv] =>
            ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
            (∃ₛ phys' slots', heap phys' slots')
        | _, _ => ⌜False⌝ }
  have hMatOk : AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id) ctx
      { stackNeed := 80 + Nat.max newStack deleteStack
        pre := fun rb =>
          ⌜rb.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
          LibcxxStringMatAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq newBs ∗ heap physAvail slotsAvail
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq newBs ∗
          (∃ₛ phys' slots', heap phys' slots') } := by
    refine abiCallOk_of_v4_noTpidr (v4Spec := v4MatSpec) (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower fun args ab => ?_
    cases args with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons v0 r0 =>
      cases v0 with
      | int w0 strPtr =>
        cases w0 with
        | w64 =>
          cases r0 with
          | nil => exact pure_sepConj_elim_left False.elim
          | cons v1 r1 =>
            cases v1 with
            | int w1 srcPtr =>
              cases w1 with
              | w64 =>
                cases r1 with
                | nil => exact pure_sepConj_elim_left False.elim
                | cons v2 r2 =>
                  cases v2 with
                  | int w2 len =>
                    cases w2 with
                    | w64 =>
                      cases r2 with
                      | cons _ _ => exact pure_sepConj_elim_left False.elim
                      | nil =>
                        dsimp only [v4MatSpec]
                        refine Entails.trans (Q := ⌜len = BitVec.ofNat 64 newBs.length⌝ ∗
                            (LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗
                              heap physAvail slotsAvail ∗ allocaRes stringAssignExt_l1.allocas ab))
                          (by sep_perm) (pure_sepConj_elim_left fun hlen => ?_)
                        subst hlen
                        have hAllocEmp : allocaRes stringAssignExt_l1.allocas ab = emp := rfl
                        have hWp := stringAssignExt_wp (onExit := fun out _ => onExit out)
                          (envCtx := envCtx) (tp := 0#64) (ab := ab)
                          heap block dq oldBs newBs physAvail slotsAvail strPtr srcPtr hguard
                          (Or.inl ⟨rfl, rfl, rfl⟩)
                          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                          (fun ptr cap physAfter slotsAfter =>
                            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩)))
                          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
                        refine Entails.trans (by rw [hAllocEmp]; sep_perm) (Entails.trans hWp
                          (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 }
                            stringAssignExt_l1 ab ?_ (fun _ => pure_elim False.elim)
                            (fun _ _ h => h) _))
                        intro rets
                        refine bupd_mono ?_
                        refine pure_sepConj_elim_left fun hrets => ?_
                        subst hrets
                        dsimp only [v4MatSpec]
                        rw [hAllocEmp]
                        exact Entails.trans (pure_sepConj_intro_left (rfl : strPtr = strPtr) (Entails.refl _)) (by sep_perm)
                    | _ => exact pure_sepConj_elim_left False.elim
                  | _ => exact pure_sepConj_elim_left False.elim
              | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
  -- Materialize SSO slack bytes once at the `Reaches` boundary via `Reaches.materialize_uninit`
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [libcxxStringAssignExternalPtrLenSpec]
  have hAtEq : LibcxxStringAt block rb0.x0 oldBs =
      (LibcxxStringSsoAt rb0.x0 oldBs ∨ₛ
       (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr)) := rfl
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb0.x0 oldBs ∨ₛ
      (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr)) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
       ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail))
    (by rw [← hAtEq]; sep_perm) ?_
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · unfold LibcxxStringSsoAt
    refine Reaches.mono_pre (P' := ⌜oldBs.length ≤ 22⌝ ∗
        (ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
         (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
          ptsTo (rb0.x0 + 1#64) .full oldBs ∗
          ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
          ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)))
      (by sep_perm) ?_
    refine Reaches.pure_left fun hle => ?_
    refine Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length)
      fun slack hslack => ?_
    have hRun := hMatOk rb0 (80 + Nat.max newStack deleteStack) hsp0 (Nat.le_refl _)
    dsimp only at hRun
    refine Reaches.mono_pre ?_ hRun
    have hPackMat : (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (rb0.x0 + 1#64) .full oldBs ∗
        ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack) ⊢
        LibcxxStringMatAt block rb0.x0 oldBs := by
      unfold LibcxxStringMatAt LibcxxStringSsoMatAt
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine Entails.trans ?_ (sepExists_intro _ slack)
      exact pure_sepConj_intro_left ⟨hle, hslack⟩ (Entails.refl _)
    refine Entails.trans (Q := (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (rb0.x0 + 1#64) .full oldBs ∗
        ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
         ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail))
      (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ hPackMat) (by sep_perm)
  · have hRun := hMatOk rb0 (80 + Nat.max newStack deleteStack) hsp0 (Nat.le_refl _)
    dsimp only at hRun
    refine Reaches.mono_pre ?_ hRun
    have hPackLong : (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
        LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr) ⊢ LibcxxStringMatAt block rb0.x0 oldBs := by
      unfold LibcxxStringMatAt
      exact sepOr_intro_right _ _
    exact Entails.trans (sepConj_mono_left _ hPackLong) (by sep_perm)

/-- Full fast + growth `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm"]
theorem libcxx_string_assign_external_ptr_len_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec
        (heap physAvail slotsAvail)
        (∃ₛ phys' slots', heap phys' slots')
        block dq oldBs newBs
        (80 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_assign_external_ptr_len_atom_ok
    heap block dq oldBs newBs physAvail slotsAvail newStack deleteStack
    hguard hcode hven_new hven_memcpy hven_del hven_memmove hnew hmemcpy hmemmove hdel

end VerifiedLibraries.Libcxx

end
