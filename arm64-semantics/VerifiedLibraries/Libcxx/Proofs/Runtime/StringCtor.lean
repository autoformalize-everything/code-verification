/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Sep.Tactics
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Generated.InitCopyCtorExtDecomp
import VerifiedLibraries.Libcxx.Generated.CopyCtorDecomp
import VerifiedLibraries.Libcxx.Generated.CopyCtorAltDecomp
import VerifiedLibraries.Libcxx.Generated.InitPtrLenDecomp
import VerifiedLibraries.Libcxx.Generated.AssignCstrDecomp
import VerifiedLibraries.Libcxx.Generated.AssignExternalDecomp
import VerifiedLibraries.Libcxx.Proofs.V4.StringCtorWp

/-!
# LLVM `libc++` `std::string` Constructors & C-String Assign Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor`)

ProofLib V4 (0 TCB) machine-code `AbiCallOk` proofs for 6 LLVM `22.1.8` `libc++` `string.cpp`
constructor and C-string assignment atoms in `VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`
compiled under `-fno-exceptions`:

1. **`__init_copy_ctor_external(const char*, size_t)`** (`std_1_basic_string_init_copy_ctor_externalAtom`,
   31 insns): initializes `ptsToUninit rb.x0 24` from NUL-terminated `bs ++ [0#8]` in SSO (`≤ 22`)
   or Long (`> 22`, allocating `alignAllocSize bs.length` via `_Znwm`) mode, tail-calling `memmove`.
2. **`basic_string(const basic_string&)`** (`string_std_1_basic_string_basic_string_s46Atom`, 10 insns,
   C2 & C1) and **`basic_string(const basic_string&, const allocator&)`**
   (`string_std_1_basic_string_basic_string_s48Atom`, 10 insns, C2 & C1): inline 24-byte `ldr x8` +
   `ldr q0` copy in SSO mode, tail-calling `__init_copy_ctor_external` in Long mode; proves both
   1-hop contracts and direct `_Znwm` + `memmove` compositions for `LibcxxStringCopyRoAt` and `LibcxxStringAt`.
3. **`__init(const char*, size_t)`** (`string_std_1_basic_string_init_s3Atom`, 35 insns): initializes
   `ptsToUninit rb.x0 24` from `(rb.x1, rb.x2)` in SSO or Long mode via `_Znwm` + `memmove` + NUL.
4. **`assign(const char*)`** (`string_std_1_basic_string_assign_s49Atom`, 1 insn) and
   **`__assign_external(const char*)`** (`std_1_basic_string_assign_externalAtom`, 13 insns):
   tail-call trampoline to `strlen(x1)` + tail-call `__assign_external(const char*, size_t)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.InitCopyCtorExtDecomp
open VerifiedLibraries.Libcxx.Generated.CopyCtorDecomp
open VerifiedLibraries.Libcxx.Generated.CopyCtorAltDecomp
open VerifiedLibraries.Libcxx.Generated.InitPtrLenDecomp
open VerifiedLibraries.Libcxx.Generated.AssignCstrDecomp
open VerifiedLibraries.Libcxx.Generated.AssignExternalDecomp

/-! ## 1. Allocation Cost Helpers, 24-Byte Read-Only View, & Internal V4 Adapters -/

/-- Physical memory budget for initializing a `basic_string<char>` of length `len`:
    `0` in SSO mode (`len ≤ 22`), `mallocPhysCost (alignAllocSize len)` in Long mode. -/
@[expose] def libcxxStringInitPhysCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize len)

/-- Allocator slot budget for initializing a `basic_string<char>` of length `len`:
    `0` in SSO mode (`len ≤ 22`), `mallocSlotsCost (alignAllocSize len)` in Long mode. -/
@[expose] def libcxxStringInitSlotsCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize len)

/-- Full 24-byte fractional / read-only view of a `const std::string&` at `strPtr`, covering the
    SSO slack bytes read by Clang's inline 24-byte `ldr q0` + `ldr x8` copy constructor. -/
@[expose] def LibcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

instance sepNoStop_libcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringCopyRoAt strPtr dq bs) := by
  unfold LibcxxStringCopyRoAt; infer_instance

instance sepPersistent_libcxxStringCopyRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (LibcxxStringCopyRoAt strPtr .discarded bs) := by
  unfold LibcxxStringCopyRoAt; infer_instance

private theorem atomVeneersLoaded_of_single_none {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (hRel : atom.relocs.all (fun r => r.offset == off) = true := by decide)
    (hven : pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      have hEq : r.offset = off := beq_iff_eq.mp (List.all_eq_true.mp hRel r hr)
      rw [hEq]; exact hven
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem atomVeneersLoaded_of_pair_none {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (off1 off2 : Nat)
    (hRel : atom.relocs.all (fun r => r.offset == off1 || r.offset == off2) = true := by decide)
    (hven1 : pl.veneerAt atom.id off1 = none) (hven2 : pl.veneerAt atom.id off2 = none) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      have hOr : r.offset = off1 ∨ r.offset = off2 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hRel r hr
      rcases hOr with h1 | h2
      · rw [h1]; exact hven1
      · rw [h2]; exact hven2
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem atomLiveVeneersLoaded_of_pair_none {ctx : SepProp}
    (atom : CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement) (off1 off2 : Nat)
    (hRel : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == off1 || r.offset == off2
        else true
      else true) = true := by decide)
    (hven1 : pl.veneerAt atom.id off1 = none) (hven2 : pl.veneerAt atom.id off2 = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded atom hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr hKind hLive => by
      have hAll := List.all_eq_true.mp hRel r hr
      have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hKind with h | h <;> simp [h]
      have hl : hints.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
        rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
        exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
      simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
      rcases hAll with h1 | h2
      · rw [h1]; exact hven1
      · rw [h2]; exact hven2
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem fnSpecAt_cxxNewNonOomV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail newStack : Nat)
    (hnew : AbiCallOk onExit entry ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (cxxNewNonOomV4Spec heap block physAvail slotsAvail)) :=
  fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc1_1 newStack) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hnew

private theorem fnSpecAt_memmoveUninitVoidV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 0 0 .sysv) (memmoveUninitVoidV4Spec dq srcBs)) := by
  refine fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc3_0 0) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun rb rb' => ?_) (abiCallOk_memmoveUninit_of_memmove hmemmove)
  change (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
    (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs)
  exact sepConj_mono_right _ (sepConj_elim_left _ _)

/-! ## 2. `basic_string<char>::__init_copy_ctor_external(const char*, size_t)` -/

/-- Exact-mode AAPCS64 contract for `__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`): yields `LibcxxStringSsoAt` when `bs.length ≤ 22` and
    `∃ dataPtr, LibcxxStringLongAt ... (alignAllocSize bs.length) dataPtr` when `22 < bs.length`. -/
@[expose] def libcxxStringInitCopyCtorExternalExactSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 bs
     else ∃ₛ dataPtr : BitVec 64,
       LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitCopyCtorExternalExactSpec

/-- Unified AAPCS64 contract for `__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`), returning `LibcxxStringAt block rb.x0 bs`. -/
@[expose] def libcxxStringInitCopyCtorExternalSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitCopyCtorExternalSpec

/-- Long-mode AAPCS64 specialization of `__init_copy_ctor_external(const char*, size_t)`
    (`22 < bs.length`), returning `∃ dataPtr, LibcxxStringLongAt ... (alignAllocSize bs.length) dataPtr`. -/
@[expose] def libcxxStringInitCopyCtorExternalLongSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜Pure.SSO_MAX_LEN < bs.length ∧ bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (∃ₛ dataPtr : BitVec 64,
      LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
         (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))

#derive_abi_frames libcxxStringInitCopyCtorExternalLongSpec

private def initCopyCtorExtEnvCtx
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = cxxNewNonOomV4Spec heap block physAvail slotsAvail) ∨
    (sym = 1 ∧ cc = 2 ∧ spec = memmoveUninitVoidV4Spec dq (bs ++ [0#8]))
  callsInd := fun _ _ _ => False

private theorem initCopyCtorExt_lower_for {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
      ctx (initCopyCtorExtEnvCtx heap block dq bs physAvail slotsAvail)
      lcxxCc3_0 (newStack + 48) .sysv initCopyCtorExt_l2 := by
  let envCtx := initCopyCtorExtEnvCtx heap block dq bs physAvail slotsAvail
  let f : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then newStack else 0
  have hChk : checkArm64Atom std_1_basic_string_init_copy_ctor_externalAtom
      initCopyCtorExt_ccTable initCopyCtorExt_hints initCopyCtorExt_l1 = true :=
    ((Bool.and_eq_true _ _).mp initCopyCtorExt_atom_no_tpidr_ok).1
  have hNoTls : fnUsesTlsBase initCopyCtorExt_l1 = false := by decide
  have hVen : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_init_copy_ctor_externalAtom
      initCopyCtorExt_hints pl :=
    atomLiveVeneersLoaded_of_pair_none _ initCopyCtorExt_hints pl 0x50 0x74 (by decide) hvenNew hvenMemmove
  have hStackLe : ∀ d ∈ initCopyCtorExt_hints.callees, f d ≤ newStack := by
    intro d hd
    simp only [initCopyCtorExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp [f]
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    std_1_basic_string_init_copy_ctor_externalAtom pl ctx
    initCopyCtorExt_ccTable initCopyCtorExt_cc initCopyCtorExt_hints initCopyCtorExt_l1 envCtx
    newStack f rfl (fun _ h => h) hNoTls hcode hVen hChk hStackLe (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [initCopyCtorExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · cases hCc
        change callConvToCallSig? lcxxCc1_1 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc1_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, f] using
            fnSpecAt_cxxNewNonOomV4 heap block physAvail slotsAvail newStack hnew⟩
        · cases h0
      · cases hCc
        change callConvToCallSig? lcxxCc3_0 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc3_0] at hSig; cases hSig
        rcases hCall with ⟨h1, _, _⟩ | ⟨_, _, rfl⟩
        · cases h1
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, f] using
            fnSpecAt_memmoveUninitVoidV4 hmemmove⟩)
  have hLower2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := initCopyCtorExt_l2)
    (fnLo := initCopyCtorExt_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers initCopyCtorExt_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLower1).forget
  change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    ctx envCtx lcxxCc3_0 (48 + newStack) .sysv initCopyCtorExt_l2 at hLower2
  simpa only [Nat.add_comm] using hLower2

/-- `std_1_basic_string_init_copy_ctor_externalAtom` (31 insns) satisfies the exact-mode contract. -/
theorem libcxx_string_init_copy_ctor_external_exact_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack) :=
  abiCallOk_of_v4_noTpidr (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (initCopyCtorExt_lower_for heap block dq bs physAvail slotsAvail newStack
      hcode hvenNew hvenMemmove hnew hmemmove)
    (initCopyCtorExt_exact_wp (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩))

/-- `std_1_basic_string_init_copy_ctor_externalAtom` (31 insns) unified `LibcxxStringAt` contract. -/
theorem libcxx_string_init_copy_ctor_external_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack) :=
  abiCallOk_of_v4_noTpidr (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (initCopyCtorExt_lower_for heap block dq bs physAvail slotsAvail newStack
      hcode hvenNew hvenMemmove hnew hmemmove)
    (initCopyCtorExt_wp (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩))

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"]
theorem libcxx_string_init_copy_ctor_external_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack) :=
  hsym ▸ libcxx_string_init_copy_ctor_external_atom_ok heap block dq bs physAvail slotsAvail
    newStack hcode hvenNew hvenMemmove hnew hmemmove

/-- Long-mode specialization of `std_1_basic_string_init_copy_ctor_externalAtom` (`22 < bs.length`). -/
theorem libcxx_string_init_copy_ctor_external_long_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalLongSpec heap block dq bs physAvail slotsAvail newStack) :=
  abiCallOk_of_v4_noTpidr (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (initCopyCtorExt_lower_for heap block dq bs physAvail slotsAvail newStack
      hcode hvenNew hvenMemmove hnew hmemmove)
    (initCopyCtorExt_long_wp (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩))

/-! ## 3. Copy Constructors `basic_string(const basic_string&)` & `basic_string(const basic_string&, const allocator&)` -/

/-- Fractional / read-only AAPCS64 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)`, copying from `LibcxxStringCopyRoAt`. -/
@[expose] def libcxxStringCopyCtorRoSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (calleeStack : Nat := 0) :
    AbiSpec where
  stackNeed := calleeStack
  pre := fun rb =>
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ LibcxxStringCopyRoAt rb.x1 dq bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ LibcxxStringCopyRoAt rb.x1 dq bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringCopyCtorRoSpec

/-- Owning AAPCS64 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)`, copying from `LibcxxStringAt`. -/
@[expose] def libcxxStringCopyCtorSpec
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (calleeStack : Nat := 0) : AbiSpec where
  stackNeed := calleeStack
  pre := fun rb =>
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ LibcxxStringAt srcBlock rb.x1 bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringCopyCtorSpec

private def copyCtorEnvCtx
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    sym = 0 ∧ cc = 1 ∧ spec = stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail
  callsInd := fun _ _ _ => False

private theorem fnSpecAt_initCopyCtorExtV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hinit : AbiCallOk onExit entry ctx
      (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 0 (newStack + 48) .sysv)
        (stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail)) :=
  fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc3_0 (newStack + 48)) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hinit

private theorem copyCtor_ro_of_lower {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx
      (copyCtorEnvCtx heap block dq bs physAvail slotsAvail)
      lcxxCc2_0 (newStack + 48) .sysv copyCtor_l2) :
    AbiCallOk onExit entry ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  abiCallOk_of_v4_noTpidr (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (copyCtor_ro_wp ⟨rfl, rfl, rfl⟩)

private theorem copyCtor_owning_of_lower {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp}
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx
      (copyCtorEnvCtx heap dstBlock .full bs physAvail slotsAvail)
      lcxxCc2_0 (newStack + 48) .sysv copyCtor_l2) :
    AbiCallOk onExit entry ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) := by
  -- Build an owning SSO `AbiCallOk` for materialized slack via `copyCtor_sso_wp`
  have hSsoOk : ∀ (slack : List (BitVec 8)), slack.length = 22 - bs.length →
      AbiCallOk onExit entry ctx
        { stackNeed := newStack + 48
          pre := fun rb =>
            ptsToUninit rb.x0 24 ∗ LibcxxStringSsoRoAt rb.x1 .full bs ∗
            ptsTo (rb.x1 + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
            heap physAvail slotsAvail
          post := fun rb _ =>
            LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
            heap (physAvail - libcxxStringInitPhysCost bs.length)
                 (slotsAvail - libcxxStringInitSlotsCost bs.length) } := by
    intro slack hslack
    let ssoSpec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun
          | [.int .w64 dst, .int .w64 src] =>
              ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src .full bs ∗
              ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
              heap physAvail slotsAvail
          | _ => ⌜False⌝
        post := fun args rets =>
          match args, rets with
          | [.int .w64 dst, .int .w64 src], [] =>
              LibcxxStringAt dstBlock dst bs ∗ LibcxxStringAt srcBlock src bs ∗
              heap (physAvail - libcxxStringInitPhysCost bs.length)
                   (slotsAvail - libcxxStringInitSlotsCost bs.length)
          | _, _ => ⌜False⌝ }
    refine abiCallOk_of_v4_noTpidr (v4Spec := ssoSpec) (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower fun args ab => ?_
    cases args with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons v0 r0 =>
      cases v0 with
      | int w0 dst =>
        cases w0 with
        | w64 =>
          cases r0 with
          | nil => exact pure_sepConj_elim_left False.elim
          | cons v1 r1 =>
            cases v1 with
            | int w1 src =>
              cases w1 with
              | w64 =>
                cases r1 with
                | cons _ _ => exact pure_sepConj_elim_left False.elim
                | nil =>
                  dsimp only [ssoSpec]
                  refine Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗
                      (ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src .full bs ∗
                       ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
                       heap physAvail slotsAvail ∗ allocaRes copyCtor_l2.allocas ab)) ?_ ?_
                  · unfold LibcxxStringSsoRoAt
                    refine Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗ _) (by sep_perm) ?_
                    refine pure_sepConj_elim_left fun hle => pure_sepConj_intro_left hle ?_
                    refine Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗ _)
                      (pure_sepConj_intro_left hle (Entails.refl _)) (by sep_perm)
                  · refine pure_sepConj_elim_left fun hle => ?_
                    have hp : libcxxStringInitPhysCost bs.length = 0 := by
                      unfold libcxxStringInitPhysCost Pure.SSO_MAX_LEN; rw [ite_eq_left hle]
                    have hs : libcxxStringInitSlotsCost bs.length = 0 := by
                      unfold libcxxStringInitSlotsCost Pure.SSO_MAX_LEN; rw [ite_eq_left hle]
                    have hWp := copyCtor_sso_wp (onExit := onExit)
                      (envCtx := copyCtorEnvCtx heap dstBlock .full bs physAvail slotsAvail)
                      (tp := 0#64) (dq := .full) (bs := bs) (slack := slack) (dst := dst) (src := src)
                      (F := heap physAvail slotsAvail) ab
                    have hPost : ∀ rets,
                        (|==> (allocaRes copyCtor_l2.allocas ab ∗
                          (⌜rets = []⌝ ∗ LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoRoAt src .full bs ∗
                            ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
                            heap physAvail slotsAvail))) ⊢
                        (|==> (allocaRes copyCtor_l2.allocas ab ∗ ssoSpec.post [.int .w64 dst, .int .w64 src] rets)) := by
                      intro rets
                      refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
                      refine Entails.trans (Q := ⌜rets = []⌝ ∗
                          ((LibcxxStringSsoRoAt src .full bs ∗
                            ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
                           (allocaRes copyCtor_l2.allocas ab ∗ LibcxxStringSsoAt dst bs ∗
                            heap physAvail slotsAvail)))
                        (by sep_perm) (pure_sepConj_elim_left fun hrets => ?_)
                      subst hrets
                      refine Entails.trans (sepConj_mono_left _ (libcxxStringSsoRo_repack_at src bs slack hslack)) ?_
                      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                      dsimp only [ssoSpec]
                      rw [hp, hs, Nat.sub_zero, Nat.sub_zero]
                      refine Entails.trans (Q := allocaRes copyCtor_l2.allocas ab ∗
                          (LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoAt src bs ∗ heap physAvail slotsAvail))
                        (by sep_perm) ?_
                      exact sepConj_mono_right _
                        (sepConj_mono (libcxxStringAt_of_sso dstBlock dst bs)
                          (sepConj_mono_left _ (libcxxStringAt_of_sso srcBlock src bs)))
                    refine Entails.trans (pure_sepConj_intro_left hslack (Entails.refl _)) ?_
                    exact Entails.trans hWp (wpFnTerm_mono arm64V4Arch .erased _ _ copyCtor_l2 ab
                      hPost hPost (fun _ _ h => h) _)
              | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
  -- Combine SSO (with materialized slack) and Long (framing `tail ∗ srcBlock` via `copyCtor_long_wp`)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcxxStringCopyCtorSpec]
  refine Reaches.mono_pre (P' := ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
      (LibcxxStringAt srcBlock rb.x1 bs ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp (newStack + 48) ∗
       ptsToUninit rb.x0 24 ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
  refine Reaches.pure_left fun hGuard => ?_
  have hAtEq : LibcxxStringAt srcBlock rb.x1 bs =
      (LibcxxStringSsoAt rb.x1 bs ∨ₛ
       (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt srcBlock rb.x1 bs cap dataPtr)) := rfl
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb.x1 bs ∨ₛ
      (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt srcBlock rb.x1 bs cap dataPtr)) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (newStack + 48) ∗
       ptsToUninit rb.x0 24 ∗ heap physAvail slotsAvail))
    (by rw [← hAtEq]; sep_perm) ?_
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · refine reaches_libcxxStringSsoAt_materialize_ro fun slack hslack => ?_
    have hRun := hSsoOk slack hslack rb (newStack + 48) hsp (Nat.le_refl _)
    dsimp only at hRun
    exact Reaches.mono_pre (by sep_perm) hRun
  · rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun dataPtr => ?_
    -- Split `LibcxxStringLongAt` into `LibcxxStringLongRoAt` + framed tail & block
    have hLongSplit : LibcxxStringLongAt srcBlock rb.x1 bs cap dataPtr ⊢
        (LibcxxStringLongRoAt rb.x1 .full bs cap dataPtr ∗
          (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           srcBlock dataPtr cap)) := by
      unfold LibcxxStringLongAt LibcxxStringLongRoAt
      refine pure_sepConj_elim_left fun hP => ?_
      refine Entails.trans (Q := (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
          dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _) ∗ _)
        (sepConj_mono_left _ (pure_sepConj_intro_left hP (Entails.refl _))) (by sep_perm)
    have hLongPack : (LibcxxStringLongRoAt rb.x1 .full bs cap dataPtr ∗
        (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         srcBlock dataPtr cap)) ⊢ LibcxxStringAt srcBlock rb.x1 bs := by
      refine Entails.trans ?_ (libcxxStringAt_of_long srcBlock rb.x1 bs cap dataPtr)
      unfold LibcxxStringLongRoAt LibcxxStringLongAt
      refine Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
          dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _) (by sep_perm) ?_
      exact pure_sepConj_elim_left fun hP => pure_sepConj_intro_left hP (by sep_perm)
    let longRoSpec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun
          | [.int .w64 dst, .int .w64 src] =>
              ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                v4StringInitPhysCost bs.length ≤ physAvail ∧
                v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
              ptsToUninit dst 24 ∗ LibcxxStringLongRoAt src .full bs cap dataPtr ∗
              heap physAvail slotsAvail
          | _ => ⌜False⌝
        post := fun args rets =>
          match args, rets with
          | [.int .w64 dst, .int .w64 src], [] =>
              LibcxxStringAt dstBlock dst bs ∗ LibcxxStringLongRoAt src .full bs cap dataPtr ∗
              heap (physAvail - v4StringInitPhysCost bs.length)
                   (slotsAvail - v4StringInitSlotsCost bs.length)
          | _, _ => ⌜False⌝ }
    have hLongOk : AbiCallOk onExit entry ctx
        (V4CallSpec.toAbiSpec lcxxCc2_0 (newStack + 48) longRoSpec) .sysv := by
      refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => ?_
      cases args with
      | nil => exact pure_sepConj_elim_left False.elim
      | cons v0 r0 =>
        cases v0 with
        | int w0 dst =>
          cases w0 with
          | w64 =>
            cases r0 with
            | nil => exact pure_sepConj_elim_left False.elim
            | cons v1 r1 =>
              cases v1 with
              | int w1 src =>
                cases w1 with
                | w64 =>
                  cases r1 with
                  | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | nil =>
                    dsimp only [longRoSpec]
                    have hWp := copyCtor_long_wp (onExit := onExit)
                      (envCtx := copyCtorEnvCtx heap dstBlock .full bs physAvail slotsAvail)
                      (tp := 0#64) (heap := heap) (block := dstBlock) (dq := .full)
                      (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail)
                      (cap := cap) (dst := dst) (src := src) (dataPtr := dataPtr)
                      ⟨rfl, rfl, rfl⟩ ab
                    refine Entails.trans (by sep_perm) (Entails.trans hWp
                      (wpFnTerm_mono arm64V4Arch .erased _ _ copyCtor_l2 ab ?_ ?_ (fun _ _ h => h) _))
                    all_goals
                      intro rets
                      refine bupd_mono ?_
                      refine Entails.trans (Q := ⌜rets = []⌝ ∗ _) (by sep_perm)
                        (pure_sepConj_elim_left fun hrets => ?_)
                      subst hrets
                      dsimp only [longRoSpec]
                      sep_perm
                | _ => exact pure_sepConj_elim_left False.elim
              | _ => exact pure_sepConj_elim_left False.elim
          | _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
    have hRun := Reaches.frame
      (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        srcBlock dataPtr cap)
      (hLongOk rb (newStack + 48) hsp (Nat.le_refl _))
    have hArgs : readCallConvArgs lcxxCc2_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    have hRets : ∀ rb' : MachineRegs, readCallConvRets lcxxCc2_0 rb' = [] := fun _ => rfl
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hRun)
    · refine Entails.trans (sepConj_mono_left _ hLongSplit) ?_
      change ((LibcxxStringLongRoAt rb.x1 .full bs cap dataPtr ∗
          (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           srcBlock dataPtr cap)) ∗
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp (newStack + 48) ∗
          ptsToUninit rb.x0 24 ∗ heap physAvail slotsAvail) ⊢ _
      dsimp only [V4CallSpec.toAbiSpec]
      rw [hArgs]
      dsimp only [longRoSpec]
      refine Entails.trans (Q := ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          v4StringInitPhysCost bs.length ≤ physAvail ∧
          v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗ _)
        (pure_sepConj_intro_left hGuard (Entails.refl _)) (by sep_perm)
    · intro pc'
      dsimp only [V4CallSpec.toAbiSpec]
      simp only [hArgs, hRets]
      dsimp only [longRoSpec]
      refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗
          ((∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp (newStack + 48) ∗
            LibcxxStringAt dstBlock rb.x0 bs ∗
            LibcxxStringLongRoAt rb.x1 .full bs cap dataPtr ∗
            heap (physAvail - v4StringInitPhysCost bs.length)
                 (slotsAvail - v4StringInitSlotsCost bs.length)) ∗
           (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            srcBlock dataPtr cap)))
        (by sep_perm)
        (pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      refine Entails.trans (Q := ⌜CalleeSavedPreserved rb rb'⌝ ∗
          ((LibcxxStringLongRoAt rb.x1 .full bs cap dataPtr ∗
            (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
             srcBlock dataPtr cap)) ∗
           (regsOwn rb' ∗ StackBelow rb.sp (newStack + 48) ∗
            LibcxxStringAt dstBlock rb.x0 bs ∗
            heap (physAvail - libcxxStringInitPhysCost bs.length)
                 (slotsAvail - libcxxStringInitSlotsCost bs.length))))
        (by sep_perm) (pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_)
      exact Entails.trans (sepConj_mono_left _ hLongPack) (by sep_perm)

/-! ### 3.1 `basic_string(const basic_string&)` (`s46Atom`, C2 & C1) -/

private theorem copyCtor_s46_lower_for {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (copyCtorEnvCtx heap block dq bs physAvail slotsAvail)
      lcxxCc2_0 (newStack + 48) .sysv copyCtor_l2 := by
  have hLower := (copyCtor_lowerSoundWith onExit pl ctx
    (copyCtorEnvCtx heap block dq bs physAvail slotsAvail) (newStack + 48) (fun _ => newStack + 48)
    hcode (atomVeneersLoaded_of_single_none _ pl 0x24 (by decide) hven) (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [copyCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      cases hCc
      change callConvToCallSig? lcxxCc3_0 _ _ = some sig at hSig
      rw [callConvToCallSig?_lcxxCc3_0] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef,
        by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_initCopyCtorExtV4 heap block dq bs physAvail slotsAvail newStack hinit⟩)).forget
  change Arm64AbiLowerSoundTermNoTpidr onExit
    (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
    (copyCtorEnvCtx heap block dq bs physAvail slotsAvail)
    lcxxCc2_0 (0 + (newStack + 48)) .sysv copyCtor_l2 at hLower
  simpa only [Nat.zero_add] using hLower

theorem libcxx_string_copy_ctor_ro_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  copyCtor_ro_of_lower heap block dq bs physAvail slotsAvail newStack
    (copyCtor_s46_lower_for heap block dq bs physAvail slotsAvail newStack hcode hven hdef hinit)

theorem libcxx_string_copy_ctor_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  copyCtor_owning_of_lower heap dstBlock srcBlock bs physAvail slotsAvail newStack
    (copyCtor_s46_lower_for heap dstBlock .full bs physAvail slotsAvail newStack hcode hven hdef hinit)

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_"]
theorem libcxx_string_copy_ctor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_"]
theorem libcxx_string_copy_ctor_c1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_ro_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap block dq bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

theorem libcxx_string_copy_ctor_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap dstBlock physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap dstBlock .full bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

/-! ### 3.2 `basic_string(const basic_string&, const allocator&)` (`s48Atom`, C2 & C1) -/

private theorem copyCtor_s48_lower_for {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (copyCtorEnvCtx heap block dq bs physAvail slotsAvail)
      lcxxCc2_0 (newStack + 48) .sysv copyCtor_l2 := by
  have hLower := (copyCtorAlt_lowerSoundWith onExit pl ctx
    (copyCtorEnvCtx heap block dq bs physAvail slotsAvail) (newStack + 48) (fun _ => newStack + 48)
    hcode (atomVeneersLoaded_of_single_none _ pl 0x24 (by decide) hven) (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [copyCtorAlt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      cases hCc
      change callConvToCallSig? lcxxCc3_0 _ _ = some sig at hSig
      rw [callConvToCallSig?_lcxxCc3_0] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef,
        by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_initCopyCtorExtV4 heap block dq bs physAvail slotsAvail newStack hinit⟩)).forget
  rw [copyCtorAlt_l2_eq] at hLower
  change Arm64AbiLowerSoundTermNoTpidr onExit
    (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
    (copyCtorEnvCtx heap block dq bs physAvail slotsAvail)
    lcxxCc2_0 (0 + (newStack + 48)) .sysv copyCtor_l2 at hLower
  simpa only [Nat.zero_add] using hLower

theorem libcxx_string_copy_ctor_alloc_ro_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  copyCtor_ro_of_lower heap block dq bs physAvail slotsAvail newStack
    (copyCtor_s48_lower_for heap block dq bs physAvail slotsAvail newStack hcode hven hdef hinit)

theorem libcxx_string_copy_ctor_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  copyCtor_owning_of_lower heap dstBlock srcBlock bs physAvail slotsAvail newStack
    (copyCtor_s48_lower_for heap dstBlock .full bs physAvail slotsAvail newStack hcode hven hdef hinit)

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_"]
theorem libcxx_string_copy_ctor_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_"]
theorem libcxx_string_copy_ctor_alloc_c1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_alloc_ro_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_alloc_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap block dq bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

theorem libcxx_string_copy_ctor_alloc_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap dstBlock physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap dstBlock .full bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

/-! ## 4. `basic_string<char>::__init(const char*, size_t)` -/

/-- Unified AAPCS64 contract for `basic_string<char>::__init(const char*, size_t)`
    (`stackNeed := newStack + 48`): initializes `ptsToUninit rb.x0 24` from `(rb.x1, rb.x2)`
    in SSO (`≤ 22`) or Long (`> 22`) mode. -/
@[expose] def libcxxStringInitPtrLenSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitPtrLenSpec

/-- `string_std_1_basic_string_init_s3Atom` (`__init(const char*, size_t)`, 35 insns). -/
theorem libcxx_string_init_ptr_len_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id) ctx
      (libcxxStringInitPtrLenSpec heap block dq bs physAvail slotsAvail newStack) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cxxNewNonOomV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = memmoveUninitVoidV4Spec dq bs)
      callsInd := fun _ _ _ => False }
  let f : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then newStack else 0
  have hChk : checkArm64Atom string_std_1_basic_string_init_s3Atom
      initPtrLen_ccTable initPtrLen_hints initPtrLen_l1 = true :=
    ((Bool.and_eq_true _ _).mp initPtrLen_atom_no_tpidr_ok).1
  have hNoTls : fnUsesTlsBase initPtrLen_l1 = false := by decide
  have hVen : ctx ⊢ AtomLiveVeneersLoaded string_std_1_basic_string_init_s3Atom
      initPtrLen_hints pl :=
    atomLiveVeneersLoaded_of_pair_none _ initPtrLen_hints pl 0x50 0x70 (by decide) hvenNew hvenMemmove
  have hStackLe : ∀ d ∈ initPtrLen_hints.callees, f d ≤ newStack := by
    intro d hd
    simp only [initPtrLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp [f]
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    string_std_1_basic_string_init_s3Atom pl ctx
    initPtrLen_ccTable initPtrLen_cc initPtrLen_hints initPtrLen_l1 envCtx
    newStack f rfl (fun _ h => h) hNoTls hcode hVen hChk hStackLe (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [initPtrLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · cases hCc
        change callConvToCallSig? lcxxCc1_1 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc1_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, f] using
            fnSpecAt_cxxNewNonOomV4 heap block physAvail slotsAvail newStack hnew⟩
        · cases h0
      · cases hCc
        change callConvToCallSig? lcxxCc3_0 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc3_0] at hSig; cases hSig
        rcases hCall with ⟨h1, _, _⟩ | ⟨_, _, rfl⟩
        · cases h1
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, f] using
            fnSpecAt_memmoveUninitVoidV4 hmemmove⟩)
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id)
      ctx envCtx lcxxCc3_0 (newStack + 48) .sysv initPtrLen_l2 := by
    have hPers : SepPersistent ctx := inferInstance
    have h2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := initPtrLen_l2)
      (fnLo := initPtrLen_l1) (hPers := hPers) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers initPtrLen_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hLower1).forget
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id)
      ctx envCtx lcxxCc3_0 (48 + newStack) .sysv initPtrLen_l2 at h2
    simpa only [Nat.add_comm] using h2
  exact abiCallOk_of_v4_noTpidr (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (initPtrLen_wp (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩))

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm"]
theorem libcxx_string_init_ptr_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm" =
      pl.atomAddr string_std_1_basic_string_init_s3Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm")
      ctx (libcxxStringInitPtrLenSpec heap block dq bs physAvail slotsAvail newStack) :=
  hsym ▸ libcxx_string_init_ptr_len_atom_ok heap block dq bs physAvail slotsAvail newStack
    hcode hvenNew hvenMemmove hnew hmemmove

/-! ## 5. `basic_string<char>::assign(const char*)` & `__assign_external(const char*)` -/

/-- AAPCS64 contract for `strlen(s)` over a NUL-terminated byte slice `s ++ [0#8]`. -/
@[expose] def cstrStrlenSpec (dq : Dfrac) (s : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜(∀ c ∈ s, c ≠ 0#8) ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8])

#derive_abi_frames cstrStrlenSpec

/-- Parametric AAPCS64 contract for `basic_string<char>::__assign_external(const char*, size_t)`
    overwriting `LibcxxStringAt block rb.x0 oldBs` with `newBs` and returning `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignExternalPtrLenSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
    LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq newBs ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq newBs ∗ heapPost

#derive_abi_frames libcxxStringAssignExternalPtrLenSpec

/-- AAPCS64 contract for `basic_string<char>::__assign_external(const char*)` and
    `basic_string<char>::assign(const char*)`, returning `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignCstrSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
    LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPost

#derive_abi_frames libcxxStringAssignCstrSpec

/-- `string_std_1_basic_string_assign_s49Atom` (`assign(const char*)`, 1 insn):
    polymorphic `b __assign_external(const char*)` tail-call trampoline. -/
theorem libcxx_string_assign_cstr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx spec) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx spec := by
  intro rb cap hsp hcap
  let r0 : RelocSite :=
    { offset := 0
      kind := .jump26
      target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" true
      addend := 0 }
  have hStep := step_atom_tail_jump26 (atom := string_std_1_basic_string_assign_s49Atom)
    (pl := pl) (off := 0) (r := r0)
    (rb := rb) (cap := cap) (spec := spec) (flavor := .sysv)
    hcode (by decide) rfl rfl (by simpa [r0, LinkPlacement.isUndefWeakTarget] using hdef)
    (by decide) (by decide) hsp hcap
    (by simpa [r0, LinkPlacement.callTarget, LinkPlacement.targetBase, hven] using hcallee)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hStep

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc"]
theorem libcxx_string_assign_cstr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc" =
      pl.atomAddr string_std_1_basic_string_assign_s49Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc") ctx spec :=
  hsym ▸ libcxx_string_assign_cstr_atom_ok hcode hven hdef hcallee

/-- `std_1_basic_string_assign_externalAtom` (`__assign_external(const char*)`, 13 insns):
    calls `strlen(x1)` and tail-calls `__assign_external(const char*, size_t)`. -/
theorem libcxx_string_assign_external_cstr_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cstrStrlenV4Spec dq newBs) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = stringAssignExternalPtrLenV4Spec heapPre heapPost block dq oldBs newBs)
      callsInd := fun _ _ _ => False }
  let maxCallee' : Nat := Nat.max strlenStack (assignStack - 32)
  let f : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then strlenStack else assignStack
  have hChk : checkArm64Atom std_1_basic_string_assign_externalAtom
      assignExternal_ccTable assignExternal_hints assignExternal_l1 = true :=
    ((Bool.and_eq_true _ _).mp assignExternal_atom_no_tpidr_ok).1
  have hNoTls : fnUsesTlsBase assignExternal_l1 = false := by decide
  have hVen : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_assign_externalAtom
      assignExternal_hints pl :=
    Entails.trans (atomVeneersLoaded_of_pair_none _ pl 0x18 0x30 (by decide) hvenStrlen hvenAssign)
      atomLiveVeneersLoaded_of_atomVeneersLoaded
  have hCallLe : ∀ d ∈ assignExternal_hints.callees,
      d.stackNeed ≤ assignExternal_hints.maxCalleeStack → f d ≤ maxCallee' := by
    intro d hd hle
    simp only [assignExternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd hle
    rcases hd with rfl | rfl
    · simp only [f, maxCallee', beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_left _ _
    · exact absurd hle (by decide)
  have hTailLe : ∀ d ∈ assignExternal_hints.callees,
      d.stackNeed ≤ assignExternal_hints.frameSize + assignExternal_hints.maxCalleeStack →
      f d ≤ assignExternal_hints.frameSize + maxCallee' := by
    intro d hd _
    simp only [assignExternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    change f d ≤ 32 + maxCallee'
    rcases hd with rfl | rfl
    · simp only [f, maxCallee', beq_self_eq_true, ↓reduceIte, Nat.max_def]; split <;> omega
    · simp only [f, maxCallee', beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.max_def]; split <;> omega
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    std_1_basic_string_assign_externalAtom pl ctx
    assignExternal_ccTable assignExternal_cc assignExternal_hints assignExternal_l1 envCtx
    maxCallee' f rfl (fun _ h => h) hNoTls hcode hVen hChk hCallLe hTailLe (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [assignExternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · cases hCc
        change callConvToCallSig? lcxxCc1_1 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc1_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, f] using
            fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc1_1 strlenStack)
              (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hstrlen
        · cases h0
      · cases hCc
        change callConvToCallSig? lcxxCc3_1 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc3_1] at hSig; cases hSig
        rcases hCall with ⟨h1, _, _⟩ | ⟨_, _, rfl⟩
        · cases h1
        · refine ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdefAssign, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, f] using
            fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc3_1 assignStack)
              (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hassign)
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_assign_externalAtom.id)
      ctx envCtx lcxxCc2_1 (Nat.max (strlenStack + 32) assignStack) .sysv assignExternal_l2 := by
    have hPers : SepPersistent ctx := inferInstance
    have h2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := assignExternal_l2)
      (fnLo := assignExternal_l1) (hPers := hPers) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers assignExternal_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hLower1).forget
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_assign_externalAtom.id)
      ctx envCtx lcxxCc2_1 (32 + maxCallee') .sysv assignExternal_l2 at h2
    have hStackEq : 32 + maxCallee' = Nat.max (strlenStack + 32) assignStack := by
      dsimp only [maxCallee']
      simp only [Nat.max_def]
      split <;> split <;> omega
    rwa [hStackEq] at h2
  exact abiCallOk_of_v4_noTpidr (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    (assignExternal_wp (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩))

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc"]
theorem libcxx_string_assign_external_cstr_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
      pl.atomAddr std_1_basic_string_assign_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) :=
  hsym ▸ libcxx_string_assign_external_cstr_atom_ok heapPre heapPost block dq oldBs newBs
    strlenStack assignStack hcode hvenStrlen hvenAssign hdefAssign hstrlen hassign

theorem libcxx_string_assign_cstr_composed_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hcodeExt : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hsymExt : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
      pl.atomAddr std_1_basic_string_assign_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) := by
  let v4Spec := stringAssignCstrV4Spec heapPre heapPost block dq oldBs newBs
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = 1 ∧ spec = v4Spec
      callsInd := fun _ _ _ => False }
  have hExt := libcxx_string_assign_external_cstr_sym_ok heapPre heapPost block dq oldBs newBs
    strlenStack assignStack hsymExt hcodeExt hvenStrlen hvenAssign hdefAssign hstrlen hassign
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx envCtx
      lcxxCc2_1 (Nat.max (strlenStack + 32) assignStack) .sysv assignCstr_l2 := by
    have h2 := (assignCstr_lowerSoundWith onExit pl ctx envCtx
      (Nat.max (strlenStack + 32) assignStack) (fun _ => Nat.max (strlenStack + 32) assignStack)
      hcode (atomVeneersLoaded_of_single_none _ pl 0 (by decide) hven) (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hCc hSig hCall => by
        simp only [assignCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        cases hCc
        change callConvToCallSig? lcxxCc2_1 _ _ = some sig at hSig
        rw [callConvToCallSig?_lcxxCc2_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩
        exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            fnSpecAt_of_abiCallOk_v4_sysv
              (callConvToCallSig?_lcxxCc2_1 (Nat.max (strlenStack + 32) assignStack))
              (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hExt⟩)).forget
    change Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx envCtx
      lcxxCc2_1 (0 + Nat.max (strlenStack + 32) assignStack) .sysv assignCstr_l2 at h2
    simpa only [Nat.zero_add] using h2
  refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower fun args ab => ?_
  cases args with
  | nil => simp only [v4Spec, stringAssignCstrV4Spec]; exact pure_sepConj_elim_left False.elim
  | cons v0 r0 =>
    cases r0 with
    | nil =>
        have hPre : v4Spec.pre [v0] = ⌜False⌝ := by
          cases v0 with
          | int w _ => cases w <;> rfl
          | _ => rfl
        rw [hPre]; exact pure_sepConj_elim_left False.elim
    | cons v1 r1 =>
      cases r1 with
      | nil => exact assignCstr_wp (envCtx := envCtx) (spec := v4Spec) ⟨rfl, rfl, rfl⟩ v0 v1 ab
      | cons v2 r2 =>
          have hPre : v4Spec.pre (v0 :: v1 :: v2 :: r2) = ⌜False⌝ := by
            cases v0 with
            | int w0 _ =>
              cases w0 <;> (cases v1 with | int w1 _ => cases w1 <;> rfl | _ => rfl)
            | _ => rfl
          rw [hPre]; exact pure_sepConj_elim_left False.elim

end VerifiedLibraries.Libcxx

end
