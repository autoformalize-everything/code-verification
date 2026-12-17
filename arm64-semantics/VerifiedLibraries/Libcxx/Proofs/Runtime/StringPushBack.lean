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
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V4.Upper
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.PushBackDecomp
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.StringPushBackWp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::basic_string<char>::push_back(char)` Proof

ProofLib V4 machine-code `AbiCallOk` proofs for `std_1_basic_string_push_backAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`, 76 insns)
covering:

1. **In-place fast path** (`libcxx_string_push_back_inplace_{atom,sym}_ok`, `stackNeed := 80`):
   zero external callees and zero heap usage whenever SSO (`bs.length < 22`) or Long
   (`bs.length + 1 < cap`) capacity suffices.
2. **Full fast + growth path** (`libcxx_string_push_back_{atom,sym}_ok`,
   `stackNeed := 80 + max newStack deleteStack`): handles both in-place appends and
   heap reallocation via inlined `_Znwm`, `memmove`, and `_ZdlPvm` (with growth capacity
   `pushBackGrowCap bs.length = ((2 * bs.length) / 8 + 1) * 8`).
-/

public section

namespace VerifiedLibraries.Libcxx

open AtomSep ObjLink Arm64 Arm64.Process
open VerifiedLibraries.Mallocng
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Growth Capacity Helpers -/

/-- Allocation byte capacity chosen by LLVM `22.1.8` `libc++` `basic_string<char>::push_back`
    when the current buffer is full (SSO `len = 22 → 48`, Long `len = cap - 1 → ((2*len)/8 + 1)*8`). -/
@[expose] def pushBackGrowCap (len : Nat) : Nat :=
  ((2 * len) / 8 + 1) * 8

@[simp] theorem pushBackGrowCap_22 : pushBackGrowCap 22 = 48 := by decide

theorem pushBackGrowCap_mod2 (len : Nat) : pushBackGrowCap len % 2 = 0 := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_ge_48 {len : Nat} (h : 22 ≤ len) :
    48 ≤ pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_gt_succ {len : Nat} (h : 22 ≤ len) :
    len + 1 < pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

/-! ## 2. Public Specifications -/

/-- Owning `std::string` at `strPtr` that has at least 1 byte of free capacity (so `push_back`
    completes strictly in place without heap allocation or deallocation). -/
@[expose] def LibcxxStringHasRoomAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  (⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Any `LibcxxStringAt` with `bs.length < 22` automatically has room for an in-place `push_back`
    (since SSO holds up to 22 bytes and Long strings always have `cap ≥ 24`). -/
theorem libcxxStringAt_hasRoom_of_lt_22 {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} (hlt : bs.length < 22) :
    LibcxxStringAt block strPtr bs ⊢ LibcxxStringHasRoomAt block strPtr bs := by
  refine libcxxStringAt_cases ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    exact pure_sepConj_intro_left hlt (Entails.refl _)
  · intro cap dataPtr
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    unfold LibcxxStringLongAt
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left (by omega) (pure_sepConj_intro_left h (Entails.refl _))

/-- Zero-callee, zero-heap AAPCS64 contract for `std::__1::basic_string<char>::push_back(char)`
    when existing capacity suffices (`stackNeed := 80`). -/
@[expose] def libcxxStringPushBackInplaceSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb => LibcxxStringHasRoomAt block rb.x0 bs
  post := fun rb _ => LibcxxStringAt block rb.x0 (bs ++ [rb.x1.truncate 8])

#derive_abi_frames libcxxStringPushBackInplaceSpec

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::push_back(char)` covering both
    the in-place fast path and heap-growing slow path (`_Znwm`, `memmove`, `_ZdlPvm`).
    When `bs.length < 22`, the allocation budget preconditions hold vacuously and the heap
    budget is preserved unchanged. -/
@[expose] def libcxxStringPushBackSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 80) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newCap := pushBackGrowCap bs.length
    ⌜22 ≤ bs.length →
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := pushBackGrowCap bs.length
    let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
    let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
    LibcxxStringAt block rb.x0 (bs ++ [rb.x1.truncate 8]) ∗
    (∃ₛ phys' slots', ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗ heap phys' slots')

#derive_abi_frames libcxxStringPushBackSpec

/-! ## 3. Private V4 Lowering Wrappers (Generated `PushBackDecomp`) -/

private abbrev pushBackThrowSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev"

private theorem pushBackAtom_relocs_props :
    ∀ r ∈ std_1_basic_string_push_backAtom.relocs,
      r.kind = .call26 ∧
      (r.offset = 0xac → r.target = .sym "_Znwm" false ∧ r.addend = 0) ∧
      (r.offset = 0xc4 → r.target = .sym "memmove" false ∧ r.addend = 0) ∧
      (r.offset = 0xd4 → r.target = .sym "_ZdlPvm" false ∧ r.addend = 0) ∧
      (r.offset = 0x12c → r.target = .sym pushBackThrowSym true ∧ r.addend = 0) ∧
      (r.offset = 0xac ∨ r.offset = 0xc4 ∨ r.offset = 0xd4 ∨ r.offset = 0x12c) := by
  decide

private theorem pushBackAtom_noPair (off : Nat) :
    relaxableAdrpAddAt std_1_basic_string_push_backAtom off = none ∧
    relaxableGotPairAt std_1_basic_string_push_backAtom off = none ∧
    relaxableTlsIePairAt std_1_basic_string_push_backAtom off = none := by
  have hk : ∀ r, relocSiteAt std_1_basic_string_push_backAtom.relocs off = some r →
      r.kind = .call26 := fun r h =>
    (pushBackAtom_relocs_props r (relocSiteAt_some h).1).1
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableGotPairAt
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl

private def pushBackMaskAllPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == std_1_basic_string_push_backAtom.id &&
         (off == 0xac || off == 0xc4 || off == 0xd4 || off == 0x12c) then none
      else pl.veneerAt id off
    symAddr := fun s =>
      if s == "_Znwm" then (pl.veneerAt std_1_basic_string_push_backAtom.id 0xac).getD (pl.symAddr s)
      else if s == "memmove" then (pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4).getD (pl.symAddr s)
      else if s == "_ZdlPvm" then (pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4).getD (pl.symAddr s)
      else if s == pushBackThrowSym then (pl.veneerAt std_1_basic_string_push_backAtom.id 0x12c).getD (pl.symAddr s)
      else pl.symAddr s }

private theorem pushBackAtom_singleReloc_maskAll (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite}
    (hr : relocSiteAt std_1_basic_string_push_backAtom.relocs off = some r) :
    singleRelocRealizesWord std_1_basic_string_push_backAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord std_1_basic_string_push_backAtom.id (pushBackMaskAllPl pl) pc off w0 wElf0 r := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have ⟨hkind, hac, hc4, hd4, h12c, hoffs⟩ := pushBackAtom_relocs_props r hmem
  subst hoff
  rcases hoffs with h | h | h | h
  · obtain ⟨htgt, hadd⟩ := hac h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · obtain ⟨htgt, hadd⟩ := hc4 h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · obtain ⟨htgt, hadd⟩ := hd4 h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · obtain ⟨htgt, hadd⟩ := h12c h
    simp [singleRelocRealizesWord, hkind, htgt, hadd, h, pushBackMaskAllPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase, pushBackThrowSym]

private theorem pushBackAtom_realizesWords_maskAll (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords std_1_basic_string_push_backAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords std_1_basic_string_push_backAtom (pushBackMaskAllPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
    | none => rfl
    | some r => exact pushBackAtom_singleReloc_maskAll pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3⟩ := pushBackAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3]
    congr 1
    · cases h : relocSiteAt std_1_basic_string_push_backAtom.relocs off with
      | none => rfl
      | some r => exact pushBackAtom_singleReloc_maskAll pl _ off _ _ h
    · exact pushBackAtom_realizesWords_maskAll pl base (k' + 1) (off + 4) _ _

private theorem pushBack_codeAtom_maskAll (pl : LinkPlacement) :
    CodeAtomLoaded std_1_basic_string_push_backAtom pl ⊢
      CodeAtomLoaded std_1_basic_string_push_backAtom (pushBackMaskAllPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  simpa [pushBackMaskAllPl, pushBackAtom_realizesWords_maskAll pl (pl.atomAddr std_1_basic_string_push_backAtom.id)] using hreal

private theorem pushBack_lower_l1
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hVenNew : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hVenMemmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hVenDel : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hCallNew : ∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "_Znwm")
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 newStack .sysv) spec)))
    (hCallMemmove : ∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 1 2 spec →
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "memmove")
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) spec)))
    (hCallDel : ∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 2 3 spec →
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 0 deleteStack .sysv) spec))) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx envCtx
      Generated.PushBackDecomp.pushBack_cc (80 + Nat.max newStack deleteStack) .sysv
      Generated.PushBackDecomp.pushBack_l1 := by
  have hVen : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded std_1_basic_string_push_backAtom
      Generated.PushBackDecomp.pushBack_hints pl := by
    refine Entails.trans (affine_elim ctx) (ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => ?_)
    have hoffs := (pushBackAtom_relocs_props r hr).2.2.2.2.2
    rcases hoffs with h | h | h | h <;> rw [h] at hlive ⊢
    · exact hVenNew
    · exact hVenMemmove
    · exact hVenDel
    · exfalso
      simp only [ProofLib.Arm64.V4.isLiveAtomOffset, Generated.PushBackDecomp.pushBack_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hlive
      rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hnd hlo hhi; first | omega | cases hnd)
  let cStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then newStack else if d.sym == 2 then deleteStack else 0
  have hChk : ProofLib.Arm64.V4.checkArm64Atom std_1_basic_string_push_backAtom
      Generated.PushBackDecomp.pushBack_ccTable Generated.PushBackDecomp.pushBack_hints
      Generated.PushBackDecomp.pushBack_l1 = true :=
    (Bool.and_eq_true _ _).mp Generated.PushBackDecomp.pushBack_atom_no_tpidr_ok |>.1
  exact (ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    std_1_basic_string_push_backAtom pl ctx Generated.PushBackDecomp.pushBack_ccTable
    Generated.PushBackDecomp.pushBack_cc Generated.PushBackDecomp.pushBack_hints
    Generated.PushBackDecomp.pushBack_l1 envCtx (Nat.max newStack deleteStack) cStack
    rfl (fun _ h => h) (by decide) hCode hVen hChk
    (by
      intro d hd
      simp only [Generated.PushBackDecomp.pushBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [Generated.PushBackDecomp.pushBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · cases hCc
        change ProofLib.Arm64.V4.callConvToCallSig? lcxxCc1_1 newStack .sysv = some sig at hSig
        rw [callConvToCallSig?_lcxxCc1_1] at hSig; cases hSig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallNew spec hCall⟩
      · cases hCc
        change ProofLib.Arm64.V4.callConvToCallSig? lcxxCc3_1 0 .sysv = some sig at hSig
        rw [callConvToCallSig?_lcxxCc3_1] at hSig; cases hSig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallMemmove spec hCall⟩
      · cases hCc
        change ProofLib.Arm64.V4.callConvToCallSig? lcxxCc2_0 deleteStack .sysv = some sig at hSig
        rw [callConvToCallSig?_lcxxCc2_0] at hSig; cases hSig
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallDel spec hCall⟩)).forget

private theorem pushBack_inplace_lower_l1
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hNoCalls : ∀ (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (spec : ProofLib.V4.V4CallSpec SepProp),
      ¬ envCtx.calls sym cc spec) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx envCtx
      Generated.PushBackDecomp.pushBack_cc 80 .sysv Generated.PushBackDecomp.pushBack_l1 := by
  let pl' := pushBackMaskAllPl pl
  have hCode' : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl' :=
    Entails.trans hCode (pushBack_codeAtom_maskAll pl)
  have hVen' : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded std_1_basic_string_push_backAtom
      Generated.PushBackDecomp.pushBack_hints pl' := by
    refine Entails.trans (affine_elim ctx) (ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr _ _ => ?_)
    have hoffs := (pushBackAtom_relocs_props r hr).2.2.2.2.2
    rcases hoffs with h | h | h | h <;> rw [h] <;> simp [pl', pushBackMaskAllPl]
  have hChk : ProofLib.Arm64.V4.checkArm64Atom std_1_basic_string_push_backAtom
      Generated.PushBackDecomp.pushBack_ccTable Generated.PushBackDecomp.pushBack_hints
      Generated.PushBackDecomp.pushBack_l1 = true :=
    (Bool.and_eq_true _ _).mp Generated.PushBackDecomp.pushBack_atom_no_tpidr_ok |>.1
  exact ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit
    std_1_basic_string_push_backAtom pl' ctx Generated.PushBackDecomp.pushBack_ccTable
    Generated.PushBackDecomp.pushBack_cc Generated.PushBackDecomp.pushBack_hints
    Generated.PushBackDecomp.pushBack_l1 envCtx
    rfl (fun _ h => h) (by decide) hCode' hVen' hChk
    (fun desc _ _ spec _ _ _ hCall => False.elim (hNoCalls desc.sym desc.ccId spec hCall))

/-! ## 4. Public `AbiCallOk` Theorems (ProofLib V4) -/

/-- Zero-callee in-place `AbiCallOk` proof for `std_1_basic_string_push_backAtom`. -/
theorem libcxx_string_push_back_inplace_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackInplaceSpec block bs) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := Generated.PushBackDecomp.pushBack_ccTable }
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [v0, v1] => match v0, v1 with
          | .int .w64 strPtr, .int .w64 _ => LibcxxStringHasRoomAt block strPtr bs
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 strPtr, .int .w64 cVal], [] =>
            LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8])
        | _, _ => ⌜False⌝ }
  refine abiCallOk_of_v4_noTpidr (cc := Generated.PushBackDecomp.pushBack_cc) (stackNeed := 80)
    (fn := Generated.PushBackDecomp.pushBack_l1)
    (v4Spec := v4Spec) (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (pushBack_inplace_lower_l1 pl ctx envCtx hcode (fun _ _ _ h => h)) ?_
  intro args ab
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v0 rest0 =>
    cases rest0 with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons v1 rest1 =>
      cases rest1 with
      | cons _ _ => exact pure_sepConj_elim_left False.elim
      | nil =>
        cases v0 <;> try exact pure_sepConj_elim_left False.elim
        rename_i w0 strPtr
        cases w0 <;> try exact pure_sepConj_elim_left False.elim
        cases v1 <;> try exact pure_sepConj_elim_left False.elim
        rename_i w1 cVal
        cases w1 <;> try exact pure_sepConj_elim_left False.elim
        have hAlloc : ProofLib.Arm64.V4.allocaRes Generated.PushBackDecomp.pushBack_l1.allocas ab = emp := rfl
        rw [hAlloc]
        dsimp only [v4Spec, LibcxxStringHasRoomAt]
        refine Entails.trans (by sep_perm) ?_
        refine Entails.trans
          (pushBack_inplace_wpFnTerm (envCtx := envCtx) (cfg := { tlsBase := 0#64 })
            (ab := ab) (onExit := fun out _ => onExit out) (block := block) (bs := bs) strPtr cVal) ?_
        exact ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx
          { tlsBase := 0#64 } Generated.PushBackDecomp.pushBack_l1 ab
          (fun rets => bupd_mono (pure_sepConj_elim_left fun h => by
            subst h; rw [emp_sepConj]; exact Entails.refl _))
          (fun rets => bupd_mono (pure_sepConj_elim_left fun h => by
            subst h; rw [emp_sepConj]; exact Entails.refl _))
          (fun _ _ h => h) _

/-- Zero-callee in-place `AbiCallOk` proof for `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`. -/
theorem libcxx_string_push_back_inplace_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
      pl.atomAddr std_1_basic_string_push_backAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackInplaceSpec block bs) :=
  hsym ▸ libcxx_string_push_back_inplace_atom_ok block bs hcode

/-- Full fast + growth `AbiCallOk` proof for `std_1_basic_string_push_backAtom` (76 insns),
    composing directly with `CxxAbi` `_Znwm` / `_ZdlPvm` and `MuslRust` `memmove`. -/
theorem libcxx_string_push_back_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ ptr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
          deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackSpec heap block bs physAvail slotsAvail
        (80 + Nat.max newStack deleteStack)) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = pushBackNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = pushBackMemmoveV4Spec .full bs) ∨
        (sym = 2 ∧ cc = 3 ∧ ∃ ptr : BitVec 64,
          spec = pushBackDelV4Spec heap block ptr (bs.length + 1)
            (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length)))
      callsInd := fun _ _ _ => False
      callConvs := Generated.PushBackDecomp.pushBack_ccTable }
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [v0, v1] => match v0, v1 with
          | .int .w64 strPtr, .int .w64 _ =>
              let newCap := pushBackGrowCap bs.length
              ⌜22 ≤ bs.length →
                newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
                Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
              LibcxxStringAt block strPtr bs ∗
              heap physAvail slotsAvail
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 strPtr, .int .w64 cVal], [] =>
            let newCap := pushBackGrowCap bs.length
            let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
            let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
            LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
            (∃ₛ phys' slots', ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗ heap phys' slots')
        | _, _ => ⌜False⌝ }
  have hLower := pushBack_lower_l1 pl ctx envCtx newStack deleteStack
    hcode hven_new hven_memmove hven_del
    (fun spec h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact fnSpecAt_pushBackNewV4 hnew
      · cases h0
      · cases h0)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩
      · cases h0
      · exact fnSpecAt_pushBackMemmoveV4 hmemmove
      · cases h0)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, ptr, rfl⟩
      · cases h0
      · cases h0
      · exact fnSpecAt_pushBackDelV4 (hdel ptr))
  refine abiCallOk_of_v4_noTpidr (cc := Generated.PushBackDecomp.pushBack_cc)
    (stackNeed := 80 + Nat.max newStack deleteStack)
    (fn := Generated.PushBackDecomp.pushBack_l1) (v4Spec := v4Spec) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v0 rest0 =>
    cases rest0 with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons v1 rest1 =>
      cases rest1 with
      | cons _ _ => exact pure_sepConj_elim_left False.elim
      | nil =>
        cases v0 <;> try exact pure_sepConj_elim_left False.elim
        rename_i w0 strPtr
        cases w0 <;> try exact pure_sepConj_elim_left False.elim
        cases v1 <;> try exact pure_sepConj_elim_left False.elim
        rename_i w1 cVal
        cases w1 <;> try exact pure_sepConj_elim_left False.elim
        have hAlloc : ProofLib.Arm64.V4.allocaRes Generated.PushBackDecomp.pushBack_l1.allocas ab = emp := rfl
        rw [hAlloc]
        dsimp only [v4Spec, pushBackGrowCap]
        refine Entails.trans (by sep_perm) ?_
        refine Entails.trans
          (pushBack_wpFnTerm (envCtx := envCtx) (cfg := { tlsBase := 0#64 })
            (ab := ab) (onExit := fun out _ => onExit out)
            (heap := heap) (block := block) (bs := bs)
            (physAvail := physAvail) (slotsAvail := slotsAvail) strPtr cVal
            (Or.inl ⟨rfl, rfl, rfl⟩)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            (fun ptr => Or.inr (Or.inr ⟨rfl, rfl, ptr, rfl⟩))) ?_
        exact ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx
          { tlsBase := 0#64 } Generated.PushBackDecomp.pushBack_l1 ab
          (fun rets => bupd_mono (pure_sepConj_elim_left fun h => by
            subst h; rw [emp_sepConj]; exact Entails.refl _))
          (fun rets => bupd_mono (pure_sepConj_elim_left fun h => by
            subst h; rw [emp_sepConj]; exact Entails.refl _))
          (fun _ _ h => h) _

/-- Full fast + growth `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc"]
theorem libcxx_string_push_back_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
      pl.atomAddr std_1_basic_string_push_backAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ ptr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))
          deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackSpec heap block bs physAvail slotsAvail
        (80 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_push_back_atom_ok heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove hven_del hnew hmemmove hdel

end VerifiedLibraries.Libcxx

end
