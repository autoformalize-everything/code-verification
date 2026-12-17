/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.FreeBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocFallback
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Top-Level `__libc_free` and `free` Verification (`VerifiedLibraries.Mallocng.Proofs.Free`)

Composes all ProofLib V4 `VerifiedLibraries/Mallocng` deallocation proofs (`stackNeed := 1680`)
at any `vg : VaGranularity` (`.gib2` and `.gib64`):
1. `libc_free_block_open_core_ok_at` via `ShallowHelpers.abiCallOk_of_v4_noTpidrWith_rb` + `libc_free_v4_lower` +
   `wp_libc_free_validate_0_to_38` + `wp_libc_free_fast_38` + `wp_libc_free_slow_50_at`, with
   `step_free_nonnull_0_core_at` / `step_free_nonnull_0_at` / `step_free_nonnull_0` as direct corollaries.
2. Open-state `freeBlockOpenSpecAt` / `freeBlockOpenSpec` and symbol-level
   `libc_free_block_open_ok_at`, `free_block_open_ok_at`, `libc_free_block_open_ok`, and
   `free_block_open_ok`.
3. Predicate-parameterized (`MallocngHeapPAt vg`) `libc_free_block_pq_sym_ok_at`,
   `free_block_pq_sym_ok_at`, `libc_free_null_p_sym_ok_at` (via `wp_libc_free_null`),
   `free_null_p_sym_ok_at`, `libc_free_p_sym_ok_at`, and `free_p_sym_ok_at`.
4. `MallocngHeapAt vg` (`_at`) and `.gib64` (`@[fn_spec]`) symbol contracts on `__libc_free` and
   `free` (lifted via ProofLib V4 `free_wrap_v4_ok_withErrno`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open ProofLib.V4
open ProofLib.Arm64.V4

private theorem freeBlockSlotOpenPostSepAt_to_open {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {ptr : BitVec 64} {gPos idx allocId req off : Nat}
    {retiredIds : List Nat} {physB slotsB : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off)) :
    freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB ⊢
      (∃ₛ aid : Nat, freeBlockOpenPostSepAt vg γ pl st ptr aid req retiredIds physB slotsB) := by
  unfold freeBlockSlotOpenPostSepAt freeBlockOpenPostSepAt
  refine sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
  apply pure_sepConj_elim_left; intro hpost
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ gPos)
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ off)
  refine Entails.trans ?_ (sepExists_intro _ hgPos)
  refine Entails.trans ?_ (sepExists_intro _ hidx)
  refine Entails.trans ?_ (sepExists_intro _ st')
  refine Entails.trans ?_ (sepExists_intro _ unmapPages)
  exact pure_sepConj_intro_left ⟨hsl, hptr, hpost⟩ Entails.rfl

private theorem allocMetaStateSepAt_dup_tpidr {vg : VaGranularity} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physB slotsB : Nat} :
    allocMetaStateSepAt vg pl st physB slotsB ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ allocMetaStateSepAt vg pl st physB slotsB := by
  unfold allocMetaStateSepAt
  refine Entails.trans
    (Q := ErrnoOwn ∗
      (mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        brkOwn st.brkStart st.brkCur ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem physB ∗ vaSlotsAt vg slotsB))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ ShallowHelpers.errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun tp => ?_
  sep_perm

private theorem mallocngHeapPAt_dup_tpidr {vg : VaGranularity} {P : HeapStatePred}
    {γ : GName} {pl : LinkPlacement} {physAvail slotsAvail : Nat} :
    MallocngHeapPAt vg P γ pl physAvail slotsAvail ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
  unfold MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  apply pure_sepConj_elim_left; intro hP
  refine Entails.trans
    (Q := ErrnoOwn ∗
      (ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        brkOwn st.brkStart st.brkCur ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (physAvail + pe) ∗
        vaSlotsAt vg (slotsAvail + se) ∗
        sepList (groupSepAt vg) st.groups))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ ShallowHelpers.errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun tp => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp) ?_)
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left hP (by sep_perm)

private theorem abiCallOk_absorb_pers {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx R : SepProp} [SepPersistent ctx] [SepPersistent R]
    {spec : AbiSpec} (hR : ctx ⊢ R)
    (hOk : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => R ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  apply Reaches.dupl_pers
  refine Reaches.mono_pre ?_ (hOk rb0 spec.stackNeed hsp0 (Nat.le_refl _))
  dsimp only
  exact Entails.trans (sepConj_mono hR Entails.rfl) (by sep_perm)

private theorem free_wrap_v4_x0_only {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hPreSplit : ∀ rb : MachineRegs,
      spec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ spec.pre rb)
    (hPreEq : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → spec.pre rb1 = spec.pre rb2)
    (hPostEq : ∀ rb1 rb2 rb1' rb2' : MachineRegs, spec.post rb1 rb1' = spec.post rb2 rb2')
    (hok : AbiCallOk onExit (pl.symAddr "__libc_free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "free") ctx spec :=
  free_wrap_v4_ok_withErrno hpl hcode_wrap hPreSplit
    (fun rb => by
      have hx0 : (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb)).x0 = rb.x0 := rfl
      rw [hPreEq _ rb hx0]; exact Entails.rfl)
    (fun rb => by
      have hx0 : rb.x0 = (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb)).x0 := rfl
      rw [hPreEq rb _ hx0]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb _ rb' _]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq _ rb _ rb']; exact Entails.rfl)
    hok

public section

/-- Generic return postcondition of `__libc_free` (`stackNeed := 1680`) for arbitrary `heapOut`. -/
@[expose] def freeHeapRetPost (rb0 : MachineRegs) (heapOut : SepProp) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp 1680 ∗
    heapOut

/-- Lifts any `AbiCallOk` contract on `__libc_free` across the 1-instruction `freeAtom`
    tail-jump wrapper (`0x0: b __libc_free`). -/
theorem free_wrap_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "free") ctx spec := by
  rw [hpl.sym_free]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  have hpc0 : pl.atomAddr freeAtom.id = pl.atomAddr freeAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := freeAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hpl.ven_free, LinkPlacement.targetBase]; exact hok)
    fun rb' _hcs' => by sep_frame

/-! ## Open-State Non-Null Block Deallocation (`freeBlockOpenSpecAt` / `freeBlockOpenSpec`) -/

/-- Granularity-parameterized open-state `AbiSpec` for freeing a non-null `MallocngBlock γ ptr req`
    (`stackNeed ≥ 1680`, default `1680`). Preserves `Pure.PoolStructInv` conditionally and exposes
    exact physical-page and VA-slot refunds (`unmapPages * 4096`, `if 0 < unmapPages then 2 else 0`). -/
@[expose] def freeBlockOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
    ptsToUninit ptr req ∗
    MallocngBlock γ ptr req ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSepAt vg pl st physB slotsB ∗
    sepList (groupSepAt vg) st.groups
  post := fun _ _ =>
    ∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB

/-- `.gib64` open-state `AbiSpec` for freeing a non-null `MallocngBlock γ ptr req`. -/
@[expose] def freeBlockOpenSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
    ptsToUninit ptr req ∗
    MallocngBlock γ ptr req ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSep pl st physB slotsB ∗
    sepList groupSep st.groups
  post := fun _ _ =>
    ∃ₛ allocId : Nat, freeBlockOpenPostSep γ pl st ptr allocId req retiredIds physB slotsB

@[simp] theorem freeBlockOpenSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB stackNeed : Nat) :
    freeBlockOpenSpecAt .gib64 γ pl ptr req st retiredIds physB slotsB stackNeed =
      freeBlockOpenSpec γ pl ptr req st retiredIds physB slotsB stackNeed := by
  unfold freeBlockOpenSpecAt freeBlockOpenSpec
  simp [allocMetaStateSepAt_gib64, groupSepAt_gib64, freeBlockOpenPostSepAt_gib64]

#derive_abi_frames freeBlockOpenSpecAt

#derive_abi_frames freeBlockOpenSpec

/-- Core granularity-parameterized open-state `AbiCallOk` for `__libc_free(ptr)` (`ptr ≠ 0#64`),
    verified end-to-end in ProofLib V4. -/
theorem libc_free_block_open_core_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) := by
  refine abiCallOk_absorb_pers (R := RODataAtomLoaded malloc_size_classesAtom pl) hsc_ro ?_
  refine abiCallOk_absorb_pers (R := ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) hnl0 ?_
  let envCtx : Arm64EnvCtx := {
    symAddr := fun sym =>
      if sym = lfSymMallocContext then pl.atomAddr malloc_contextAtom.id
      else if sym = lfSymSizeClasses then pl.atomAddr malloc_size_classesAtom.id
      else if sym = lfSymLibc then pl.symAddr "__libc"
      else if sym = lfSymMallocLock then pl.atomAddr malloc_lockAtom.id
      else 0#64
    calls := fun sym ccId s =>
      (sym = lfCallNontrivialFree ∧ ccId = ccId2_2 ∧
        ∃ (st1 : Pure.MallocngState) (gPos idx : Nat) (hvac : Pure.VacatedSlotState st1 gPos idx)
          (FGhost : SepProp),
          s = nontrivialFreeBupdV4Spec vg pl st1 gPos idx physB slotsB hvac FGhost) ∨
      (sym = lfCallUnlock ∧ ccId = ccId1_0 ∧ s = unlockNoopV4Spec) ∨
      (sym = lfCallErrno ∧ ccId = ccId0_1 ∧ ∃ tp : BitVec 64, s = errnoLocationV4Spec tp) ∨
      (sym = lfCallMunmap ∧ ccId = ccId2_1 ∧
        ∃ (uPtr : BitVec 64) (len : Nat), s = munmapVmaExactV4Spec vg uPtr len)
    callsInd := fun _ _ _ => False
  }
  have hSymCtx : envCtx.symAddr lfSymMallocContext = pl.atomAddr malloc_contextAtom.id := rfl
  have hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id := rfl
  have hSymLibc : envCtx.symAddr lfSymLibc = pl.symAddr "__libc" := rfl
  have hSymLock : envCtx.symAddr lfSymMallocLock = pl.atomAddr malloc_lockAtom.id := rfl
  have hLower := libc_free_v4_lower (onExit := onExit) hpl hcode_lf envCtx
    hSymCtx hSymSc hSymLibc hSymLock
    (fun sig s hsig hcall => by
      have hsig_eq : sig = CallSig.c 2 2 1568 .sysv := by
        rw [callConvToCallSig?_cc2_2] at hsig; exact Option.some.inj hsig.symm
      subst hsig_eq
      rcases hcall with ⟨_, _, st1, gPos, idx, hvac, FGhost, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact fnSpecAt_nontrivialFreeBupdV4Spec hpl hcode_nf hsc_ro hvac FGhost
      · cases h
      · cases h
      · cases h)
    (fun sig s hsig hcall => by
      have hsig_eq : sig = CallSig.c 1 0 1632 .sysv := by
        rw [callConvToCallSig?_cc1_0] at hsig; exact Option.some.inj hsig.symm
      subst hsig_eq
      rcases hcall with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · exact fnSpecAt_unlockNoopV4Spec deps hdeps_ctx
      · cases h
      · cases h)
    (fun sig s hsig hcall => by
      have hsig_eq : sig = CallSig.c 0 1 1632 .sysv := by
        rw [callConvToCallSig?_cc0_1] at hsig; exact Option.some.inj hsig.symm
      subst hsig_eq
      rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, tp, rfl⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · exact fnSpecAt_errnoLocationV4Spec deps hdeps_ctx tp
      · cases h)
    (fun sig s hsig hcall => by
      have hsig_eq : sig = CallSig.c 2 1 1632 .sysv := by
        rw [callConvToCallSig?_cc2_1] at hsig; exact Option.some.inj hsig.symm
      subst hsig_eq
      rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, uPtr, len, rfl⟩
      · cases h
      · cases h
      · cases h
      · exact fnSpecAt_munmapVmaExactV4Spec deps hdeps_ctx uPtr len)
    (fun _ _ _ hcall => by
      rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
  rw [hpl.sym_libc_free]
  refine ShallowHelpers.abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ _ =>
      ∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB)
    hstack
    (fun _ _ _ => Entails.rfl)
    hLower ?_
  intro rb ab _hab
  unfold wpFnTerm
  have hArgs10 : readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] := rfl
  rw [hArgs10]
  dsimp only [freeBlockOpenSpecAt]
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } libcFreeV4Fn ab _ _ _ 0 [.int .w64 rb.x0]
  refine Entails.trans
    (Q := ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        sepList (groupSepAt vg) st.groups ∗
        allocaRes libcFreeV4Fn.allocas ab))
    (by sep_perm) ?_
  apply pure_sepConj_elim_left; rintro ⟨hx0, hptr_nz, hinv⟩
  rw [hx0]
  unfold MallocngBlock
  refine Entails.trans
    (Q := (∃ₛ allocId info,
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = req⌝ ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToUninit ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        sepList (groupSepAt vg) st.groups ∗
        allocaRes libcFreeV4Fn.allocas ab))
    (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun allocId => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun info => ?_
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩
  refine Entails.trans
    (assert_pure_left (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
      (Entails.trans
        (Q := (ghostNatMapAuth γ st.allocTable ∗
            ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗
            ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            ptsToUninit ptr req ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            allocMetaStateSepAt vg pl st physB slotsB ∗
            sepList (groupSepAt vg) st.groups ∗
            allocaRes libcFreeV4Fn.allocas ab))
        (by sep_perm)
        (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup))) ?_
  apply pure_sepConj_elim_left; intro htbl
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, _hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off := by
    rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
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
  have hgrp_eq : groupSepAt vg (st.groups[gPos]'hgPos) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
       groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
       sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g) := by
    change groupSepAt vg g = _
    rw [groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]; ac_rfl
  let F_tail : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗ allocaRes libcFreeV4Fn.allocas ab
  have hRet :
      (freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F_tail) ⊢
      |==> (allocaRes libcFreeV4Fn.allocas ab ∗
        ∃ₛ aid : Nat, freeBlockOpenPostSepAt vg γ pl st ptr aid req retiredIds physB slotsB) :=
    Entails.trans
      (Q := allocaRes libcFreeV4Fn.allocas ab ∗
        freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB)
      (by dsimp only [F_tail]; sep_frame)
      (Entails.trans
        (sepConj_mono_right _ (freeBlockSlotOpenPostSepAt_to_open hgPos hidx hsl hptr))
        (bupd_intro _))
  rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, hgrp_eq]
  unfold allocMetaStateSepAt
  -- 1. Blocks `0 -> 38` (`get_meta`, `get_stride`, IB canaries):
  refine Entails.trans (by sep_perm)
    (wp_libc_free_validate_0_to_38 (vg := vg) (pl := pl)
      (F := ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ErrnoOwn ∗ physMem physB ∗ vaSlotsAt vg slotsB ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        ptsToUninit ptr req ∗
        allocaRes libcFreeV4Fn.allocas ab)
      hSymCtx hSymSc hinv hgPos hidx hsl hptr hptr_nz hptr_al ?_)
  -- 2. Blocks `38 -> 47 / 50` (vacate header + fast path, or slow path handoff):
  refine Entails.trans (by unfold allocMetaStateSepAt; dsimp only [F_tail]; sep_perm)
    (wp_libc_free_fast_38 (vg := vg) (γ := γ) (pl := pl) (info := info)
      (retiredIds := retiredIds) (physB := physB) (slotsB := slotsB) (F := F_tail)
      hSymLibc hinv hgPos hidx hsl hptr hRet ?_)
  -- 3. Blocks `50 -> 51 -> 47 / 52 -> 47` (`nontrivial_free`, `__unlock`, conditional `munmap`):
  exact wp_libc_free_slow_50_at (vg := vg) (γ := γ) (pl := pl) (info := info)
    (retiredIds := retiredIds) (physB := physB) (slotsB := slotsB) (F := F_tail)
    hSymLibc hSymLock hinv hgPos hidx hsl hptr
    (fun hvac => Or.inl ⟨rfl, rfl, _, _, _, hvac, _, rfl⟩)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (fun tp' => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, tp', rfl⟩)))
    (fun uPtr len => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, uPtr, len, rfl⟩)))
    hRet

/-- Core (non-`mremap`) granularity-parameterized open-state non-null `__libc_free(ptr)` proof. -/
theorem step_free_nonnull_0_core_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 : MachineRegs} {st : Pure.MallocngState}
    {ptr : BitVec 64} {req physB slotsB : Nat}
    {retiredIds : List Nat}
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hinv : Pure.MallocngStateInv st)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr) (hptr_nz : ptr ≠ 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsToUninit ptr req ∗
        MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        sepList (groupSepAt vg) st.groups)
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB)) := by
  have hOk := libc_free_block_open_core_ok_at (vg := vg) (γ := γ) hpl deps hcode_lf hcode_nf
    hsc_ro hnl0 hdeps_ctx ptr req st retiredIds physB slotsB 1680 (Nat.le_refl 1680)
  rw [hpl.sym_libc_free] at hOk
  refine Reaches.mono_pre ?_ (hOk rb0 1680 hsp0 (Nat.le_refl 1680))
  dsimp only [freeBlockOpenSpecAt]
  have hp : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0_in, hptr_nz, hinv⟩
  sep_frame

/-- Full granularity-parameterized open-state non-null `__libc_free(ptr)` proof (`ptr ≠ 0#64`). -/
theorem step_free_nonnull_0_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {rb0 : MachineRegs} {st : Pure.MallocngState}
    {ptr : BitVec 64} {req physB slotsB : Nat}
    {retiredIds : List Nat}
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hinv : Pure.MallocngStateInv st)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr) (hptr_nz : ptr ≠ 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsToUninit ptr req ∗
        MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        sepList (groupSepAt vg) st.groups)
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB)) :=
  step_free_nonnull_0_core_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    hinv hsp0 hx0_in hptr_nz

/-- Full `.gib64` open-state non-null `__libc_free(ptr)` proof (`ptr ≠ 0#64`). -/
theorem step_free_nonnull_0 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {rb0 : MachineRegs} {st : Pure.MallocngState}
    {ptr : BitVec 64} {req physB slotsB : Nat}
    {retiredIds : List Nat}
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hinv : Pure.MallocngStateInv st)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr) (hptr_nz : ptr ≠ 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsToUninit ptr req ∗
        MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSep pl st physB slotsB ∗
        sepList groupSep st.groups)
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSep γ pl st ptr allocId req retiredIds physB slotsB)) := by
  simpa only [allocMetaStateSepAt_gib64, groupSepAt_gib64, freeBlockOpenPostSepAt_gib64] using
    step_free_nonnull_0_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0
      hdeps_ctx hinv hsp0 hx0_in hptr_nz

/-- Granularity-parameterized open-state `AbiCallOk` for `__libc_free(ptr)` (`ptr ≠ 0#64`). -/
theorem libc_free_block_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  libc_free_block_open_core_ok_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req st retiredIds physB slotsB stackNeed hstack

/-- Core granularity-parameterized open-state `AbiCallOk` for `free(ptr)` (`ptr ≠ 0#64`). -/
theorem free_block_open_core_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  free_wrap_v4_x0_only hpl hcode_wrap
    (fun rb => by
      dsimp only [freeBlockOpenSpecAt]
      refine Entails.trans
        (Q := allocMetaStateSepAt vg pl st physB slotsB ∗
          (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
            ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
            ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            sepList (groupSepAt vg) st.groups))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ allocMetaStateSepAt_dup_tpidr) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun tp => by sep_perm)
    (fun _ _ h => by dsimp only [freeBlockOpenSpecAt]; rw [h])
    (fun _ _ _ _ => rfl)
    (libc_free_block_open_core_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req st retiredIds physB slotsB stackNeed hstack)

/-- Granularity-parameterized open-state `AbiCallOk` for `free(ptr)` (`ptr ≠ 0#64`). -/
theorem free_block_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  free_block_open_core_ok_at hpl deps.toCore hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req st retiredIds physB slotsB stackNeed hstack

/-- Symbol-level open-state `AbiCallOk` for `__libc_free(ptr)` on `.gib64` (`ptr ≠ 0#64`). -/
theorem libc_free_block_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpec γ pl ptr req st retiredIds physB slotsB stackNeed) := by
  simpa only [freeBlockOpenSpecAt_gib64] using
    libc_free_block_open_ok_at (vg := .gib64) (γ := γ) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req st retiredIds physB slotsB stackNeed hstack

/-- Symbol-level open-state `AbiCallOk` for `free(ptr)` on `.gib64` (`ptr ≠ 0#64`). -/
theorem free_block_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockOpenSpec γ pl ptr req st retiredIds physB slotsB stackNeed) := by
  simpa only [freeBlockOpenSpecAt_gib64] using
    free_block_open_ok_at (vg := .gib64) (γ := γ) hpl deps.toAtGib64 hcode_wrap hcode_lf hcode_nf
      hsc_ro hnl0 hdeps_ctx ptr req st retiredIds physB slotsB stackNeed hstack

/-! ## Predicate-Parameterized (`MallocngHeapPAt vg`) `free` Contracts -/

/-- Core granularity-parameterized `__libc_free(ptr)` on a non-null block stepping
    `MallocngHeapPAt vg P → MallocngHeapPAt vg Q`. -/
theorem libc_free_block_pq_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame)
    fun ⟨hx0, hptr_nz⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := libc_free_block_open_core_ok_at (vg := vg) (γ := γ) hpl deps hcode_lf hcode_nf
    hsc_ro hnl0 hdeps_ctx ptr req st retiredIds (physAvail + pe) (slotsAvail + se)
    1680 (by decide) rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [freeBlockOpenSpecAt]
    unfold allocMetaStateSepAt
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hptr_nz, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockOpenSpecAt]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSepAt
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st2 => sepExists_elim fun unmapPages => ?_
    refine pure_sepConj_elim_left fun ⟨hsl, hptr_eq, hpost⟩ => ?_
    have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
    let pe' := pe + (unmapPages * 4096 - Pure.freePhysRefund req)
    let se' := se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)
    have hp_eq : (physAvail + pe) + unmapPages * 4096 = (physAvail + Pure.freePhysRefund req) + pe' := by
      dsimp only [pe']; omega
    have hs_eq : (slotsAvail + se) + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0) = slotsAvail + se' := by
      dsimp only [se']; omega
    have hcap' : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + Pure.freePhysRefund req) + pe' ≤ maxHeapPhysInit vg := by
      have := hpost.meta_next.1
      have := hpost.phys_sum
      dsimp only [pe']; omega
    have hQ' := hfree st st2 pe se gPos idx allocId off unmapPages hgPos hidx hinv hcap hP
      hsl hptr_eq hpost
    rw [hp_eq, hs_eq]
    unfold allocMetaStateSepAt MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st2)
    refine Entails.trans ?_ (sepExists_intro _ pe')
    refine Entails.trans ?_ (sepExists_intro _ se')
    refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
    exact pure_sepConj_intro_left ⟨hpost.inv, hcap', hQ'⟩ (by sep_frame)

/-- Granularity-parameterized `__libc_free(ptr)` on a non-null block stepping
    `MallocngHeapPAt vg P → MallocngHeapPAt vg Q`, matching `Realloc.lean`'s `h_free`. -/
theorem libc_free_block_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  libc_free_block_pq_core_sym_ok_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req physAvail slotsAvail hfree

/-- Core granularity-parameterized `free(ptr)` on a non-null block stepping `P → Q`. -/
theorem free_block_pq_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  free_wrap_v4_x0_only hpl hcode_wrap
    (fun rb => by
      dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
      refine Entails.trans
        (Q := MallocngHeapPAt vg P γ pl physAvail slotsAvail ∗
          (⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ mallocngHeapPAt_dup_tpidr) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun tp => by sep_perm)
    (fun _ _ h => by dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]; rw [h])
    (fun _ _ _ _ => rfl)
    (libc_free_block_pq_core_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail hfree)

/-- Granularity-parameterized `free(ptr)` on a non-null block stepping `P → Q`. -/
theorem free_block_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  free_block_pq_core_sym_ok_at hpl deps.toCore hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req physAvail slotsAvail hfree

/-- Granularity-parameterized `__libc_free(NULL)` over `MallocngHeapPAt vg P`, verified in ProofLib V4. -/
theorem libc_free_null_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeapPAt vg P γ pl) physAvail slotsAvail 1680) := by
  let envCtx : Arm64EnvCtx := {
    symAddr := fun sym =>
      if sym = lfSymMallocContext then pl.atomAddr malloc_contextAtom.id
      else if sym = lfSymSizeClasses then pl.atomAddr malloc_size_classesAtom.id
      else if sym = lfSymLibc then pl.symAddr "__libc"
      else if sym = lfSymMallocLock then pl.atomAddr malloc_lockAtom.id
      else 0#64
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  have hLower := libc_free_v4_lower (onExit := onExit) hpl hcode_lf envCtx rfl rfl rfl rfl
    (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
  rw [hpl.sym_libc_free]
  refine ShallowHelpers.abiCallOk_of_v4_noTpidrWith_rb
    (post := fun _ _ => MallocngHeapPAt vg P γ pl physAvail slotsAvail)
    (Nat.le_refl 1680)
    (fun _ _ _ => Entails.rfl)
    hLower ?_
  intro rb ab _hab
  unfold wpFnTerm
  have hArgs10 : readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] := rfl
  rw [hArgs10]
  dsimp only [freeNullBudgetSpec]
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } libcFreeV4Fn ab _ _ _ 0 [.int .w64 rb.x0]
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro hx0
  rw [hx0]
  exact wp_libc_free_null (Entails.trans (by sep_perm) (bupd_intro _))

/-- Granularity-parameterized `free(NULL)` over `MallocngHeapPAt vg P`. -/
theorem free_null_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec (MallocngHeapPAt vg P γ pl) physAvail slotsAvail 1680) :=
  free_wrap_v4_x0_only hpl hcode_wrap
    (fun rb => by
      dsimp only [freeNullBudgetSpec]
      refine Entails.trans (sepConj_mono_right _ mallocngHeapPAt_dup_tpidr) ?_
      rw [sepExists_sepConj_right]
      exact sepExists_mono fun tp => by sep_perm)
    (fun _ _ h => by dsimp only [freeNullBudgetSpec]; rw [h])
    (fun _ _ _ _ => rfl)
    (libc_free_null_p_sym_ok_at hpl hcode_lf physAvail slotsAvail)

/-- Core unified `__libc_free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem libc_free_p_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBudgetSpec]
  have hpre_or :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        (MallocngHeapPAt vg P γ pl physAvail slotsAvail ∗
          ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝) ∨ₛ
            (∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
              ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req)))) ⊢
      ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail)) ∨ₛ
        ((∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
            ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail))) := by
    rw [← sepOr_sepConj_left]
    sep_perm
  refine Reaches.mono_pre hpre_or (Reaches.or_left ?_ ?_)
  · refine Reaches.assert_pure (φ := rb0.x0 = 0#64 ∧ refund = 0) (by sep_frame)
      fun ⟨hx0, href0⟩ => ?_
    subst href0; rw [Nat.add_zero]
    have hnull := libc_free_null_p_sym_ok_at (vg := vg) (onExit := onExit) (P := P) (γ := γ)
      hpl hcode_lf physAvail slotsAvail rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hnull
    dsimp only [freeNullBudgetSpec]; sep_frame
  · simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun req => ?_
    refine Reaches.assert_pure (φ := rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req) (by sep_frame)
      fun ⟨hne, href⟩ => ?_
    subst href
    have hblk := libc_free_block_pq_core_sym_ok_at (vg := vg) (P := P) (Q := P) (γ := γ)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx rb0.x0 req physAvail slotsAvail
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx =>
        hfree rb0.x0 req st st2 pe se gPos idx allocId off unmapPages hgPos hidx hne)
      rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hblk
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    have hp : rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64 := ⟨rfl, hne⟩
    sep_frame

/-- Unified `__libc_free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem libc_free_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  libc_free_p_core_sym_ok_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    refund physAvail slotsAvail hfree

/-- Core unified `free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem free_p_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_wrap_v4_x0_only hpl hcode_wrap
    (fun rb => by
      dsimp only [freeBudgetSpec]
      refine Entails.trans (sepConj_mono_left _ mallocngHeapPAt_dup_tpidr) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun tp => by sep_perm)
    (fun _ _ h => by dsimp only [freeBudgetSpec]; rw [h])
    (fun _ _ _ _ => rfl)
    (libc_free_p_core_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      refund physAvail slotsAvail hfree)

/-- Unified `free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem free_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_p_core_sym_ok_at hpl deps.toCore hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    refund physAvail slotsAvail hfree

/-! ## `MallocngHeapAt vg` (`_at`) & `.gib64` (`@[fn_spec]`) `free` Contracts -/

/-- Granularity-parameterized `AbiCallOk` for `__libc_free(p)` (`freeBudgetSpec`). -/
theorem libc_free_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_free_p_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    refund physAvail slotsAvail (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Granularity-parameterized `AbiCallOk` for `__libc_free(ptr)` (`freeBlockBudgetSpec`). -/
theorem libc_free_block_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_free_block_pq_sym_ok_at (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True)
    hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Granularity-parameterized `AbiCallOk` for `__libc_free(NULL)` (`freeNullBudgetSpec`). -/
theorem libc_free_null_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (_hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (_hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (_hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeapAt vg γ pl) physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_free_null_p_sym_ok_at (P := fun _ _ _ _ _ => True) hpl hcode_lf physAvail slotsAvail

/-- Granularity-parameterized `AbiCallOk` for `free(p)` (`freeBudgetSpec`). -/
theorem free_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact free_p_sym_ok_at hpl deps hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    refund physAvail slotsAvail (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Granularity-parameterized `AbiCallOk` for `free(ptr)` (`freeBlockBudgetSpec`). -/
theorem free_block_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact free_block_pq_sym_ok_at (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True)
    hpl deps hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Granularity-parameterized `AbiCallOk` for `free(NULL)` (`freeNullBudgetSpec`). -/
theorem free_null_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (_hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (_hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (_hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec (MallocngHeapAt vg γ pl) physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact free_null_p_sym_ok_at (P := fun _ _ _ _ _ => True) hpl hcode_wrap hcode_lf physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `__libc_free(p)` (`freeBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "__libc_free"]
theorem libc_free_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    libc_free_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      refund physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `__libc_free(ptr)` on a non-null block (`freeBlockBudgetSpec`,
    `stackNeed := 1680`), matching `Realloc.lean`'s `h_free` hypothesis directly. -/
@[fn_spec "__libc_free"]
theorem libc_free_block_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    libc_free_block_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `__libc_free(NULL)` (`freeNullBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "__libc_free"]
theorem libc_free_null_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeap γ pl) physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    libc_free_null_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `free(p)` (`freeBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "free"]
theorem free_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    free_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      refund physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `free(ptr)` on a non-null block (`freeBlockBudgetSpec`,
    `stackNeed := 1680`). -/
@[fn_spec "free"]
theorem free_block_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    free_block_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_wrap hcode_lf hcode_nf hsc_ro hnl0
      hdeps_ctx ptr req physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `free(NULL)` (`freeNullBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "free"]
theorem free_null_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec (MallocngHeap γ pl) physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    free_null_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_wrap hcode_lf hcode_nf hsc_ro hnl0
      hdeps_ctx physAvail slotsAvail

end

end VerifiedLibraries.Mallocng
