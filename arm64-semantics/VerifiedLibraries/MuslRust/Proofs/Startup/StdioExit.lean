/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import VerifiedLibraries.MuslRust.Proofs.V4.StartupExitV4
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Generated.OflLockDecomp
import VerifiedLibraries.MuslRust.Generated.CloseFileNullDecomp
import VerifiedLibraries.MuslRust.Generated.CloseFileDecomp

/-!
# MuslRust Stdio Shutdown Proofs (`VerifiedLibraries.MuslRust.Proofs.Startup.StdioExit`)

Verifies GCC-compiled musl stdio shutdown routines used by `exit` via ProofLib V4 (`StartupExitV4`):
1. `__ofl_lock` (`ofl_lockAtom`): acquires `ofl_lock` via single-threaded `__lock` (`lockNoopSpec`)
   and returns `ofl_head` (`pl.atomAddr ofl_headAtom.id`).
2. `close_file` (`close_fileAtom`):
   - `closeFileNullSpec` (`f == NULL` fast return in 2 instructions, `stackNeed := 0`),
   - `closeFileUntouchedSpec` (`f != NULL` with `lock < 0`, `wpos == wbase`, `rpos == rend`,
     as satisfied by an untouched `__stderr_FILE`, `stackNeed := 32`).
3. `__stdio_exit` / `__stdio_exit_needed` (`stdio_exitAtom`): locks empty `ofl_head == NULL`,
   closes null `*__stdin_used` and `*__stdout_used`, restores its 32-byte frame, and tail-calls
   `close_file` on untouched `*__stderr_used` (`stackNeed := 48`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.OflLockDecomp
open VerifiedLibraries.MuslRust.Generated.CloseFileNullDecomp
open VerifiedLibraries.MuslRust.Generated.CloseFileDecomp

/-! ## Private V4 Helpers -/

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a :=
  AtomSep.pageOf_add_lo12Mask a

private theorem leBytes64_zero : Arm64.leBytes64 0#64 = List.replicate 8 0#8 := by decide

private theorem leBytes32_neg1 :
    Arm64.leBytes32 0xffffffff#32 = [0xff#8, 0xff#8, 0xff#8, 0xff#8] := by decide

private theorem readSlice_sub {bs : List (BitVec 8)} {off len subOff subLen : Nat}
    (hsub : subOff + subLen ≤ len) :
    AtomSep.Pure.readSlice bs (off + subOff) subLen =
      AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off len) subOff subLen := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem abiCallOk_absorb_ctx_pers {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx P : SepProp} [SepPersistent ctx]
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx { stackNeed := 0, pre := fun _ => P, post := fun _ _ => P }) :
    AbiCallOk onExit entry ctx { stackNeed := 0, pre := fun _ => emp, post := fun _ _ => emp } := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hDup : ctx ⊢ ctx ∗ P :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hP)
  refine Reaches.conseq ?_ (fun pc' => ?_) (hok rb cap hsp hcap)
  · refine Entails.trans (sepConj_mono_left _ hDup) ?_
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact affine_elim P

private def lockNoopV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun _ => emp
  post := fun _ rets => ⌜rets = []⌝

private def oflLockV4Spec (pl : LinkPlacement) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => emp
  post := fun _ rets => ⌜rets = [.int .w64 (pl.atomAddr ofl_headAtom.id)]⌝

private def closeFileNullV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun args => ⌜args = [.int .w64 0#64]⌝
  post := fun _ rets => ⌜rets = []⌝

private def closeFileUntouchedV4Spec (fPtr : BitVec 64) (dq : Dfrac)
    (fileBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 2
  pre := fun args => ⌜args = [.int .w64 fPtr]⌝ ∗ ptsTo fPtr dq fileBs
  post := fun _ rets => ⌜rets = []⌝ ∗ ptsTo fPtr dq fileBs

/-! ## 1. `__ofl_lock` (`ofl_lockAtom`) -/

public section

/-- Persistent context for `__ofl_lock`: code atom plus persistent `libc.need_locks == 0` byte. -/
@[expose] def oflLockRustCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded ofl_lockAtom pl ∗ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]

instance instSepPersistentOflLockRustCtx (pl : LinkPlacement) :
    SepPersistent (oflLockRustCtx pl) := by unfold oflLockRustCtx; infer_instance

/-- Extract `ptsTo (libcAddr + 3#64) .discarded [0#8]` from `LibcPostInitCtx libcAddr auxvPtr`. -/
theorem libcPostInitCtx_need_locks_zero {libcAddr auxvPtr : BitVec 64} {secureByte : BitVec 8} :
    LibcPostInitCtx libcAddr auxvPtr secureByte ⊢ ptsTo (libcAddr + 3#64) .discarded [0#8] := by
  unfold LibcPostInitCtx
  refine Entails.trans (sepConj_elim_left _ _) ?_
  have hsub := ptsTo_discarded_subslice (base := libcAddr + 2#64)
    (bs := [secureByte, 0#8]) (off := 1) (len := 1) (by simp) (by simp)
  have haddr : (libcAddr + 2#64) + BitVec.ofNat 64 1 = libcAddr + 3#64 := by
    rw [BitVec.add_assoc]; rfl
  simpa [haddr] using hsub

/-- AAPCS64 contract for `__ofl_lock`: returns `&ofl_head` in `x0` (`stackNeed := 16`). -/
@[expose] def oflLockRustSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = pl.atomAddr ofl_headAtom.id⌝

#derive_abi_frames oflLockRustSpec

theorem ofl_lock_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ oflLockRustCtx pl) (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.atomAddr ofl_lockAtom.id) ctx (oflLockRustSpec pl) := by
  have hCode : ctx ⊢ CodeAtomLoaded ofl_lockAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hNeed : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (sepConj_elim_right _ _)
  have hLockEmp : AbiCallOk onExit (pl.symAddr "__lock") ctx
      { stackNeed := 0, pre := fun _ => emp, post := fun _ _ => emp } :=
    abiCallOk_absorb_ctx_pers hNeed hlock
  let lockCalleeV4 : V4CallSpec SepProp := { lockNoopV4Spec with cc := 1 }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 0 then pl.atomAddr ofl_ofl_lockAtomId
        else if s == 2 then pl.atomAddr ofl_headAtomId
        else 0#64
      calls := fun sym cc spec => sym = 1 ∧ cc = 1 ∧ spec = lockCalleeV4
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded ofl_lockAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ ofl_lockAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x10 := by decide
    rw [hall r hr hk]; exact hven_lock
  have hLower := oflLock_lowerSound onExit pl ctx envCtx hCode hVen
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [oflLock_hints, List.mem_singleton] at hMem
      subst hMem
      change some cc1_0 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc1_0] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc1_0) (stackNeed := 0) (sig := CallSig.c 1 0 0 .sysv)
          rfl rfl (Nat.le_refl _) (fun _ => Entails.refl _)
          (fun _ _ => pure_intro rfl) hLockEmp)
    (fun desc hMem => by
      simp only [oflLock_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;>
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, envCtx])
  have hAlloc : oflLock_l2.allocas = [] := by
    rw [oflLock_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas hAlloc (v4Spec := { oflLockV4Spec pl with cc := 0 })
    (Nat.le_refl 16)
    (fun _ => Entails.refl _)
    (fun _ rb' => by
      change ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (pl.atomAddr ofl_headAtom.id)]⌝ ⊢
        ⌜rb'.x0 = pl.atomAddr ofl_headAtom.id⌝
      refine pure_elim fun h => ?_
      have h' : rb'.x0 = pl.atomAddr ofl_headAtom.id := by injection h with h1; injection h1
      exact pure_intro h')
    hLower fun args ab => ?_
  dsimp only [oflLockV4Spec]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := lockCalleeV4)
    ⟨rfl, rfl, rfl⟩ (F := emp) (Entails.of_eq (sepConj_emp _).symm) fun rets => ?_
  dsimp only [lockCalleeV4, lockNoopV4Spec]
  refine pure_sepConj_elim_left fun hRets => ?_
  subst hRets
  wp_erased_steps
  exact pure_intro rfl

@[fn_spec "__ofl_lock"]
theorem ofl_lock_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hsym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hctx : ctx ⊢ oflLockRustCtx pl) (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx (oflLockRustSpec pl) := by
  rw [hsym]; exact ofl_lock_atom_ok hctx hven_lock hlock

/-! ## 2. `close_file` (`close_fileAtom`): Null & Untouched `FILE` Contracts -/

/-- Null-pointer contract for `close_file(NULL)`: immediate 2-instruction return (`stackNeed := 0`). -/
@[expose] def closeFileNullSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = 0#64⌝
  post := fun _ _ => emp

#derive_abi_frames closeFileNullSpec

theorem close_file_null_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded close_fileAtom pl) :
    AbiCallOk onExit (pl.atomAddr close_fileAtom.id) ctx closeFileNullSpec := by
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded close_fileAtom closeFileNull_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => ?_)
    have hnone : ∀ r ∈ close_fileAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset closeFileNull_hints r.offset → False := by
      unfold isLiveAtomOffset; decide
    exact False.elim (hnone r hr hk hl)
  have hLower := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := closeFileNull_l2)
    (fnLo := closeFileNull_l1) (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx) closeFileNull_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit close_fileAtom pl ctx
      closeFileNull_ccTable closeFileNull_cc closeFileNull_hints closeFileNull_l1 envCtx
      rfl (fun _ h => h) (by decide) hcode hVenLive closeFileNull_atom_ok
      (fun d _ _ _ hd _ _ _ => by simp [closeFileNull_hints] at hd))
  have hAlloc : closeFileNull_l2.allocas = [] := by
    rw [closeFileNull_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas hAlloc (v4Spec := { closeFileNullV4Spec with cc := 0 })
    (Nat.le_refl 0)
    (fun rb => by
      change ⌜rb.x0 = 0#64⌝ ⊢ ⌜[Val.int .w64 rb.x0] = [Val.int .w64 0#64]⌝
      exact pure_elim fun h => pure_intro (by rw [h]))
    (fun _ _ => pure_elim fun _ => Entails.refl emp)
    hLower fun args ab => ?_
  dsimp only [closeFileNullV4Spec]
  refine pure_elim fun hArgs => ?_
  subst hArgs
  wp_erased_enter
  wp_erased_steps
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_erased_enter
  wp_erased_steps
  wp_erased_term
  exact pure_intro rfl

/-- Byte-slice invariant for an untouched musl `FILE` struct (such as initial `__stderr_FILE`). -/
@[expose] def UntouchedFileBytes (fileBs : List (BitVec 8)) : Prop :=
  fileBs.length = 232 ∧
  AtomSep.Pure.readSlice fileBs 0x08 16 = List.replicate 16 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x28 8 = List.replicate 8 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x38 8 = List.replicate 8 0#8 ∧
  AtomSep.Pure.readSlice fileBs 0x8c 4 = [0xff#8, 0xff#8, 0xff#8, 0xff#8]

/-- Contract for `close_file(fPtr)` on a non-null untouched `FILE` (`stackNeed := 32`). -/
@[expose] def closeFileUntouchedSpec (fPtr : BitVec 64) (dq : Dfrac) (fileBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = fPtr⌝ ∗ ptsTo fPtr dq fileBs
  post := fun _ _ => ptsTo fPtr dq fileBs

#derive_abi_frames closeFileUntouchedSpec

theorem close_file_untouched_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded close_fileAtom pl)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs) :
    AbiCallOk onExit (pl.atomAddr close_fileAtom.id)
      ctx (closeFileUntouchedSpec fPtr dq fileBs) := by
  rcases huntouched with ⟨hlen, hr08, hr28, hr38, hr8c⟩
  have hr08a : AtomSep.Pure.readSlice fileBs 0x08 8 = Arm64.leBytes64 0#64 := by
    have h := readSlice_sub (bs := fileBs) (off := 0x08) (len := 16) (subOff := 0) (subLen := 8) (by omega)
    rw [Nat.add_zero, hr08] at h
    rw [h, leBytes64_zero]; decide
  have hr10 : AtomSep.Pure.readSlice fileBs 0x10 8 = Arm64.leBytes64 0#64 := by
    have h := readSlice_sub (bs := fileBs) (off := 0x08) (len := 16) (subOff := 8) (subLen := 8) (by omega)
    rw [hr08] at h
    rw [h, leBytes64_zero]; decide
  have hr28' : AtomSep.Pure.readSlice fileBs 0x28 8 = Arm64.leBytes64 0#64 := by
    rw [hr28, leBytes64_zero]
  have hr38' : AtomSep.Pure.readSlice fileBs 0x38 8 = Arm64.leBytes64 0#64 := by
    rw [hr38, leBytes64_zero]
  have hr8c' : AtomSep.Pure.readSlice fileBs 0x8c 4 = Arm64.leBytes32 0xffffffff#32 := by
    rw [hr8c, leBytes32_neg1]
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded close_fileAtom closeFile_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => ?_)
    have hnone : ∀ r ∈ close_fileAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset closeFile_hints r.offset → False := by
      unfold isLiveAtomOffset; decide
    exact False.elim (hnone r hr hk hl)
  have hLower := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := closeFile_l2)
    (fnLo := closeFile_l1) (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx) closeFile_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit close_fileAtom pl ctx
      closeFile_ccTable closeFile_cc closeFile_hints closeFile_l1 envCtx
      rfl (fun _ h => h) (by decide) hcode hVenLive closeFile_atom_ok
      (fun d _ _ _ hd _ _ _ => by simp [closeFile_hints] at hd))
  have hAlloc : closeFile_l2.allocas = [] := by
    rw [closeFile_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas hAlloc
    (v4Spec := { closeFileUntouchedV4Spec fPtr dq fileBs with cc := 0 }) (Nat.le_refl 32)
    (fun rb => by
      change ⌜rb.x0 = fPtr⌝ ∗ ptsTo fPtr dq fileBs ⊢
        ⌜[Val.int .w64 rb.x0] = [Val.int .w64 fPtr]⌝ ∗ ptsTo fPtr dq fileBs
      exact sepConj_mono_left _ (pure_elim fun h => pure_intro (by rw [h])))
    (fun _ _ => sepConj_elim_right _ _)
    hLower fun args ab => ?_
  dsimp only [closeFileUntouchedV4Spec]
  refine pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  refine Entails.trans (shallow_ptsTo_noWrap fPtr dq fileBs) (pure_sepConj_elim_left fun hNw => ?_)
  let st : MemState := memStateSingleImmut dq fPtr fileBs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq fPtr fileBs
  have hLoadVal : ∀ (w : MemW) (off : Nat),
      st.loadVal w ⟨0, off, w.bytes⟩ = Val.decodeLE w (AtomSep.Pure.readSlice fileBs off w.bytes) :=
    fun _ _ => rfl
  refine Entails.trans
    (Entails.of_eq (show ptsTo fPtr dq fileBs = Shallow.interp (L := arm64V4Arch.logic) st ∗ emp by
      rw [sepConj_emp, memStateSingleImmut_interp_eq])) ?_
  -- Block 0: `cbz x0, 0x80` (not taken since `fPtr ≠ 0#64`)
  wp_erased_enter
  wp_erased_steps
  wp_erased_term
  rw [beq_false_of_ne hf_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1: load `lock` at `fPtr + 0x8c` (`0xffffffff#32`), `tbz w1, #31` not taken
  wp_erased_enter
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0x8c)
    rfl hNw hWs (by simp [envGet]) (by change 0x8c + 4 ≤ fileBs.length; omega) ?_
  rw [hLoadVal, hr8c', val_decodeLE_w32]
  wp_erased_steps
  wp_erased_term
  simp only [show (((0xffffffff#32).zeroExtend 64 &&& 0x80000000#64) == 0#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  -- Block 2: load `wpos` (`+0x28`) and `wbase` (`+0x38`), both `0#64` → equal → block 4
  wp_erased_enter
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0x28)
    rfl hNw hWs (by simp [envGet]) (by change 0x28 + 8 ≤ fileBs.length; omega) ?_
  rw [hLoadVal, hr28', val_decodeLE_w64]
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0x38)
    rfl hNw hWs (by simp [envGet]) (by change 0x38 + 8 ≤ fileBs.length; omega) ?_
  rw [hLoadVal, hr38', val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 4: load `rpos` (`+0x08`) and `rend` (`+0x10`), both `0#64` → equal → block 7
  wp_erased_enter
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0x08)
    rfl hNw hWs (by simp [envGet]) (by change 0x08 + 8 ≤ fileBs.length; omega) ?_
  rw [hLoadVal, hr08a, val_decodeLE_w64]
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0x10)
    rfl hNw hWs
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        BitVec.zero_or]
      rw [BitVec.add_assoc]; rfl)
    (by change 0x10 + 8 ≤ fileBs.length; omega) ?_
  rw [hLoadVal, hr10, val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 7: `ret`
  wp_erased_enter
  wp_erased_steps
  wp_erased_term
  rw [sepConj_emp, memStateSingleImmut_interp_eq]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

@[fn_spec "close_file"]
theorem close_file_untouched_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hsym : pl.symAddr "close_file" = pl.atomAddr close_fileAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded close_fileAtom pl)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs) :
    AbiCallOk onExit (pl.symAddr "close_file")
      ctx (closeFileUntouchedSpec fPtr dq fileBs) := by
  rw [hsym]; exact close_file_untouched_atom_ok hcode hf_ne huntouched

/-! ## 3. `__stdio_exit` / `__stdio_exit_needed` (`stdio_exitAtom`) -/

/-- Persistent context for `__stdio_exit` (`stdio_exitAtom`, `ofl_lockAtom`, `close_fileAtom`,
    and persistent `libc.need_locks == 0`). -/
@[expose] def stdioExitRustCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdio_exitAtom pl ∗
  CodeAtomLoaded close_fileAtom pl ∗
  oflLockRustCtx pl

instance instSepPersistentStdioExitRustCtx (pl : LinkPlacement) :
    SepPersistent (stdioExitRustCtx pl) := by
  unfold stdioExitRustCtx
  infer_instance

/-- Writable/read-only stdio globals consumed and preserved by `__stdio_exit` when no files were
    opened beyond untouched `stderr`: empty `ofl_head`, null `__stdin_used` / `__stdout_used`,
    and `__stderr_used` pointing to an untouched `FILE` at `fPtr`. -/
@[expose] def StdioExitUntouchedGlobals (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) : SepProp :=
  ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
  ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
  ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
  ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
  ptsTo fPtr dqFile fileBs

/-- AAPCS64 contract for `__stdio_exit` / `__stdio_exit_needed` (`stackNeed := 48`). -/
@[expose] def stdioExitRustSpec (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs
  post := fun _ _ =>
    StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs

#derive_abi_frames stdioExitRustSpec

end -- public section

private def stdioExitV4Spec (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs
  post := fun _ _ => StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs

private instance stdioExitV4Spec_pre_noTpidr (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((stdioExitV4Spec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs).pre args) := by
  dsimp only [stdioExitV4Spec, StdioExitUntouchedGlobals]; infer_instance

private instance stdioExitV4Spec_post_noTpidr (pl : LinkPlacement)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((stdioExitV4Spec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs).post args rets) := by
  dsimp only [stdioExitV4Spec, StdioExitUntouchedGlobals]; infer_instance

public section

theorem stdio_exit_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    (hctx : ctx ⊢ stdioExitRustCtx pl)
    (hofl_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (_hndef_stdin : pl.undefWeak "__stdin_used" = false)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (_hndef_stdout : pl.undefWeak "__stdout_used" = false)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (_hndef_stderr : pl.undefWeak "__stderr_used" = false)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.atomAddr stdio_exitAtom.id) ctx
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
  have hcode_self : ctx ⊢ CodeAtomLoaded stdio_exitAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hcode_cf : ctx ⊢ CodeAtomLoaded close_fileAtom pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hofl_ctx : ctx ⊢ oflLockRustCtx pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hofl_call : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx (oflLockRustSpec pl) :=
    ofl_lock_sym_ok hofl_sym hofl_ctx hven_lock hlock
  have hcf_null : AbiCallOk onExit (pl.atomAddr close_fileAtom.id) ctx closeFileNullSpec :=
    close_file_null_atom_ok hcode_cf
  have hcf_untouched : AbiCallOk onExit (pl.atomAddr close_fileAtom.id) ctx
      (closeFileUntouchedSpec fPtr dqFile fileBs) :=
    close_file_untouched_atom_ok hcode_cf hf_ne huntouched
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 10 then pl.symAddr "__stdin_used"
        else if s == 11 then pl.symAddr "__stdout_used"
        else if s == 12 then pl.symAddr "__stderr_used"
        else 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = oflLockV4Spec pl) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = closeFileNullV4Spec) ∨
        (sym = 2 ∧ cc = 2 ∧ spec = closeFileUntouchedV4Spec fPtr dqFile fileBs)
      callsInd := fun _ _ _ => False }
  have hLower := stdio_exit_noLoop_lower_l2 (onExit := onExit) pl ctx envCtx hcode_self
    hven_ofl hven_c1 hven_c2 hven_c3 rfl rfl rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc0_1) (stackNeed := 16) (sig := CallSig.c 0 1 16 .sysv)
          rfl rfl (Nat.le_refl _) (fun _ => Entails.refl _)
          (fun _ rb' => by
            change ⌜rb'.x0 = pl.atomAddr ofl_headAtom.id⌝ ⊢
              ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (pl.atomAddr ofl_headAtom.id)]⌝
            exact pure_elim fun h => pure_intro (by rw [h]))
          hofl_call
      · cases h0
      · cases h0)
    (by
      intro spec hcall
      rcases hcall with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc1_0) (stackNeed := 0) (sig := CallSig.c 1 0 0 .sysv)
          rfl rfl (Nat.le_refl _)
          (fun rb => by
            change ⌜[Val.int .w64 rb.x0] = [Val.int .w64 0#64]⌝ ⊢ ⌜rb.x0 = 0#64⌝
            refine pure_elim fun h => pure_intro ?_
            injection h with h1; injection h1)
          (fun _ _ => pure_intro rfl) hcf_null
      · cases h0)
    (by
      intro spec hcall
      rcases hcall with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases h0
      · cases h0
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc1_0) (stackNeed := 32) (sig := CallSig.c 1 0 32 .sysv)
          rfl rfl (Nat.le_refl _)
          (fun rb => by
            change ⌜[Val.int .w64 rb.x0] = [Val.int .w64 fPtr]⌝ ∗ ptsTo fPtr dqFile fileBs ⊢
              ⌜rb.x0 = fPtr⌝ ∗ ptsTo fPtr dqFile fileBs
            refine sepConj_mono_left _ (pure_elim fun h => pure_intro ?_)
            injection h with h1; injection h1)
          (fun _ _ => pure_sepConj_intro_left rfl (Entails.refl _)) hcf_untouched)
  refine abiCallOk_of_v4_tpidr
    (v4Spec := stdioExitV4Spec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs)
    (Nat.le_refl 48) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower
    fun tp args ab => ?_
  dsimp only [stdioExitV4Spec, StdioExitUntouchedGlobals, stdio_exit_noLoop_l2, allocaRes, allocaResAux]
  -- Pack the 4 global pointer cells into a 4-origin `MemState` and `ptsTo fPtr` into `WorldState.user`.
  have hNwPack :
      (ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
       ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
       ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
       ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
       ptsTo fPtr dqFile fileBs) ∗ emp ⊢
      ⌜(pl.atomAddr ofl_headAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
       (pl.symAddr "__stdin_used").toNat + 8 ≤ 2 ^ 64 ∧
       (pl.symAddr "__stdout_used").toNat + 8 ≤ 2 ^ 64 ∧
       (pl.symAddr "__stderr_used").toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
       ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
       ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
       ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
       ptsTo fPtr dqFile fileBs) := by
    refine Entails.trans (sepConj_elim_left _ emp) ?_
    refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
      (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
        (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
          (sepConj_mono_left _ (shallow_ptsTo_noWrap _ _ _))))) ?_
    refine Entails.trans
      (Q := ⌜(pl.atomAddr ofl_headAtom.id).toNat + (Arm64.leBytes64 0#64).length ≤ 2 ^ 64⌝ ∗
            ⌜(pl.symAddr "__stdin_used").toNat + (Arm64.leBytes64 0#64).length ≤ 2 ^ 64⌝ ∗
            ⌜(pl.symAddr "__stdout_used").toNat + (Arm64.leBytes64 0#64).length ≤ 2 ^ 64⌝ ∗
            ⌜(pl.symAddr "__stderr_used").toNat + (Arm64.leBytes64 fPtr).length ≤ 2 ^ 64⌝ ∗
            (ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
             ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
             ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
             ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
             ptsTo fPtr dqFile fileBs)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun h0 => pure_sepConj_elim_left fun h1 =>
      pure_sepConj_elim_left fun h2 => pure_sepConj_elim_left fun h3 => ?_
    rw [AtomSep.Pure.leBytes64_length] at h0 h1 h2 h3
    exact pure_sepConj_intro_left ⟨h0, h1, h2, h3⟩ (Entails.refl _)
  refine Entails.trans hNwPack (pure_sepConj_elim_left fun ⟨hNw0, hNw1, hNw2, hNw3⟩ => ?_)
  let world : WorldState SepProp :=
    { mem := memState4
        ⟨.immut dqOfl, ⟨pl.atomAddr ofl_headAtom.id, 8⟩⟩ (Arm64.leBytes64 0#64)
        ⟨.immut dqStdin, ⟨pl.symAddr "__stdin_used", 8⟩⟩ (Arm64.leBytes64 0#64)
        ⟨.immut dqStdout, ⟨pl.symAddr "__stdout_used", 8⟩⟩ (Arm64.leBytes64 0#64)
        ⟨.immut dqStderr, ⟨pl.symAddr "__stderr_used", 8⟩⟩ (Arm64.leBytes64 fPtr)
      user := ptsTo fPtr dqFile fileBs }
  have hWs : world.mem.WellSized := by
    refine memStateOfEntries_wellSized _ fun i o bs hi => ?_
    rcases i with _ | _ | _ | _ | i <;> simp at hi
    · rcases hi with ⟨rfl, rfl⟩; exact AtomSep.Pure.leBytes64_length 0#64
    · rcases hi with ⟨rfl, rfl⟩; exact AtomSep.Pure.leBytes64_length 0#64
    · rcases hi with ⟨rfl, rfl⟩; exact AtomSep.Pure.leBytes64_length 0#64
    · rcases hi with ⟨rfl, rfl⟩; exact AtomSep.Pure.leBytes64_length fPtr
  have hWorldEq :
      (ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
       ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
       ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
       ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗
       ptsTo fPtr dqFile fileBs) ⊢
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world ∗ emp) := by
    change _ ⊢ ((ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
      ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
      ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
      ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗ emp) ∗
      ptsTo fPtr dqFile fileBs) ∗ emp
    sep_perm
  have hLoad64 : ∀ v : BitVec 64,
      Val.decodeLE .w64 (((Arm64.leBytes64 v).drop 0).take 8) = .int .w64 v := fun v => by
    rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes64_length v))]
    exact val_decodeLE_w64 v
  refine Entails.trans hWorldEq ?_
  -- Block 0: call `__ofl_lock`, load `ofl_head` (`0#64`), branch to block 2
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world)
    (spec := oflLockV4Spec pl) (Or.inl ⟨rfl, rfl, rfl⟩)
    (F' := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world ∗ emp)
    (by dsimp only [oflLockV4Spec]; sep_perm) fun rets => ?_
  dsimp only [oflLockV4Spec]
  refine pure_sepConj_elim_left fun hRets => ?_
  subst hRets
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world)
    (oid := 0) (off := 0) rfl hNw0 hWs (by simp [envGet]) (Nat.le_refl 8) ?_
  change _ ⊢ wpOps arm64V4Arch .erased envCtx _ ab _ _
    (Val.decodeLE .w64 (((Arm64.leBytes64 0#64).drop 0).take 8) :: _) _
  rw [hLoad64]
  wp_erased_steps
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 2: close `*__stdin_used` (`0#64`), `*__stdout_used` (`0#64`), tail-call `*__stderr_used` (`fPtr`)
  wp_erased_enter
  -- `__stdin_used`
  wp_erased_pure
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world)
    (oid := 1) (off := 0) rfl hNw1 hWs
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        arm64V4Arch, envCtx, BitVec.add_zero]
      exact bv64_page_add_lo12 _)
    (Nat.le_refl 8) ?_
  change _ ⊢ wpOps arm64V4Arch .erased envCtx _ ab _ _
    (Val.decodeLE .w64 (((Arm64.leBytes64 0#64).drop 0).take 8) :: _) _
  rw [hLoad64]
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world)
    (spec := closeFileNullV4Spec) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (F' := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world ∗ emp)
    (by
      dsimp only [closeFileNullV4Spec, envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_zero, Option.getD_some]
      exact pure_sepConj_intro_left rfl (Entails.refl _)) fun rets => ?_
  dsimp only [closeFileNullV4Spec]
  refine pure_sepConj_elim_left fun hRets => ?_
  subst hRets
  -- `__stdout_used`
  wp_erased_pure
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world)
    (oid := 2) (off := 0) rfl hNw2 hWs
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        arm64V4Arch, envCtx, BitVec.add_zero]
      exact bv64_page_add_lo12 _)
    (Nat.le_refl 8) ?_
  change _ ⊢ wpOps arm64V4Arch .erased envCtx _ ab _ _
    (Val.decodeLE .w64 (((Arm64.leBytes64 0#64).drop 0).take 8) :: _) _
  rw [hLoad64]
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world)
    (spec := closeFileNullV4Spec) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (F' := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world ∗ emp)
    (by
      dsimp only [closeFileNullV4Spec, envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_zero, Option.getD_some]
      exact pure_sepConj_intro_left rfl (Entails.refl _)) fun rets => ?_
  dsimp only [closeFileNullV4Spec]
  refine pure_sepConj_elim_left fun hRets => ?_
  subst hRets
  -- `__stderr_used` → tail-call `close_file(fPtr)`
  wp_erased_pure
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world)
    (oid := 3) (off := 0) rfl hNw3 hWs
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        arm64V4Arch, envCtx, BitVec.add_zero]
      exact bv64_page_add_lo12 _)
    (Nat.le_refl 8) ?_
  change _ ⊢ wpOps arm64V4Arch .erased envCtx _ ab _ _
    (Val.decodeLE .w64 (((Arm64.leBytes64 fPtr).drop 0).take 8) :: _) _
  rw [hLoad64]
  dsimp only [wpOps]
  refine wpTerm_tailCall_world_erased (stSpec := shallowStateOfSep) (world := world)
    (spec := closeFileUntouchedV4Spec fPtr dqFile fileBs) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    (F' := Shallow.interp (L := arm64V4Arch.logic) world.mem)
    (by
      simp only [closeFileUntouchedV4Spec, shallow_interpWorld_sep, envGetList, envGet,
        List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero, Option.getD_some, world]
      refine Entails.trans
        (Q := (emp ∗ ptsTo fPtr dqFile fileBs) ∗ Shallow.interp (L := arm64V4Arch.logic) world.mem)
        (by sep_perm) ?_
      exact sepConj_mono_left _ (sepConj_mono_left _ (pure_intro trivial)))
    fun _rets => by
      dsimp only [closeFileUntouchedV4Spec]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
      change ptsTo fPtr dqFile fileBs ∗
        (ptsToU64 (pl.atomAddr ofl_headAtom.id) dqOfl 0#64 ∗
         ptsToU64 (pl.symAddr "__stdin_used") dqStdin 0#64 ∗
         ptsToU64 (pl.symAddr "__stdout_used") dqStdout 0#64 ∗
         ptsToU64 (pl.symAddr "__stderr_used") dqStderr fPtr ∗ emp) ⊢ _
      sep_perm

@[fn_spec "__stdio_exit"]
theorem stdio_exit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    (hsym : pl.symAddr "__stdio_exit" = pl.atomAddr stdio_exitAtom.id)
    (hctx : ctx ⊢ stdioExitRustCtx pl)
    (hofl_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hndef_stdin : pl.undefWeak "__stdin_used" = false)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (hndef_stdout : pl.undefWeak "__stdout_used" = false)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (hndef_stderr : pl.undefWeak "__stderr_used" = false)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit") ctx
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
  rw [hsym]
  exact stdio_exit_atom_ok hctx hofl_sym hven_ofl hven_lock
    hndef_stdin hven_c1 hndef_stdout hven_c2 hndef_stderr hven_c3 hf_ne huntouched hlock

@[fn_spec "__stdio_exit_needed"]
theorem stdio_exit_needed_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    (hsym : pl.symAddr "__stdio_exit_needed" = pl.atomAddr stdio_exitAtom.id)
    (hctx : ctx ⊢ stdioExitRustCtx pl)
    (hofl_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none)
    (hndef_stdin : pl.undefWeak "__stdin_used" = false)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (hndef_stdout : pl.undefWeak "__stdout_used" = false)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (hndef_stderr : pl.undefWeak "__stderr_used" = false)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hf_ne : fPtr ≠ 0#64) (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit_needed") ctx
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
  rw [hsym]
  exact stdio_exit_atom_ok hctx hofl_sym hven_ofl hven_lock
    hndef_stdin hven_c1 hndef_stdout hven_c2 hndef_stderr hven_c3 hf_ne huntouched hlock

end -- public section

/-! ## 4. Unpacking Initial `stderr` Data Atoms (`RWDataAtomInit` → `UntouchedFileBytes`) -/

private def disjointFromAbs64Relocs (atom : ObjDataAtom) (off len : Nat) : Bool :=
  atom.relocs.all fun r => r.kind == .abs64 && decide (off + len ≤ r.offset ∨ r.offset + 8 ≤ off)

private theorem headD_drop_getD (bs : List (BitVec 8)) (cur : Nat) :
    (bs.drop cur).headD 0#8 = bs.getD cur 0#8 := by
  cases h : bs.drop cur with
  | nil =>
    have hge : bs.length ≤ cur := List.drop_eq_nil_iff.mp h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
  | cons x xs =>
    have hlt : cur < bs.length := Classical.byContradiction fun hge => by
      rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at h; cases h
    rw [List.drop_eq_getElem_cons hlt] at h
    injection h with hx _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, ← hx]; rfl

private theorem dataAtomRealizesBytes_abs64_byte {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true)
    (hdisj : atom.relocs.all (fun r => decide (off < r.offset ∨ r.offset + 8 ≤ off)) = true) :
    ∀ (fuel cur : Nat),
      atom.size ≤ cur + fuel → cur ≤ off → off < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) fuel cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      slice.getD off 0#8 = atom.bytes.getD off 0#8
  | 0, _, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬(cur ≥ atom.size) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    cases hrel : relocSiteAt atom.relocs cur with
    | none =>
      rw [hrel] at hloop; dsimp only at hloop
      rw [headD_drop_getD, headD_drop_getD, ← List.drop_add_one_eq_tail_drop,
        ← List.drop_add_one_eq_tail_drop, Bool.and_eq_true, beq_iff_eq] at hloop
      by_cases heq : off = cur
      · subst heq; exact hloop.1
      · exact dataAtomRealizesBytes_abs64_byte hall hdisj fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
    | some r =>
      rw [hrel] at hloop; dsimp only at hloop
      have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
        unfold relocSiteAt at hrel
        exact ⟨List.mem_of_find?_eq_some hrel,
          beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
      have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
      have hd : off < r.offset ∨ r.offset + 8 ≤ off :=
        of_decide_eq_true (List.all_eq_true.mp hdisj r hmem.1)
      rw [hk] at hloop; dsimp only at hloop
      rw [List.drop_drop, List.drop_drop, Bool.and_eq_true, Bool.and_eq_true] at hloop
      exact dataAtomRealizesBytes_abs64_byte hall hdisj fuel (cur + 8)
        (by omega) (by omega) hlt hloop.2

private theorem readSlice_eq_of_disjointAbs64 {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hlen_raw : atom.bytes.length = atom.size)
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true) :
    ∀ (len off : Nat), off + len ≤ atom.size → disjointFromAbs64Relocs atom off len = true →
      AtomSep.Pure.readSlice slice off len = AtomSep.Pure.readSlice atom.bytes off len
  | 0, _, _, _ => by simp [AtomSep.Pure.readSlice]
  | k + 1, off, hbnd, hdisj => by
    have hslen := (dataAtomRealizesSlice_bounds hreal).1
    have hbyte_disj : atom.relocs.all (fun r => decide (off < r.offset ∨ r.offset + 8 ≤ off)) = true := by
      rw [List.all_eq_true]; intro r hr
      have hd := List.all_eq_true.mp hdisj r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd ⊢; omega
    have hnext_disj : disjointFromAbs64Relocs atom (off + 1) k = true := by
      unfold disjointFromAbs64Relocs at hdisj ⊢; rw [List.all_eq_true]; intro r hr
      have hd := List.all_eq_true.mp hdisj r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd ⊢; exact ⟨hd.1, by omega⟩
    unfold dataAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, and_assoc] at hreal
    have hb := dataAtomRealizesBytes_abs64_byte hall hbyte_disj atom.size 0
      (by omega) (by omega) (by omega) (by simpa only [List.drop_zero] using hreal.2.2.2)
    have hslt : off < slice.length := by omega
    have halt : off < atom.bytes.length := by omega
    unfold AtomSep.Pure.readSlice
    rw [List.drop_eq_getElem_cons hslt, List.drop_eq_getElem_cons halt,
      List.take_succ_cons, List.take_succ_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem halt] at hb
    simp only [Option.getD_some] at hb; rw [hb]; congr 1
    exact readSlice_eq_of_disjointAbs64
      (by unfold dataAtomRealizesSlice; simp only [Bool.and_eq_true, and_assoc]; exact hreal)
      hlen_raw hall k (off + 1) (by omega) hnext_disj

public section

/-- Unpack `RWDataAtomInit stderr_stderr_usedAtom pl` into
    `ptsToU64 (pl.atomAddr stderr_stderr_usedAtom.id) .full (pl.symAddr "__stderr_FILE")`. -/
theorem rwDataAtomInit_stderr_used_eq (pl : LinkPlacement) :
    RWDataAtomInit stderr_stderr_usedAtom pl ⊢
      ptsToU64 (pl.atomAddr stderr_stderr_usedAtom.id) .full (pl.symAddr "__stderr_FILE") := by
  unfold RWDataAtomInit ptsToU64; apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hlen : slice.length = 8 := (dataAtomRealizesSlice_bounds hreal).1
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hb := hreal.2.2.2
  dsimp [dataAtomRealizesBytes, stderr_stderr_usedAtom, relocSiteAt, List.find?] at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  have hres : pl.resolveTarget (.sym "__stderr_FILE" false) 0 = pl.symAddr "__stderr_FILE" := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [htake, hres] at hb; rw [hb.1.2]; exact Entails.rfl

/-- Unpack `RWDataAtomInit stderr_FILEAtom pl` into an untouched 232-byte `FILE` buffer. -/
theorem rwDataAtomInit_stderr_file_untouched (pl : LinkPlacement) :
    RWDataAtomInit stderr_FILEAtom pl ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        ptsTo (pl.atomAddr stderr_FILEAtom.id) .full fileBs := by
  unfold RWDataAtomInit
  apply sepExists_mono
  intro slice
  apply pure_sepConj_elim_left
  intro hreal
  have hlen : slice.length = 232 := (dataAtomRealizesSlice_bounds hreal).1
  have hraw : stderr_FILEAtom.bytes.length = stderr_FILEAtom.size := rfl
  have hall : stderr_FILEAtom.relocs.all (fun r => r.kind == .abs64) = true := by decide
  have hr08 : AtomSep.Pure.readSlice slice 0x08 16 = List.replicate 16 0#8 := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 16 0x08 (by decide) (by decide)]; rfl
  have hr28 : AtomSep.Pure.readSlice slice 0x28 8 = List.replicate 8 0#8 := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 8 0x28 (by decide) (by decide)]; rfl
  have hr38 : AtomSep.Pure.readSlice slice 0x38 8 = List.replicate 8 0#8 := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 8 0x38 (by decide) (by decide)]; rfl
  have hr8c : AtomSep.Pure.readSlice slice 0x8c 4 = [0xff#8, 0xff#8, 0xff#8, 0xff#8] := by
    rw [readSlice_eq_of_disjointAbs64 hreal hraw hall 4 0x8c (by decide) (by decide)]; rfl
  exact pure_sepConj_intro_left ⟨hlen, hr08, hr28, hr38, hr8c⟩ Entails.rfl

end -- public section

end VerifiedLibraries.MuslRust
