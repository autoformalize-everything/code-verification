/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.SyscallRetFastDecomp
import VerifiedLibraries.MuslRust.Generated.SyscallRetFullDecomp

/-!
# MuslRust `__syscall_ret` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet`)

Verifies GCC-compiled `syscall_retAtom` (`__syscall_ret`, `32`-byte stack frame) via ProofLib V4
(`NoTpidr` + `Shallow`) against both:
1. `syscallRetOkSpec`: non-error path (`rb.x0 < syscallErrThreshold`), requiring `0` callees and
   no `ErrnoOwn` resource.
2. `syscallRetSpec`: general contract across both non-error (`rb.x0 < syscallErrThreshold`) and
   negative-errno (`¬ rb.x0 < syscallErrThreshold`) returns, updating thread-local `ErrnoOwn` via
   `___errno_location` and returning `-1#64` on error.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.SyscallRetFastDecomp
open VerifiedLibraries.MuslRust.Generated.SyscallRetFullDecomp

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem syscallRet_hi_cond_iff (r : BitVec 64) :
    (evalOvfPred .addU .w64 r 0x1000#64 &&
      evalCmpPred .ne .w64 (r + 0x1000#64) 0#64) = true ↔
      ¬ r < syscallErrThreshold := by
  simp only [evalOvfPred, evalCmpPred, syscallErrThreshold,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨hovf, hne⟩ hlt
    have hr := r.isLt
    have hlt_nat : r.toNat < (0xfffffffffffff001#64 : BitVec 64).toNat := hlt
    have hsum_ne : (r + 0x1000#64).toNat ≠ 0 := fun h0 =>
      hne (BitVec.eq_of_toNat_eq h0)
    rw [BitVec.toNat_add] at hsum_ne
    change 2 ^ 64 ≤ r.toNat + 4096 at hovf
    change r.toNat < 18446744073709547521 at hlt_nat
    change (r.toNat + 4096) % 2 ^ 64 ≠ 0 at hsum_ne
    omega
  · intro hnlt
    have hr := r.isLt
    have hge : 18446744073709547521 ≤ r.toNat := by
      have : ¬ r.toNat < (0xfffffffffffff001#64 : BitVec 64).toNat := hnlt
      change ¬ r.toNat < 18446744073709547521 at this
      omega
    refine ⟨by change 2 ^ 64 ≤ r.toNat + 4096; omega, ?_⟩
    intro heq
    have h0 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add] at h0
    change (r.toNat + 4096) % 2 ^ 64 = 0 at h0
    omega

private theorem syscallRet_hi_cond_false_iff (r : BitVec 64) :
    (evalOvfPred .addU .w64 r 0x1000#64 &&
      evalCmpPred .ne .w64 (r + 0x1000#64) 0#64) = false ↔
      r < syscallErrThreshold := by
  rw [← Bool.not_eq_true, syscallRet_hi_cond_iff]
  exact Classical.not_not

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

private def syscallRetFastV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => ⌜∃ r : BitVec 64, args = [.int .w64 r] ∧ r < syscallErrThreshold⌝
  post := fun args rets => ⌜rets = args⌝

private def syscallRetFastEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_syscallRetFast (onExit : ProcessOutcome → Prop)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    syscallRetFastV4Spec.pre args ⊢
      wpFnTerm arm64V4Arch .erased syscallRetFastEnvCtx { tlsBase := 0#64 } syscallRetFast_l2 ab
        (syscallRetFastV4Spec.post args)
        (syscallRetFastV4Spec.post args)
        (fun out _ => onExit out) args := by
  dsimp only [syscallRetFastV4Spec]
  refine pure_elim fun ⟨r, hargs, hlt⟩ => ?_
  subst hargs
  wp_erased_enter
  wp_erased_steps
  wp_erased_split htrue
  · exact False.elim ((syscallRet_hi_cond_iff r).mp (by simpa [evalOvfPred, evalCmpPred] using htrue) hlt)
  · wp_erased_enter
    wp_erased_steps
    exact pure_intro rfl

public section

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < syscallErrThreshold`, `32` B stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  have hVenLive : CodeAtomLoaded syscall_retAtom pl ⊢
      AtomLiveVeneersLoaded syscall_retAtom syscallRetFast_hints pl :=
    Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      simp only [syscall_retAtom, List.mem_singleton] at hr
      subst hr
      simp [isLiveAtomOffset, syscallRetFast_hints] at hLive)
  have hNoTls : fnUsesTlsBase syscallRetFast_l1 = false := by decide
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetFastEnvCtx syscallRetFast_cc 32 .sysv
      syscallRetFast_l2 :=
    Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := syscallRetFast_l2) (fnLo := syscallRetFast_l1)
      (hPers := (inferInstance : SepPersistent (CodeAtomLoaded syscall_retAtom pl)))
      rfl (Entails.refl _)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased (CodeAtomLoaded syscall_retAtom pl)
        (inferInstance : SepPersistent (CodeAtomLoaded syscall_retAtom pl)) syscallRetFast_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch (CodeAtomLoaded syscall_retAtom pl))
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit syscall_retAtom pl
        (CodeAtomLoaded syscall_retAtom pl)
        syscallRetFast_ccTable syscallRetFast_cc syscallRetFast_hints syscallRetFast_l1
        syscallRetFastEnvCtx rfl (fun _ h => h) hNoTls (Entails.refl _) hVenLive syscallRetFast_atom_ok
        (fun _ _ _ _ h => nomatch h))
  have hAlloc : syscallRetFast_l2.allocas = [] := by
    rw [syscallRetFast_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := syscallRetFastV4Spec) hAlloc (Nat.le_refl 32)
    ?_ ?_ hLower (wp_syscallRetFast onExit)
  · intro rb
    change ⌜rb.x0 < syscallErrThreshold⌝ ⊢
      ⌜∃ r : BitVec 64, [Val.int .w64 rb.x0] = [.int .w64 r] ∧ r < syscallErrThreshold⌝
    exact pure_elim fun hlt => pure_intro ⟨rb.x0, rfl, hlt⟩
  · intro rb rb'
    change ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]⌝ ⊢ ⌜rb'.x0 = rb.x0⌝
    exact pure_elim fun h => pure_intro (by simpa using h)

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]
  exact syscall_ret_ok_fast onExit pl

end -- public section

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

private def errnoCallV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets => tpidrOwn .discarded tp ∗ ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝

private def syscallRetFullEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym ccId spec =>
    sym = 0 ∧ ccId = 1 ∧ ∃ tp : BitVec 64, spec = errnoCallV4Spec tp
  callsInd := fun _ _ _ => False

private def syscallRetFullV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => ⌜∃ r : BitVec 64, args = [.int .w64 r]⌝ ∗ ErrnoOwn
  post := fun args rets =>
    match args with
    | [.int .w64 r] =>
      ErrnoOwn ∗ ⌜rets = [.int .w64 (if r < syscallErrThreshold then r else -1#64)]⌝
    | _ => ⌜False⌝

private theorem memStateSingleMut_storeVal_u32_interp (p : BitVec 64) (oldV newV : BitVec 32) :
    Shallow.interp (L := arm64V4Arch.logic)
      ((memStateSingleMut p (leBytes32 oldV)).storeVal .w32 ⟨0, 0, 4⟩ (.int .w32 newV)) =
      ptsToU32 p .full newV := by
  have hLen : (leBytes32 oldV).length = 4 := AtomSep.Pure.leBytes32_length oldV
  have hWr :
      ((memStateSingleMut p (leBytes32 oldV)).storeVal .w32 ⟨0, 0, 4⟩ (.int .w32 newV)).bytes 0 =
        leBytes32 newV := by
    simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
      memStateSingleMut, memStateOfEntries, beq_self_eq_true, ↓reduceIte,
      List.getElem?_cons_zero, Val.encodeLE, Val.asInt, List.take_zero, List.nil_append,
      Nat.zero_add, List.drop_eq_nil_of_le (by rw [hLen]; exact Nat.le_refl 4), List.append_nil]
    rfl
  change (ptsTo p .full
    (((memStateSingleMut p (leBytes32 oldV)).storeVal .w32 ⟨0, 0, 4⟩ (.int .w32 newV)).bytes 0) ∗ emp) =
    ptsToU32 p .full newV
  rw [hWr, sepConj_emp]
  rfl

private theorem wp_syscallRetFull_region (onExit : ProcessOutcome → Prop)
    (r tp' : BitVec 64) (errnoVal : BitVec 32) (ab : AllocaId → BitVec 64)
    (hNw : (tp' - 0xa4#64).toNat + 4 ≤ 2 ^ 64) :
    let w0 : WorldState SepProp :=
      { mem := memStateSingleMut (tp' - 0xa4#64) (leBytes32 errnoVal)
        user := tpidrOwn .discarded tp' }
    RegionLiftTerm arm64V4Arch .erased syscallRetFullEnvCtx { tlsBase := 0#64 } syscallRetFull_l2 ab
      (syscallRetFullV4Spec.post [.int .w64 r])
      (syscallRetFullV4Spec.post [.int .w64 r])
      (fun out _ => onExit out)
      shallowStateOfSep
      { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [] }
      (fun entryArgs w => entryArgs = [.int .w64 r] ∧ w = w0)
      (fun _ _ _ => False) := by
  intro w0
  refine regionLiftTerm_single_block_erased rfl fun bArgs w F ⟨hArgs, hW⟩ _ => ?_
  subst hArgs hW
  wp_erased_steps
  wp_erased_split hhi
  · have hnlt : ¬ r < syscallErrThreshold :=
      (syscallRet_hi_cond_iff r).mp (by simpa [evalOvfPred, evalCmpPred] using hhi)
    wp_erased_enter
    refine wpOps_cons_call_world_sep_erased (spec := errnoCallV4Spec tp')
      (F' := Shallow.interp (L := arm64V4Arch.logic) w0.mem ∗ F)
      ⟨rfl, rfl, tp', rfl⟩
      (by
        rw [shallow_interpWorld_sep]
        dsimp only [w0, errnoCallV4Spec]
        sep_perm)
      fun rets => ?_
    dsimp only [errnoCallV4Spec]
    refine Entails.trans (Q := ⌜rets = [.int .w64 (tp' - 0xa4#64)]⌝ ∗
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ F))
      (by rw [shallow_interpWorld_sep]; dsimp only [w0]; sep_perm) ?_
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_cons_store_world_off_erased
      (oid := 0) (o := ⟨.mut, ⟨tp' - 0xa4#64, (leBytes32 errnoVal).length⟩⟩) (off := 0)
      rfl rfl (by simpa [Extent.NoWrap] using hNw) (memStateSingleMut_wellSized _ _)
      (by simp [envGet, Val.as64, BitVec.add_zero, BitVec.zero_or])
      (by simp) ?_
    wp_erased_term
    wp_erased_enter_l2
    wp_erased_term
    dsimp only [syscallRetFullV4Spec]
    simp only [hnlt, ↓reduceIte]
    dsimp only [Shallow.interpWorld, shallowStateOfSep, WorldState.withMem, w0]
    let newErrno : BitVec 32 := 0#32 - (0#64 ||| r).truncate 32
    change ((Shallow.interp (L := arm64V4Arch.logic)
      ((memStateSingleMut (tp' - 0xa4#64) (leBytes32 errnoVal)).storeVal .w32 ⟨0, 0, 4⟩ (.int .w32 newErrno)) ∗
        tpidrOwn .discarded tp') ∗ F) ⊢ _
    rw [memStateSingleMut_storeVal_u32_interp]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (Q := (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full newErrno) ∗ emp)
      (by sep_perm) ?_
    exact sepConj_mono (errnoOwn_intro tp' newErrno) (pure_intro rfl)
  · have hlt : r < syscallErrThreshold :=
      (syscallRet_hi_cond_false_iff r).mp (by simpa [evalOvfPred, evalCmpPred] using hhi)
    wp_erased_enter_l2
    wp_erased_term
    dsimp only [syscallRetFullV4Spec]
    simp only [hlt, ↓reduceIte]
    dsimp only [Shallow.interpWorld, shallowStateOfSep, w0]
    change ((Shallow.interp (L := arm64V4Arch.logic)
      (memStateSingleMut (tp' - 0xa4#64) (leBytes32 errnoVal)) ∗ tpidrOwn .discarded tp') ∗ F) ⊢ _
    rw [memStateSingleMut_interp_eq]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (Q := (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) ∗ emp)
      (by sep_perm) ?_
    exact sepConj_mono (errnoOwn_intro tp' errnoVal) (pure_intro trivial)

public section

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  have hVen : (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ⊢
      AtomVeneersLoaded syscall_retAtom pl := by
    refine Entails.trans (by sep_cancel : _ ⊢ emp) ?_
    refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
    have h24 : r.offset = 0x24 := by
      revert r hr; decide
    rw [h24]; exact hven_errno
  have hLower := syscallRetFull_lowerSound onExit pl
    (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
    syscallRetFullEnvCtx (sepConj_elim_left _ _) hVen (by
      intro desc calleeCc sig spec hMem hCc hSig hcall
      simp only [syscallRetFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      change some cc0_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc0_1] at hSig; cases hSig
      rcases hcall with ⟨_, _, tp, rfl⟩
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero] using
        Entails.trans (sepConj_elim_right _ _)
          (fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc0_1 0) rfl (Nat.le_refl 0)
            (fun _ => Entails.refl _)
            (fun _ rb' => by
              change (tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝) ⊢
                (tpidrOwn .discarded tp ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (tp - 0xa4#64)]⌝)
              exact sepConj_mono_right _ (pure_elim fun hx0 => pure_intro (by rw [hx0])))
            (errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno)))
  have hAlloc : syscallRetFull_l2.allocas = [] := by
    rw [syscallRetFull_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas
    (stSpec := shallowStateOfSep)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [] })
    (pre := fun args w =>
      ∃ (r tp' : BitVec 64) (errnoVal : BitVec 32),
        args = [.int .w64 r] ∧
        (tp' - 0xa4#64).toNat + 4 ≤ 2 ^ 64 ∧
        w = { mem := memStateSingleMut (tp' - 0xa4#64) (leBytes32 errnoVal)
              user := tpidrOwn .discarded tp' })
    (exitPost := fun _ _ _ => False)
    (v4Spec := syscallRetFullV4Spec)
    hAlloc (Nat.le_refl 32) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro rb
    change ErrnoOwn ⊢ (⌜∃ r : BitVec 64, [Val.int .w64 rb.x0] = [.int .w64 r]⌝ ∗ ErrnoOwn)
    exact pure_sepConj_intro_left ⟨rb.x0, rfl⟩ (Entails.refl _)
  · intro rb rb'
    change (ErrnoOwn ∗
        ⌜[Val.int .w64 rb'.x0] =
          [Val.int .w64 (if rb.x0 < syscallErrThreshold then rb.x0 else -1#64)]⌝) ⊢
      (ErrnoOwn ∗ ⌜rb'.x0 = if rb.x0 < syscallErrThreshold then rb.x0 else -1#64⌝)
    exact sepConj_mono_right _ (pure_elim fun h => pure_intro (by simpa using h))
  · intro args
    dsimp only [syscallRetFullV4Spec, ErrnoOwn, ptsToU32]
    refine pure_sepConj_elim_left fun ⟨r, hargs⟩ => ?_
    refine sepExists_elim fun tp' => sepExists_elim fun errnoVal => ?_
    refine Entails.trans (sepConj_mono_right _ (shallow_ptsTo_noWrap _ _ _)) ?_
    refine Entails.trans (Q := ⌜(tp' - 0xa4#64).toNat + (leBytes32 errnoVal).length ≤ 2 ^ 64⌝ ∗
        (ptsTo (tp' - 0xa4#64) .full (leBytes32 errnoVal) ∗ tpidrOwn .discarded tp'))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hNw => ?_
    let w0 : WorldState SepProp :=
      { mem := memStateSingleMut (tp' - 0xa4#64) (leBytes32 errnoVal)
        user := tpidrOwn .discarded tp' }
    refine Entails.trans ?_ (sepExists_intro _ w0)
    refine pure_sepConj_intro_left ⟨r, tp', errnoVal, hargs, by simpa using hNw, rfl⟩ ?_
    rw [shallow_interpWorld_sep]
    dsimp only [w0]
    rw [memStateSingleMut_interp_eq]
    exact Entails.refl _
  · intro args ab w0 ⟨r, tp', errnoVal, hargs, hNw, hw0⟩
    subst hargs hw0
    exact wp_syscallRetFull_region onExit r tp' errnoVal ab hNw

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]
  exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end -- public section

end VerifiedLibraries.MuslRust
