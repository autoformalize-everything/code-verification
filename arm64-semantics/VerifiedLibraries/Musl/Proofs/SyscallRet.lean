/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.ErrnoLocation
import VerifiedLibraries.Musl.Generated.SyscallRetFastV4
import VerifiedLibraries.Musl.Generated.SyscallRetFullV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `__syscall_ret` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallRet`)

Verifies `syscall_retAtom` (`__syscall_ret`) using out-of-source generated `NoTpidr` V4
certificates (`Generated/{SyscallRetFastV4,SyscallRetFullV4}`) and `ProofLib.V4.Shallow`
(`Origins` `MemState.ofSingleMut` for `*errno`, `wpOps_store_world_erased`, `wp_erased_call`,
`RegionLiftTerm`) against both `syscallRetOkSpec` (fast non-error path) and `syscallRetSpec`
(general path across non-error and negative-errno returns).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.SyscallRetFastV4
open VerifiedLibraries.Musl.Generated.SyscallRetFullV4

private theorem evalOvfPred_addU_0xfff_eq (x0 : BitVec 64) :
    evalOvfPred .addU .w64 x0 0xfff#64 = decide (¬ x0 < Pure.syscallErrThreshold) := by
  have hTh : Pure.syscallErrThreshold.toNat = 2 ^ 64 - 0xfff := rfl
  simp only [evalOvfPred, W.bits, BitVec.lt_def, hTh, BitVec.toNat_ofNat]
  by_cases h : x0.toNat < 2 ^ 64 - 0xfff
  · have h1 : ¬ (2 ^ 64 ≤ x0.toNat + 4095) := by omega
    simp [h, h1]
  · have h1 : 2 ^ 64 ≤ x0.toNat + 4095 := by omega
    simp [h, h1]

private theorem abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hAlloc : fn.allocas = []) (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : WorldState U, ⌜pre args args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => callSpec.post args rets)
        (fun rets => callSpec.post args rets)
        (fun out _ => onExit out) stSpec rv (pre args) exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hLower fun args ab => ?_
  refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

private def syscallRetFastV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 x0] => ⌜x0 < Pure.syscallErrThreshold⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.int .w64 ret] => ⌜ret = x0⌝
    | _, _ => ⌜False⌝

private def syscallRetFullV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 _] => ErrnoOwn
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.int .w64 ret] =>
        ErrnoOwn ∗ ⌜ret = if x0 < Pure.syscallErrThreshold then x0 else -1#64⌝
    | _, _ => ⌜False⌝

private def errnoLocV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets =>
    match rets with
    | [.int .w64 addr] => tpidrOwn .discarded tp ∗ ⌜addr = tp - 0xa4#64⌝
    | _ => ⌜False⌝

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

public section

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < Pure.syscallErrThreshold`, `0` stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  let ctx := CodeAtomLoaded syscall_retAtom pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) syscallRetFast_ccTable
  have hVen : ctx ⊢ AtomLiveVeneersLoaded syscall_retAtom syscallRetFast_hints pl :=
    Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ ⟨b, hb, hdead, hle, hlt⟩ => by
      dsimp only [syscall_retAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      dsimp only [syscallRetFast_hints] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp_all)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
    onExit syscall_retAtom pl ctx syscallRetFast_ccTable syscallRetFast_cc
    syscallRetFast_hints syscallRetFast_l1 envCtx
    rfl (fun _ h => h) rfl (Entails.refl _) hVen syscallRetFast_atom_ok
    (fun _ _ _ _ hMem => by cases hMem)
  have hAbi : AbiCallOk onExit (pl.atomAddr syscall_retAtom.id) ctx
      (V4CallSpec.toAbiSpec syscallRetFast_cc 0 syscallRetFastV4Spec) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args
      (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := fun args args' w => args' = args ∧
        ∃ x0 : BitVec 64, args = [.int .w64 x0] ∧ x0 < Pure.syscallErrThreshold ∧
          w = ⟨⟨[], fun _ => []⟩, ()⟩)
      (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower (fun args => ?_) (fun args ab => ?_)
    · dsimp only [syscallRetFastV4Spec]
      split
      · rename_i x0
        refine pure_elim fun hlt => ?_
        let w0 : WorldState Unit := ⟨⟨[], fun _ => []⟩, ()⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨rfl, x0, rfl, hlt, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep)]
        exact Entails.refl _
      · exact pure_elim False.elim
    · intro args' w F hPreW _
      simp only [arm64_logic_entails, arm64_logic_sepConj]
      rcases hPreW with ⟨rfl, x0, rfl, hlt, rfl⟩
      wp_erased_steps
      have hOvf : evalOvfPred .addU .w64 x0 0xfff#64 = false := by
        rw [evalOvfPred_addU_0xfff_eq]; simp [hlt]
      wp_erased_split
      · intro _
        wp_erased_steps
        exact Entails.trans (affine_elim _) (pure_intro rfl)
      · intro hCond
        simp [hOvf] at hCond
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]; exact syscall_ret_ok_fast onExit pl

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  let ctx := CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = 1 ∧ ∃ tp : BitVec 64, spec = errnoLocV4Spec tp
      callsInd := fun _ _ _ => False
      callConvs := syscallRetFull_ccTable }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_retAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [syscall_retAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hven_errno)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr
    onExit syscall_retAtom pl ctx syscallRetFull_ccTable syscallRetFull_cc
    syscallRetFull_hints syscallRetFull_l1 envCtx
    rfl (fun _ h => h) (sepConj_elim_left _ _) hVen
    syscallRetFull_atom_ok syscallRetFull_no_tpidr
    (fun desc calleeCc sig s hMem hLu hSig hCall => by
      simp only [syscallRetFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      dsimp only [envCtx] at hCall
      rcases hCall with ⟨_, _, tp, rfl⟩
      have hTarget : pl.resolveTarget (.sym "___errno_location" false) 0 =
          pl.symAddr "___errno_location" := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      refine ⟨by rfl, ?_⟩
      rw [hTarget]
      have hCcEq : calleeCc = aapcs64CallConv 0 1 0 0 false := by
        have := Option.some.inj hLu; rw [← this]; rfl
      subst hCcEq
      refine fnSpecAt_of_abiCallOk_v4 hSig (abiSpec := errnoLocationSpec tp)
        (Nat.le_refl 0)
        (fun _ => Entails.refl _)
        (fun _ _ => Entails.refl _)
        ((errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno).mono_ctx
          (sepConj_elim_right _ _)))
  let stSpec : ShallowState (BitVec 64) SepProp := ⟨fun tp => tpidrOwn .discarded tp⟩
  let prePred : List Val → List Val → WorldState (BitVec 64) → Prop :=
    fun args args' w =>
      args' = args ∧
      ∃ (x0 tp : BitVec 64) (errnoVal : BitVec 32),
        args = [.int .w64 x0] ∧
        (tp - 0xa4#64).toNat + 4 ≤ 2 ^ 64 ∧
        w = ⟨MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal), tp⟩
  have hAbi : AbiCallOk onExit (pl.atomAddr syscall_retAtom.id) ctx
      (V4CallSpec.toAbiSpec syscallRetFull_cc 32 syscallRetFullV4Spec) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args (stSpec := stSpec)
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := prePred) (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower (fun args => ?_) (fun args ab => ?_)
    · dsimp only [syscallRetFullV4Spec, prePred, ErrnoOwn]
      split
      · rename_i x0
        refine sepExists_elim fun tp => sepExists_elim fun errnoVal => ?_
        have hNoWrap : ptsToU32 (tp - 0xa4#64) .full errnoVal ⊢
            ⌜(tp - 0xa4#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal := by
          refine assert_pure_left ?_
          have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
          have hne : leBytes32 errnoVal ≠ [] := by simp [leBytes32]
          refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro ?_)
          have hlen : (leBytes32 errnoVal).length = 4 := by simp [leBytes32]
          omega
        refine Entails.trans (sepConj_mono_right _ hNoWrap) ?_
        refine Entails.trans (Q := ⌜(tp - 0xa4#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
          (ptsToU32 (tp - 0xa4#64) .full errnoVal ∗ tpidrOwn .discarded tp)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hnw => ?_
        let w0 : WorldState (BitVec 64) :=
          ⟨MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal), tp⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨rfl, x0, tp, errnoVal, rfl, hnw, rfl⟩ ?_
        simp only [w0, stSpec, interpWorld, ipm_atomsep_sepConj, interp_ofSingleMut]
        exact Entails.refl _
      · exact pure_elim False.elim
    · intro args' w F hPreW _
      simp only [arm64_logic_entails, arm64_logic_sepConj]
      rcases hPreW with ⟨rfl, x0, tp, errnoVal, rfl, hnw, rfl⟩
      wp_erased_enter
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      by_cases hlt : x0 < Pure.syscallErrThreshold
      · have hOvf : evalOvfPred .addU .w64 x0 0xfff#64 = false := by
          rw [evalOvfPred_addU_0xfff_eq]; simp [hlt]
        wp_erased_split
        · intro _
          wp_erased_steps
          simp only [syscallRetFullV4Spec, hlt, ↓reduceIte, stSpec, interpWorld,
            arm64_logic_sepConj, ErrnoOwn]
          rw [show interp (L := arm64V4Arch.logic) (MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)) =
              ptsToU32 (tp - 0xa4#64) .full errnoVal from interp_ofSingleMut _ _]
          refine Entails.trans (sepConj_elim_left _ _) ?_
          rw [sepConj_comm (sepExists _)]
          refine pure_sepConj_intro_left trivial ?_
          refine Entails.trans (by sep_perm)
            (Entails.trans
              (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) errnoVal)
              (sepExists_intro (fun t => ∃ₛ v, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full v) tp))
        · intro hCond
          simp [hOvf] at hCond
      · have hOvf : evalOvfPred .addU .w64 x0 0xfff#64 = true := by
          rw [evalOvfPred_addU_0xfff_eq]; simp [hlt]
        wp_erased_split
        · intro hCond
          simp [hOvf] at hCond
        · intro _
          wp_erased_steps
          simp only [stSpec, interpWorld, arm64_logic_sepConj]
          wp_erased_call (⟨rfl, rfl, tp, rfl⟩ : envCtx.calls 0 1 (errnoLocV4Spec tp))
            with (interp (L := AtomSep.IPM.instIpmLogicAtomSep)
              (MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)) ∗ F)
          · dsimp only [errnoLocV4Spec]; sep_perm
          · intro rets
            dsimp only [errnoLocV4Spec]
            split
            · rename_i addr
              refine Entails.trans (Q := ⌜addr = tp - 0xa4#64⌝ ∗
                (interp (L := AtomSep.IPM.instIpmLogicAtomSep)
                  (MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)) ∗
                  (tpidrOwn .discarded tp ∗ F))) (by sep_perm) ?_
              refine pure_sepConj_elim_left fun hAddr => ?_
              subst hAddr
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              wp_erased_steps
              let s0 : Slice := ⟨0, 0, 4⟩
              have hLen4 : (leBytes32 errnoVal).length = 4 := by simp [leBytes32]
              have hNw4 : Extent.NoWrap ⟨tp - 0xa4#64, (leBytes32 errnoVal).length⟩ := by
                show (tp - 0xa4#64).toNat + (leBytes32 errnoVal).length ≤ 2 ^ 64
                rw [hLen4]; exact hnw
              have hW : Writable (MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)).origins s0 :=
                ⟨⟨.mut, ⟨tp - 0xa4#64, (leBytes32 errnoVal).length⟩⟩, rfl, rfl,
                  hNw4, by simp [s0, hLen4]⟩
              have hRes : Resolves (MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)).origins
                  (tp - 0xa4#64) 4 s0 :=
                ⟨rfl, ⟨.mut, ⟨tp - 0xa4#64, (leBytes32 errnoVal).length⟩⟩, rfl,
                  hNw4, by simp [s0, hLen4], by simp [s0]⟩
              refine wpOps_store_origin_erased hW
                (by simpa [envGet, Val.as64, BitVec.zero_or] using hRes)
                (MemState.wellSized_ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)) ?_
              wp_erased_steps
              wp_erased_steps
              simp only [syscallRetFullV4Spec, hlt, ↓reduceIte, ErrnoOwn]
              let newErrno : BitVec 32 :=
                BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 x0))
              have hWriteEq : interp (L := AtomSep.IPM.instIpmLogicAtomSep)
                    ((MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)).writeSlice s0
                      (leBytes32 newErrno)) =
                  ptsToU32 (tp - 0xa4#64) .full newErrno := by
                have hDrop : (leBytes32 errnoVal).drop 4 = [] :=
                  List.drop_eq_nil_of_le (by omega)
                simp only [interp, interpFrom, MemState.writeSlice, MemState.writeOrigin,
                  MemState.ofSingleMut, spliceBytes, s0, Kind.dq, List.take_zero, hDrop,
                  List.nil_append, List.append_nil,
                  ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp, ptsToU32]
                rfl
              change (interp (L := AtomSep.IPM.instIpmLogicAtomSep)
                ((MemState.ofSingleMut (tp - 0xa4#64) (leBytes32 errnoVal)).writeSlice s0
                  (leBytes32 newErrno)) ∗ tpidrOwn .discarded tp ∗ F) ⊢ _
              rw [hWriteEq]
              refine Entails.trans (Q := F ∗
                (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full newErrno))
                (by sep_perm) ?_
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [sepConj_comm (sepExists _)]
              refine pure_sepConj_intro_left rfl ?_
              exact Entails.trans
                (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v)
                  newErrno)
                (sepExists_intro (fun t => ∃ₛ v, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full v) tp)
            · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  exact AbiCallOk.conseq (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]; exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end

end VerifiedLibraries.Musl
