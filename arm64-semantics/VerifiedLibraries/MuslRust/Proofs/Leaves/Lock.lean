/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.LockDecomp
import VerifiedLibraries.MuslRust.Generated.UnlockDecomp

/-!
# MuslRust Single-Threaded `__lock` & `__unlock` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Lock`)

Verifies `lockAtom` against `lockNoopSpec (pl.symAddr "__libc") dqLibc` (`need_locks == 0`) and
`unlockAtom` against `unlockNoopSpec dqLock` (`*l == 0`) via ProofLib V4 `Shallow` (`NoTpidr`).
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
open VerifiedLibraries.MuslRust.Generated.LockDecomp
open VerifiedLibraries.MuslRust.Generated.UnlockDecomp

/-! ## 1. `__lock` (`lockAtom`) -/

private def lockNoopV4Spec (pl : LinkPlacement) (dqLibc : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ l : BitVec 64, ⌜args = [.int .w64 l]⌝ ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]
  post := fun _ rets =>
    ⌜rets = []⌝ ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]

private def lockEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s = 0 then pl.symAddr "__libc" else 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_lock (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (dqLibc : Dfrac)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    (lockNoopV4Spec pl dqLibc).pre args ⊢
      wpFnTerm arm64V4Arch .erased (lockEnvCtx pl) { tlsBase := 0#64 } lock_l2 ab
        ((lockNoopV4Spec pl dqLibc).post args) ((lockNoopV4Spec pl dqLibc).post args)
        (fun out _ => onExit out) args := by
  dsimp only [lockNoopV4Spec]
  refine sepExists_elim fun l => pure_sepConj_elim_left fun hargs => ?_
  subst hargs
  refine Entails.trans (shallow_ptsTo_noWrap _ _ _) (pure_sepConj_elim_left fun hNw => ?_)
  let st : MemState := memStateSingleImmut dqLibc (pl.symAddr "__libc" + 3#64) [0#8]
  have hWs : st.WellSized := memStateSingleImmut_wellSized _ _ _
  have hLoad : st.loadVal .w8 ⟨0, 0, 1⟩ = .int .w8 0#8 := rfl
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) st ∗ emp)
    (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
  wp_erased_enter
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0) (w := .w8)
    (o := ⟨.immut dqLibc, ⟨pl.symAddr "__libc" + 3#64, 1⟩⟩)
    rfl hNw hWs (by simp [lockEnvCtx, arm64V4Arch]) (Nat.le_refl 1) ?_
  rw [hLoad]
  wp_erased_steps
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_
  · intro _
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm :
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp ⊢
        ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]) ?_
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro hfalse
    cases hfalse

/-! ## 2. `__unlock` (`unlockAtom`) -/

private def unlockNoopV4Spec (dqLock : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ l : BitVec 64, ⌜args = [.int .w64 l]⌝ ∗ ptsToU32 l dqLock 0#32
  post := fun args rets =>
    ∃ₛ l : BitVec 64, ⌜args = [.int .w64 l] ∧ rets = []⌝ ∗ ptsToU32 l dqLock 0#32

private def unlockEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_unlock (onExit : ProcessOutcome → Prop) (dqLock : Dfrac)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    (unlockNoopV4Spec dqLock).pre args ⊢
      wpFnTerm arm64V4Arch .erased unlockEnvCtx { tlsBase := 0#64 } unlock_l2 ab
        ((unlockNoopV4Spec dqLock).post args) ((unlockNoopV4Spec dqLock).post args)
        (fun out _ => onExit out) args := by
  dsimp only [unlockNoopV4Spec, ptsToU32]
  refine sepExists_elim fun l => pure_sepConj_elim_left fun hargs => ?_
  subst hargs
  refine Entails.trans (shallow_ptsTo_noWrap _ _ _) (pure_sepConj_elim_left fun hNw => ?_)
  let st : MemState := memStateSingleImmut dqLock l (leBytes32 0#32)
  have hWs : st.WellSized := memStateSingleImmut_wellSized _ _ _
  have hLoad : st.loadVal .w32 ⟨0, 0, 4⟩ = .int .w32 0#32 := val_decodeLE_w32 0#32
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) st ∗ emp)
    (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
  wp_erased_enter
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0) (w := .w32)
    (o := ⟨.immut dqLock, ⟨l, 4⟩⟩)
    rfl hNw hWs (by simp) (Nat.le_refl 4) ?_
  rw [hLoad]
  wp_erased_steps
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_
  · intro htrue
    cases htrue
  · intro _
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm :
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp ⊢ ptsTo l dqLock (leBytes32 0#32)) ?_
    refine Entails.trans ?_ (sepExists_intro _ l)
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-! ## 3. Public Atom & Symbol Theorems -/

public section

/-- `lockAtom` satisfies `lockNoopSpec (pl.symAddr "__libc") dqLibc`. -/
theorem lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.atomAddr lockAtom.id)
      (CodeAtomLoaded lockAtom pl) (lockNoopSpec (pl.symAddr "__libc") dqLibc) := by
  have hVen : CodeAtomLoaded lockAtom pl ⊢ AtomVeneersLoaded lockAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hnone : ∀ r ∈ lockAtom.relocs, ¬(r.kind = .call26 ∨ r.kind = .jump26) := by decide
    exact False.elim (hnone r hr hk)
  have hLower := lock_lowerSound onExit pl (CodeAtomLoaded lockAtom pl) (lockEnvCtx pl)
    (Entails.refl _) hVen
    (fun d hd => by
      simp only [lock_hints, List.mem_singleton] at hd
      subst hd
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lockEnvCtx])
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := lockNoopV4Spec pl dqLibc)
    (by rw [lock_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0) ?_ ?_
    hLower (wp_lock onExit pl dqLibc)
  · intro rb
    dsimp only [lockNoopSpec, lockNoopV4Spec, readCallConvArgs, lock_cc, Arm64Loc.readMachineRegs]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro _ _
    dsimp only [lockNoopSpec, lockNoopV4Spec]
    exact sepConj_elim_right _ _

@[fn_spec "__lock"]
theorem lock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "__lock" = pl.atomAddr lockAtom.id) :
    AbiCallOk onExit (pl.symAddr "__lock")
      (CodeAtomLoaded lockAtom pl) (lockNoopSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact lock_atom_ok onExit pl dqLibc

/-- `unlockAtom` satisfies `unlockNoopSpec dqLock`. -/
theorem unlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLock : Dfrac) :
    AbiCallOk onExit (pl.atomAddr unlockAtom.id)
      (CodeAtomLoaded unlockAtom pl) (unlockNoopSpec dqLock) := by
  have hVen : CodeAtomLoaded unlockAtom pl ⊢ AtomVeneersLoaded unlockAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := unlock_lowerSound onExit pl (CodeAtomLoaded unlockAtom pl) unlockEnvCtx
    (Entails.refl _) hVen
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := unlockNoopV4Spec dqLock)
    (by rw [unlock_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0) ?_ ?_
    hLower (wp_unlock onExit dqLock)
  · intro rb
    dsimp only [unlockNoopSpec, unlockNoopV4Spec, readCallConvArgs, unlock_cc, Arm64Loc.readMachineRegs]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro rb _
    dsimp only [unlockNoopSpec, unlockNoopV4Spec, readCallConvArgs, unlock_cc, Arm64Loc.readMachineRegs]
    refine sepExists_elim fun l => pure_sepConj_elim_left fun ⟨heq, _⟩ => ?_
    have hl : l = rb.x0 := by
      have h := List.cons.inj heq
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    subst hl
    exact Entails.refl _

@[fn_spec "__unlock"]
theorem unlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLock : Dfrac)
    (hsym : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id) :
    AbiCallOk onExit (pl.symAddr "__unlock")
      (CodeAtomLoaded unlockAtom pl) (unlockNoopSpec dqLock) := by
  rw [hsym]
  exact unlock_atom_ok onExit pl dqLock

end -- public section

end VerifiedLibraries.MuslRust
