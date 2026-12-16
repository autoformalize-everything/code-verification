/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Sync.OnceV4

/-!
# `std::sys::sync::once::futex::Once::call` (`VerifiedLibraries.RustStd.Proofs.Sync.Once`)

Verifies `rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom` (`604` B)
for single-threaded callers (`OnceLock<Stdin>`, `OnceLock<Stdout>`, `rt::cleanup`):
1. `onceCallCompleteSpec` / `once_call_complete_atom_ok` / `once_call_complete_sym_ok`:
   when `*oncePtr = ONCE_COMPLETE` (`0#32`), returns immediately preserving `*oncePtr = 0#32`
   regardless of `ignore_poisoning` (`w1`).
2. `onceCallIncompleteSpec` / `once_call_incomplete_atom_ok` / `once_call_incomplete_sym_ok` /
   `once_call_incomplete_builtins_sym_ok`:
   when `*oncePtr = ONCE_INCOMPLETE` (`3#32`), atomically transitions `*oncePtr` to
   `ONCE_RUNNING` (`1#32`) via `__aarch64_cas4_acq`, invokes the `&mut dyn FnMut(&OnceState)`
   closure (`fnPtr` at `[vtablePtr + 0x20]`) via `blr x9` with `x0 = closurePtr`, and transitions
   `*oncePtr` to `ONCE_COMPLETE` (`0#32`) via `__aarch64_swp4_rel` without waking futex waiters.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Already-completed contract for `Once::call(oncePtr, ignore_poisoning, closurePtr, vtablePtr, panicLoc)`:
    when `[oncePtr] = ONCE_COMPLETE` (`0#32`), returns without invoking the closure or atomics. -/
@[expose] def onceCallCompleteSpec (oncePtr : BitVec 64) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧ oncePtr.toNat % 4 = 0⌝ ∗
    ptsToU32 oncePtr .full Pure.ONCE_COMPLETE
  post := fun _ _ =>
    ptsToU32 oncePtr .full Pure.ONCE_COMPLETE

#derive_abi_frames onceCallCompleteSpec

/-- Closure contract for `&mut dyn FnMut(&OnceState)` invoked by `Once::call` with `x0 = closurePtr`. -/
@[expose] def onceClosureSpec (closurePtr : BitVec 64) (closureStack : Nat)
    (closurePre closurePost : SepProp) : AbiSpec where
  stackNeed := closureStack
  pre := fun rb => ⌜rb.x0 = closurePtr⌝ ∗ closurePre
  post := fun _ _ => closurePost

#derive_abi_frames onceClosureSpec

/-- First-initialization contract for `Once::call`: transitions `[oncePtr]` from `ONCE_INCOMPLETE`
    (`3#32`) to `ONCE_COMPLETE` (`0#32`) while transforming `closurePre` into `closurePost` via
    the closure function pointer `fnPtr` at `[vtablePtr + 0x20]`, for any `ignore_poisoning` (`w1`). -/
@[expose] def onceCallIncompleteSpec (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) : AbiSpec where
  stackNeed := 96 + closureStack
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧
      oncePtr.toNat % 4 = 0 ∧
      rb.x2 = closurePtr ∧
      rb.x3 = vtablePtr⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE ∗
    ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
    closurePre
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 oncePtr .full Pure.ONCE_COMPLETE ∗
    ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
    closurePost

#derive_abi_frames onceCallIncompleteSpec

private theorem bv64_and3_eq_zero_of_mod4 {p : BitVec 64} (h : p.toNat % 4 = 0) :
    (p &&& 3#64 == 0#64) = true := by
  refine beq_iff_eq.mpr ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h0 : i = 0
  · subst h0
    have hp0 : p.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit]; omega
    rw [hp0]; rfl
  · by_cases h1 : i = 1
    · subst h1
      have hp1 : p.getLsbD 1 = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
      rw [hp1]; rfl
    · have h3 : (3#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi]
        simp only [BitVec.getElem_eq_testBit_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.testBit, Nat.shiftRight_eq_div_pow, bne_eq_false_iff_eq]
        have h4 : 4 ≤ 2 ^ i := by
          have : 2 ≤ i := by omega
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) this
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      rw [h3, Bool.and_false]

private theorem ptsToUninit_split_24_4_1_19 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 19) := by
  have h1 := ptsToUninit_split p 4 20 (by decide)
  have h2 := ptsToUninit_split (p + 4#64) 1 19 (by decide)
  have h5 : (p + 4#64) + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h5]

private theorem reclaim_once_state24 (p : BitVec 64) (v : BitVec 32) (sb : BitVec 8) :
    (ptsTo p .full (leBytes32 v) ∗ ptsTo (p + 4#64) .full [sb] ∗ ptsToUninit (p + 5#64) 19) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split_24_4_1_19 p]
  have h1 : ptsTo p .full (leBytes32 v) ⊢ |==> ptsToUninit p 4 := by
    simpa [leBytes32] using ptsTo_uninit_of_full p (leBytes32 v)
  have h2 : ptsTo (p + 4#64) .full [sb] ⊢ |==> ptsToUninit (p + 4#64) 1 := by
    simpa using ptsTo_uninit_of_full (p + 4#64) [sb]
  refine Entails.trans (sepConj_mono h1 (sepConj_mono_left _ h2)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  exact bupd_sepConj _ _

theorem once_call_complete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oncePtr : BitVec 64)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
      ctx
      (onceCallCompleteSpec oncePtr) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.SyncV4 in
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower := onceCallComplete_lower_l2 (onExit := onExit) (envCtx := envCtx) hcode
  intro rb cap hsp hcap
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [] => ptsToU32 oncePtr .full Pure.ONCE_COMPLETE
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [onceCallCompleteSpec, allocaRes, allocaResAux, onceCallComplete_l2, wpFnTerm]
    change ((⌜rb.x0 = oncePtr ∧ oncePtr.toNat % 4 = 0⌝ ∗
        ptsToU32 oncePtr .full Pure.ONCE_COMPLETE) ∗
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } onceCallComplete_l2 ab
        _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = oncePtr ∧ oncePtr.toNat % 4 = 0⌝ ∗
      ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU32 oncePtr .full Pure.ONCE_COMPLETE ∗ ptsToUninit (ab 0) 24) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, honce_al⟩ => ?_
    refine pure_sepConj_elim_left fun hab0_bnd => ?_
    -- Block 0: assert aligned, loadAtm 0#32, branch on (x1 &&& 1) != 0
    wp_erased_enter
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool, hx0]
          exact bv64_and3_eq_zero_of_mod4 honce_al) ?_
    refine wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) (a := oncePtr) (dq := .full) (bs := leBytes32 0#32)
      (by simp [envGet, hx0]) (by simp [leBytes32]) ?_
    rw [val_decodeLE_w32]
    wp_erased_pure
    wp_erased_term
    have hpt0 : ptsTo oncePtr .full (leBytes32 0#32) = ptsToU32 oncePtr .full Pure.ONCE_COMPLETE := rfl
    rw [hpt0]
    have hret6 : (ptsToU32 oncePtr .full Pure.ONCE_COMPLETE ∗ ptsToUninit (ab 0) 24) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } onceCallComplete_l2 ab
          (fun rets => |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗ postV4 rets))
          (fun rets => |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗ postV4 rets))
          (fun out _ => onExit out) 6 [] := by
      wp_erased_enter
      wp_erased_term
      dsimp only [postV4]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 24 ∗ ptsToU32 oncePtr .full Pure.ONCE_COMPLETE) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm))
    cases ((rb.x1 &&& 1#64) != 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 1 → Block 7 → Block 8 → Block 6
      wp_erased_enter
      wp_erased_term
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [ite_eq_right_of_eq_false _ _ (by decide)]
      wp_erased_enter
      wp_erased_term
      rw [ite_eq_right_of_eq_false _ _ (by decide)]
      exact hret6
    · simp only [↓reduceIte]
      -- Block 2 → Block 4 → Block 6
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [ite_eq_left_of_eq_true _ _ (by decide)]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [ite_eq_left_of_eq_true _ _ (by decide)]
      exact hret6
  · intro pc'
    dsimp only [onceCallCompleteSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

@[fn_spec "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"]
theorem once_call_complete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oncePtr : BitVec 64)
    (hsym :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx
      (onceCallCompleteSpec oncePtr) := by
  rw [hsym]
  exact once_call_complete_atom_ok oncePtr hcode

theorem once_call_incomplete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hven_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
      ctx
      (onceCallIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
        dqLse dqVtab lseFlag closureStack closurePre closurePost) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.SyncV4 in
  let casV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 _, .int .w64 _, .int .w64 x2 =>
            ⌜x2.toNat % 4 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            ptsToU32 x2 .full Pure.ONCE_INCOMPLETE
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 x0, .int .w64 x1, .int .w64 x2], .int .w64 ret0 =>
            ⌜ret0 = Pure.ONCE_INCOMPLETE.zeroExtend 64⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            ptsToU32 x2 .full
              (if Pure.ONCE_INCOMPLETE == x0.truncate 32 then x1.truncate 32 else Pure.ONCE_INCOMPLETE)
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let swpV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 _, .int .w64 x1 =>
            ⌜x1.toNat % 4 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            ptsToU32 x1 .full Pure.ONCE_RUNNING
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 x0, .int .w64 x1], .int .w64 ret0 =>
            ⌜ret0 = Pure.ONCE_RUNNING.zeroExtend 64⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            ptsToU32 x1 .full (x0.truncate 32)
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let fnV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 x0, .int .w64 _ => ⌜x0 = closurePtr⌝ ∗ closurePre
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [] => closurePost
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 3 1 ∧ spec = casV4) ∨
        (sym = 1 ∧ ccId = ccId_gpr 2 1 ∧ spec = swpV4)
      callsInd := fun ptr ccId spec => ptr = fnPtr ∧ ccId = ccId_gpr 2 0 ∧ spec = fnV4 }
  have hCasFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) casV4) := by
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
      (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hcas
    dsimp only [aarch64Cas4AcqSpec, casV4, readCallConvArgs, readCallConvRets, cc3_1, List.map]
    refine pure_sepConj_elim_left fun ⟨hret, _⟩ => ?_
    exact pure_sepConj_intro_left hret Entails.rfl
  have hSwpFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv) swpV4) := by
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 0)
      (callConvToCallSig?_cc2_1 0 .sysv) (Nat.le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hswp
    dsimp only [aarch64Swp4RelSpec, swpV4, readCallConvArgs, readCallConvRets, cc2_1, List.map]
    refine pure_sepConj_elim_left fun ⟨hret, _⟩ => ?_
    exact pure_sepConj_intro_left hret Entails.rfl
  have hFnFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 0 closureStack .sysv) fnV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc2_0) (stackNeed := closureStack)
      (callConvToCallSig?_cc2_0 closureStack .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hfn
  have hLower := onceCall_lower_incomplete_l2 (envCtx := envCtx) closureStack
    hcode hven_cas1 hven_cas2 hven_swp
    (fun spec h => by rcases h with ⟨_, _, rfl⟩ | ⟨h2, _⟩; exact hCasFn; contradiction)
    (fun spec h => by rcases h with ⟨h1, _⟩ | ⟨_, _, rfl⟩; contradiction; exact hSwpFn)
    (fun ptr spec ⟨hptr, _, hspec⟩ => hptr ▸ hspec ▸ hFnFn)
  intro rb cap hsp hcap
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [] =>
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU32 oncePtr .full Pure.ONCE_COMPLETE ∗
      ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
      closurePost
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [onceCallIncompleteSpec, allocaRes, allocaResAux, onceCall_l2, wpFnTerm]
    change ((⌜rb.x0 = oncePtr ∧ oncePtr.toNat % 4 = 0 ∧ rb.x2 = closurePtr ∧ rb.x3 = vtablePtr⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE ∗
        ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePre) ∗
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } onceCall_l2 ab
        _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = oncePtr ∧ oncePtr.toNat % 4 = 0 ∧ rb.x2 = closurePtr ∧ rb.x3 = vtablePtr⌝ ∗
      ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
      closurePre ∗ ptsToUninit (ab 0) 24) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, honce_al, hx2, hx3⟩ => ?_
    refine pure_sepConj_elim_left fun hab0_bnd => ?_
    -- Common join point: Block 8 -> Block 10 -> ret []
    have hBlock8 : ∀ (sb : BitVec 64),
        (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_RUNNING ∗
          ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePre ∗ ptsToUninit (ab 0) 24) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } onceCall_l2 ab
          (fun rets => |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗ postV4 rets))
          (fun rets => |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗ postV4 rets))
          (fun out _ => onExit out) 8
          [.int .w64 sb, .int .w64 oncePtr, .int .w64 closurePtr, .int .w64 vtablePtr] := by
      intro sb
      rw [ptsToUninit_split_24_4_1_19 (ab 0)]
      wp_erased_enter
      wp_erased_pure
      wp_erased_load
      wp_erased_pure
      wp_erased_store
      wp_erased_pure
      wp_erased_store
      wp_erased_pure
      refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (spec := fnV4)
        (F := ptsTo (ab 0) .full (leBytes32 0#32) ∗ ptsTo (ab 0 + 4#64) .full [sb.truncate 8] ∗
          ptsToUninit (ab 0 + 5#64) 19 ∗ ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_RUNNING)
        (by exact ⟨rfl, rfl, rfl⟩) ?_ ?_
      · simp only [fnV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or,
          arm64V4Arch_logic_sepConj]
        change _ ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢ closurePre ∗
          (ptsTo (ab 0) .full (leBytes32 0#32) ∗ ptsTo (ab 0 + 4#64) .full [sb.truncate 8] ∗
            ptsToUninit (ab 0 + 5#64) 19 ∗ ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_RUNNING)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left trivial Entails.rfl)
      · intro fnRets
        rw [arm64V4Arch_logic_sepConj]
        rcases fnRets with _ | _
        · dsimp only [fnV4]
          wp_erased_pure
          wp_erased_load
          wp_erased_pure
          refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
            (spec := swpV4)
            (F := ptsTo (ab 0) .full (leBytes32 0#32) ∗ ptsTo (ab 0 + 4#64) .full [sb.truncate 8] ∗
              ptsToUninit (ab 0 + 5#64) 19 ∗ ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
              closurePost)
            (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
          · simp only [swpV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or,
              arm64V4Arch_logic_sepConj]
            change _ ⊢ _
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_RUNNING) ∗
              (ptsTo (ab 0) .full (leBytes32 0#32) ∗ ptsTo (ab 0 + 4#64) .full [sb.truncate 8] ∗
                ptsToUninit (ab 0 + 5#64) 19 ∗ ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
                closurePost)) ?_
            exact sepConj_mono_left _ (pure_sepConj_intro_left honce_al Entails.rfl)
          · intro swpRets
            rw [arm64V4Arch_logic_sepConj]
            rcases swpRets with _ | ⟨sr0, _ | _⟩
            · dsimp only [swpV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            · cases sr0 with
              | int srw swpVal => cases srw with
                | w64 =>
                  simp only [swpV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜swpVal = Pure.ONCE_RUNNING.zeroExtend 64⌝ ∗
                    (ptsTo (ab 0) .full (leBytes32 0#32) ∗ ptsTo (ab 0 + 4#64) .full [sb.truncate 8] ∗
                      ptsToUninit (ab 0 + 5#64) 19) ∗
                    (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_COMPLETE ∗
                      ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePost)) ?_
                  refine pure_sepConj_elim_left fun hswpEq => ?_
                  have hswp1 : swpVal = 1#64 := hswpEq
                  subst hswp1
                  wp_erased_pure
                  wp_erased_term
                  rw [ite_eq_left_of_eq_true _ _ (by decide)]
                  -- Block 10: ret []
                  wp_erased_enter
                  wp_erased_term
                  refine Entails.trans (sepConj_mono_left _ (reclaim_once_state24 (ab 0) 0#32 (sb.truncate 8))) ?_
                  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                  dsimp only [postV4]
                  rw [← ptsToUninit_split_24_4_1_19 (ab 0)]
                  exact sepConj_mono_left _
                    (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm))
                | _ => dsimp only [swpV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
              | _ => dsimp only [swpV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            · dsimp only [swpV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · dsimp only [fnV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    -- Block 0: assert aligned, loadAtm 3#32, branch on (x1 &&& 1) != 0
    wp_erased_enter
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool, hx0]
          exact bv64_and3_eq_zero_of_mod4 honce_al) ?_
    refine wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) (a := oncePtr) (dq := .full) (bs := leBytes32 3#32)
      (by simp [envGet, hx0]) (by simp [leBytes32]) ?_
    rw [val_decodeLE_w32]
    wp_erased_pure
    wp_erased_term
    have hpt3 : ptsTo oncePtr .full (leBytes32 3#32) = ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE := rfl
    rw [hpt3]
    simp only [BitVec.zero_or, hx0, hx2, hx3]
    cases ((rb.x1 &&& 1#64) != 0#64)
    · -- Arm 2: ignore_poisoning = false -> Block 1 -> 11 -> 14 -> 15 (CAS) -> 17 -> 8
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      wp_erased_term
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [ite_eq_left_of_eq_true _ _ (by decide)]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [ite_eq_right_of_eq_false _ _ (by decide)]
      -- Block 15: call CAS(3, 1, oncePtr) -> 17 -> 8
      wp_erased_enter
      wp_erased_pure
      refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (spec := casV4)
        (F := ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePre ∗ ptsToUninit (ab 0) 24)
        (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
      · simp only [casV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or,
          arm64V4Arch_logic_sepConj]
        change _ ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE) ∗ _) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left honce_al Entails.rfl)
      · intro casRets
        rw [arm64V4Arch_logic_sepConj]
        rcases casRets with _ | ⟨cr0, _ | _⟩
        · dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · cases cr0 with
          | int crw casVal => cases crw with
            | w64 =>
              simp only [casV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜casVal = Pure.ONCE_INCOMPLETE.zeroExtend 64⌝ ∗
                (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_RUNNING ∗
                  ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePre ∗ ptsToUninit (ab 0) 24)) ?_
              refine pure_sepConj_elim_left fun hcasEq => ?_
              have hcas3 : casVal = 3#64 := hcasEq
              subst hcas3
              wp_erased_pure
              wp_erased_term
              rw [ite_eq_left_of_eq_true _ _ (by decide)]
              -- Block 17 -> Block 8
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              exact hBlock8 0#64
            | _ => dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    · -- Arm 1: ignore_poisoning = true -> Block 2 -> 3 (CAS) -> 7 -> 8
      simp only [↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      rw [ite_eq_right_of_eq_false _ _ (by decide)]
      -- Block 3: call CAS(3, 1, oncePtr) -> 7 -> 8
      wp_erased_enter
      wp_erased_pure
      refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (spec := casV4)
        (F := ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePre ∗ ptsToUninit (ab 0) 24)
        (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
      · simp only [casV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or,
          arm64V4Arch_logic_sepConj]
        change _ ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_INCOMPLETE) ∗ _) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left honce_al Entails.rfl)
      · intro casRets
        rw [arm64V4Arch_logic_sepConj]
        rcases casRets with _ | ⟨cr0, _ | _⟩
        · dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · cases cr0 with
          | int crw casVal => cases crw with
            | w64 =>
              simp only [casV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜casVal = Pure.ONCE_INCOMPLETE.zeroExtend 64⌝ ∗
                (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 oncePtr .full Pure.ONCE_RUNNING ∗
                  ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗ closurePre ∗ ptsToUninit (ab 0) 24)) ?_
              refine pure_sepConj_elim_left fun hcasEq => ?_
              have hcas3 : casVal = 3#64 := hcasEq
              subst hcas3
              wp_erased_pure
              wp_erased_term
              rw [ite_eq_left_of_eq_true _ _ (by decide)]
              -- Block 7 -> Block 8
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              exact hBlock8 _
            | _ => dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · dsimp only [casV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · intro pc'
    dsimp only [onceCallIncompleteSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

@[fn_spec "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"]
theorem once_call_incomplete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hsym :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hven_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx
      (onceCallIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
        dqLse dqVtab lseFlag closureStack closurePre closurePost) := by
  rw [hsym]
  exact once_call_incomplete_atom_ok lseAddr oncePtr closurePtr vtablePtr fnPtr
    dqLse dqVtab lseFlag closureStack closurePre closurePost
    hcode hven_cas1 hven_cas2 hven_swp hcas hswp hfn

/-- Ready-to-use `Once::call` initialization theorem wiring `__aarch64_cas4_acq` and
    `__aarch64_swp4_rel` directly from `CodeAtomLoaded` in `ctx`. -/
theorem once_call_incomplete_builtins_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hsym :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hsym_cas :
      pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id)
    (hsym_swp :
      pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl)
    (hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl)
    (hven_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        oncePtr closurePtr vtablePtr fnPtr dqLse dqVtab lseFlag closureStack
        closurePre closurePost) :=
  once_call_incomplete_sym_ok (pl.symAddr "__aarch64_have_lse_atomics")
    oncePtr closurePtr vtablePtr fnPtr dqLse dqVtab lseFlag closureStack closurePre closurePost
    hsym hcode hven_cas1 hven_cas2 hven_swp
    (AbiCallOk.mono_ctx hcode_cas (aarch64_cas4_acq_sym_ok dqLse lseFlag Pure.ONCE_INCOMPLETE hsym_cas))
    (AbiCallOk.mono_ctx hcode_swp (aarch64_swp4_rel_sym_ok dqLse lseFlag Pure.ONCE_RUNNING hsym_swp))
    hfn

end VerifiedLibraries.RustStd

end
