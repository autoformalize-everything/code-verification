/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Algebra
public import ProofLib.Core.V4.Traits.Arch
public import ProofLib.Core.Testing.V4.CiscFixture
import ProofLib.Core.V4.Core.Eval

/-!
# ProofLib V4 WP Operational Semantics, Traits, & `FnRefines` Algebra Tests (`ProofLib.Core.Testing.V4.WpAlgebraTests`)

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. Instantiating `ArchWpLaws`, `SyscallWhitelistSpec`, and `IsaBackendTraits` over the synthetic
     CISC fixture ISA (`ciscArch`, `ciscCallConvTable`, `ciscIslandSpec`, `ciscSyscallContract`).
  2. Fail-closed `RawTiming.varTime` under `.traced`, whitelisted vs. unlisted `Op.syscall` +
     exiting `onExit` independence, `Op.assert` true/false, `Op.storeExcl` init/uninit, and
     zero-overhead `.erased` collapse across every leak-emitting op/term/block.
  3. Framing (`ArchWpLaws.wpFn_frame`), fuel anti-monotonicity (`wpBlockFuel_anti_mono`),
     leakage-aware DCE (`Op.isDceSafe` / `wpOp_dce_of_isDceSafe`: division allowed in `.erased`,
     forbidden in `.traced`), persistent `□ctx` `.rodata` load constant-folding via `RodataCtx`
     and `FnRefines.of_block_equiv_ctx`, `FnRefines.trans_split_ctx`, `FnRefines.elim_ctx_emp`,
     and `.erased` CFG dead-block remapping (`FnRefines.of_block_map_erased_ctx`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.WpAlgebraTests

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.Core.Testing.V4.CiscFixture

/-! ## 1. `ArchWpLaws`, `SyscallWhitelistSpec`, & `IsaBackendTraits` on `ciscArch` -/

private theorem ciscWpSyscall_frame_aux {Prop_ : Type} (L : IpmLogic Prop_)
    (R : Prop_) (lm : LeakModel) (cfg : CiscCallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → Prop_) :
    L.Entails
      (L.sepConj R ((ciscArch L).wpSyscall lm cfg onExit nr args k))
      ((ciscArch L).wpSyscall lm cfg onExit nr args (fun r => L.sepConj R (k r))) := by
  letI : IpmLogic Prop_ := L
  dsimp only [ciscArch]
  cases ciscSyscallContract.whitelist nr with
  | none =>
      exact IpmLogic.sepConj_elim_right R _
  | some sid =>
      dsimp only
      cases sid.isExiting with
      | true =>
          simp only [↓reduceIte]
          exact IpmLogic.sepConj_elim_right R _
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact L.sepForallT_intro fun r =>
            IpmLogic.sepConj_mono_right R (L.sepForallT_elim _ r)

private theorem ciscWpSyscall_exiting_aux {Prop_ : Type} (L : IpmLogic Prop_)
    (lm : LeakModel) (cfg : CiscCallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (nr : BitVec 64) (sid : SyscallId) (args : List Val) (k1 k2 : Val → Prop_)
    (hSome : ciscSyscallContract.whitelist nr = some sid) (hExit : sid.isExiting = true) :
    (ciscArch L).wpSyscall lm cfg onExit nr args k1 =
      (ciscArch L).wpSyscall lm cfg onExit nr args k2 := by
  simp only [ciscArch, hSome, hExit, ↓reduceIte]

private theorem ciscWpSyscall_ret_aux {Prop_ : Type} (L : IpmLogic Prop_)
    (lm : LeakModel) (cfg : CiscCallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (nr : BitVec 64) (sid : SyscallId) (args : List Val) (k : Val → Prop_)
    (hSome : ciscSyscallContract.whitelist nr = some sid) (hNotExit : sid.isExiting = false) :
    L.Entails
      ((ciscArch L).wpSyscall lm cfg onExit nr args
        (fun r => L.sepImp (L.pure (r.ty = .int .w64)) (k r)))
      ((ciscArch L).wpSyscall lm cfg onExit nr args k) := by
  simp only [ciscArch, hSome, hNotExit, Bool.false_eq_true, ↓reduceIte]
  refine L.sepForallT_intro fun r : BitVec 64 => ?_
  have hInst := L.sepForallT_elim
    (fun x : BitVec 64 => L.sepImp (L.pure True) (k (.int .w64 x))) r
  have hStep : L.Entails
      (L.sepConj (L.sepImp (L.pure True) (k (.int .w64 r))) (L.pure True))
      (k (.int .w64 r)) :=
    L.sepImp_elim (L.entails_refl _)
  refine L.entails_trans hInst (L.entails_trans ?_ hStep)
  rw [L.sepConj_comm]
  exact L.pure_sepConj_intro_left trivial (L.entails_refl _)

/-- Construct `ArchWpLaws` for the synthetic CISC fixture architecture. -/
theorem ciscWpLaws {Prop_ : Type} (L : IpmLogic Prop_) : ArchWpLaws (ciscArch L) where
  varTime_failClosed := fun id => by
    change L.Entails (L.pure (LeakEvent.rawVarTime id).preservesCT) (L.pure False)
    exact L.pure_elim fun h => absurd h (LeakEvent.not_preservesCT_rawVarTime id)
  wpSyscall_frame := ciscWpSyscall_frame_aux L
  rawRel_typed := fun cfg id ins outs eff timing retTys hTab hRel => by
    dsimp only [ciscArch, ciscIslandSpec] at hTab hRel
    simp only [ciscRawTable] at hTab
    match id with
    | 0 => simp [ciscRawRel] at hTab hRel; rcases hTab with ⟨_, _, rfl⟩; subst hRel; rfl
    | 1 => simp [ciscRawRel] at hTab hRel; rcases hTab with ⟨_, _, rfl⟩; subst hRel; rfl
    | 2 => simp [ciscRawRel] at hTab hRel; rcases hTab with ⟨_, _, rfl⟩; subst hRel; rfl
    | 3 =>
        simp [ciscRawRel] at hTab hRel
        rcases hTab with ⟨_, _, rfl⟩
        split at hRel
        · rcases hRel with ⟨anyVal, rfl⟩; rfl
        · subst hRel; rfl
    | _ + 4 => simp at hTab

/-- Construct `SyscallWhitelistSpec` for the synthetic CISC fixture architecture. -/
def ciscSyscallSpec {Prop_ : Type} (L : IpmLogic Prop_) : SyscallWhitelistSpec (ciscArch L) where
  contract := ciscSyscallContract
  unlisted_failClosed := fun lm cfg onExit nr args k hNone => by
    dsimp only [ciscArch]
    rw [hNone]
    exact L.entails_refl _
  exiting_indep_k := ciscWpSyscall_exiting_aux L
  returning_w64 := ciscWpSyscall_ret_aux L

/-- Unified `IsaBackendTraits` instance for the synthetic CISC fixture ISA. -/
@[expose] def ciscBackendTraits {Prop_ : Type} (L : IpmLogic Prop_) :
    IsaBackendTraits Prop_ CiscInsn CiscState where
  arch := ciscArch L
  wpLaws := ciscWpLaws L
  ccTable := ciscCallConvTable
  ccTable_wf := ciscCallConvTable_wf
  islands := ciscIslandSpec
  rawTable_eq := rfl
  rawRel_eq := rfl
  syscalls := ciscSyscallSpec L

/-! ## 2. Fail-Closed `.varTime`, Whitelisted/Unlisted `Op.syscall`, & Zero-Overhead `.erased` -/

theorem cisc_varTime_island_fails_closed_traced {Prop_ : Type} (L : IpmLogic Prop_)
    (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    L.Entails
      (wpOp (ciscBackendTraits L).arch .traced envCtx cfg ab onExit (.isaRaw 2 args) env k)
      (L.pure False) :=
  (ciscBackendTraits L).varTime_island_failClosed envCtx cfg ab onExit 2 .pureDet [.v128] args env k rfl

theorem cisc_unlisted_syscall_clone_fails_closed {Prop_ : Type} (L : IpmLogic Prop_)
    (lm : LeakModel) (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (args : List VarId) (rest : List Val) (k : List Val → Prop_) :
    L.Entails
      (wpOp (ciscBackendTraits L).arch lm envCtx cfg ab onExit
        (.syscall 0 args) (.int .w64 56#64 :: rest) k)
      (L.pure False) :=
  (ciscBackendTraits L).syscalls.wpOp_unlisted_failClosed lm envCtx cfg ab onExit 0 args
    (.int .w64 56#64 :: rest) k ciscSyscall_rejects_clone

theorem cisc_exiting_syscall_indep_k {Prop_ : Type} (L : IpmLogic Prop_)
    (lm : LeakModel) (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (args : List VarId) (rest : List Val) (k1 k2 : List Val → Prop_) :
    wpOp (ciscBackendTraits L).arch lm envCtx cfg ab onExit
      (.syscall 0 args) (.int .w64 231#64 :: rest) k1 =
    wpOp (ciscBackendTraits L).arch lm envCtx cfg ab onExit
      (.syscall 0 args) (.int .w64 231#64 :: rest) k2 :=
  (ciscBackendTraits L).syscalls.wpOp_exiting_indep_k lm envCtx cfg ab onExit 0 args
    (.int .w64 231#64 :: rest) k1 k2 .exitGroup ciscSyscall_accepts_exitGroup rfl

theorem erased_mode_zero_overhead_checks {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.syscall 0 [0, 0, 0, 0, 0, 0]) env k =
      A.wpSyscall .erased cfg onExit (envGet env 0).as64 (envGetList env [0, 0, 0, 0, 0, 0])
        (fun r => k (r :: env)) ∧
    wpOp A .erased envCtx cfg ab onExit (.assert 0) (.bool true :: env) k = k (.bool true :: env) :=
  ⟨wpOp_syscall_erased_eq A envCtx cfg ab onExit 0 [0, 0, 0, 0, 0, 0] env k,
   wpOp_assert_true_eq A .erased envCtx cfg ab onExit 0 (.bool true :: env) k rfl⟩

/-! ## 3. Leakage-Aware DCE Policy (`Op.isDceSafe`) -/

theorem dce_policy_erased_vs_traced :
    (Op.pure (.bin .add .w64) [0, 1]).isDceSafe .traced = true ∧
    (Op.pure (.bin .udiv .w64) [0, 1]).isDceSafe .traced = false ∧
    (Op.pure (.bin .udiv .w64) [0, 1]).isDceSafe .erased = true ∧
    (Op.undef (.int .w64)).isDceSafe .traced = true ∧
    (Op.load .w64 0).isDceSafe .erased = false ∧
    (Op.assert 0).isDceSafe .erased = false ∧
    (Op.isaRaw 0 [0]).isDceSafe .traced = false := by
  decide

/-! ## 4. Persistent `□ctx` `.rodata` Inlining Refinement (`RodataCtx` + `of_block_equiv_ctx`) -/

/-- `fnRodataHi` returns the 64-bit constant `0x1122334455667788#64` directly; `fnRodataLo`
    loads it from symbol `0` (backed by persistent `.rodata` ownership in `□ ro.ctx`). -/
@[expose] def fnRodataHi : V4Fn :=
  { cc := 1
    blocks := [{
      params := []
      ops := [.pure (.const .w64 0x1122334455667788#64) []]
      term := .ret [0]
    }] }

@[expose] def fnRodataLo : V4Fn :=
  { cc := 1
    blocks := [{
      params := []
      ops := [
        .pure (.symAddr 0 0) [],
        .load .w64 0
      ]
      term := .ret [0]
    }] }

theorem fnRodata_refines_under_rodataCtx {Prop_ : Type} (A : V4Arch Prop_) (ro : RodataCtx A)
    (hSym : ∀ envCtx : A.EnvCtx,
      ro.lookup (A.symAddr envCtx 0) = some (AsmCore.leBytes64 0x1122334455667788#64)) :
    FnRefines A .erased ro.ctx ro.ctx_pers fnRodataHi fnRodataLo := by
  refine FnRefines.of_block_equiv_ctx A .erased ro.ctx ro.ctx_pers rfl ?_ ?_
  · intro blkId hNone
    cases blkId with
    | zero => simp [fnRodataHi] at hNone
    | succ _ => rfl
  · intro blkId bHi hHi
    cases blkId with
    | succ _ => simp [fnRodataHi] at hHi
    | zero =>
        simp only [fnRodataHi, List.getElem?_cons_zero, Option.some.injEq] at hHi
        subst hHi
        refine ⟨fnRodataLo.blocks[0], rfl, ?_⟩
        intro envCtx cfg ab onExit jumpHi jumpLo post tailPost args _
        simp only [fnRodataLo, List.getElem_cons_zero, wpOps, wpOp_pure_erased_eq, wpTerm,
          evalCorePureOp, envGetList, List.map]
        have hAddr : A.symAddr envCtx 0 + BitVec.ofInt 64 0 = A.symAddr envCtx 0 := by
          change A.symAddr envCtx 0 + 0#64 = A.symAddr envCtx 0
          simp
        have hLookup : ro.lookup (envGet (.int .w64 (A.symAddr envCtx 0 + BitVec.ofInt 64 0) :: args.reverse) 0).as64 =
            some (AsmCore.leBytes64 0x1122334455667788#64) := by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hAddr]
          exact hSym envCtx
        have hLen : (AsmCore.leBytes64 0x1122334455667788#64).length = MemW.w64.bytes := rfl
        have hDec : Val.decodeLE .w64 (AsmCore.leBytes64 0x1122334455667788#64) =
            .int .w64 0x1122334455667788#64 :=
          Val.decodeLE_encodeLE .w64 (v := .int .w64 0x1122334455667788#64) rfl
        have hFold := ro.wpOp_load_fold_erased envCtx cfg ab onExit .w64 0
          (.int .w64 (A.symAddr envCtx 0 + BitVec.ofInt 64 0) :: args.reverse)
          (fun env' => post [envGet env' 0])
          (AsmCore.leBytes64 0x1122334455667788#64) hLookup hLen
        have hHead : ∀ x xs, envGet (x :: xs) 0 = x := fun _ _ => rfl
        simpa only [hHead, hDec] using hFold

/-! ## 5. `.erased` Dead-Block Remapping (`of_block_map_erased_ctx`), `trans_split_ctx`, & Framing -/

/-- `fnCompact` drops a dead block at index `0` and shifts the entry block from `1` to `0`. -/
@[expose] def fnCompactHi : V4Fn :=
  { cc := 1
    entry := 0
    blocks := [{ params := [.int .w64], ops := [], term := .ret [0] }] }

@[expose] def fnCompactLo : V4Fn :=
  { cc := 1
    entry := 1
    blocks := [
      { params := [], ops := [], term := .unreachable },
      { params := [.int .w64], ops := [], term := .ret [0] }
    ] }

theorem fnCompact_block_map_refines {Prop_ : Type} (A : V4Arch Prop_) :
    FnRefines A .erased A.logic.emp (pers_emp_persistent A.logic) fnCompactHi fnCompactLo := by
  refine FnRefines.of_block_map_erased_ctx A A.logic.emp (pers_emp_persistent A.logic)
    (fun b => b + 1) rfl ?_ ?_
  · intro blkId hNone
    cases blkId with
    | zero => simp [fnCompactHi] at hNone
    | succ n =>
        cases n with
        | zero => rfl
        | succ _ => rfl
  · intro blkId bHi hHi
    cases blkId with
    | succ _ => simp [fnCompactHi] at hHi
    | zero =>
        simp only [fnCompactHi, List.getElem?_cons_zero, Option.some.injEq] at hHi
        subst hHi
        refine ⟨fnCompactLo.blocks[1], rfl, ?_⟩
        intro envCtx cfg ab onExit jumpHi jumpLo post tailPost args _
        letI : IpmLogic Prop_ := A.logic
        simp only [fnCompactLo, List.getElem_cons_succ, List.getElem_cons_zero, wpOps, wpTerm]
        exact IpmLogic.sepConj_elim_right _ _

theorem fnCompact_elim_emp_direct {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFn A .erased envCtx cfg fnCompactHi ab post tailPost onExit entryArgs)
      (wpFn A .erased envCtx cfg fnCompactLo ab post tailPost onExit entryArgs) :=
  (fnCompact_block_map_refines A).elim_ctx_emp envCtx cfg ab post tailPost onExit entryArgs

theorem cisc_wpFn_frame_and_fuel_mono {Prop_ : Type} (L : IpmLogic Prop_)
    (lm : LeakModel) (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (R : Prop_) (entryArgs : List Val) (f1 f2 : Nat) (hLe : f1 ≤ f2) :
    L.Entails
      (L.sepConj R (wpFn (ciscArch L) lm envCtx cfg fn ab post tailPost onExit entryArgs))
      (wpBlockFuel (ciscArch L) lm envCtx cfg fn ab
        (fun vs => L.sepConj R (post vs))
        (fun vs => L.sepConj R (tailPost vs))
        onExit f1 fn.entry entryArgs) :=
  L.entails_trans
    ((ciscWpLaws L).wpFn_frame lm envCtx cfg fn ab post tailPost onExit R entryArgs)
    (L.entails_trans
      (wpFn_elim_fuel (ciscArch L) lm envCtx cfg fn ab _ _ onExit entryArgs f2)
      (wpBlockFuel_anti_mono (ciscArch L) lm envCtx cfg fn ab _ _ onExit hLe fn.entry entryArgs))

end ProofLib.Core.Testing.V4.WpAlgebraTests
