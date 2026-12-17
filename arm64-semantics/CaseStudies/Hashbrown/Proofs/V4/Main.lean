/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.RustMain
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartAt
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.LangStartClosureV4
import CaseStudies.Hashbrown.Generated.V4.LangStartVtableShimV4
import CaseStudies.Hashbrown.Generated.V4.CMainV4

/-!
# Layout-Generic `hashbrown_cli` Entrypoint Proofs (`CaseStudies.Hashbrown.Proofs.V4.Main`)

Verifies the `std::rt::lang_start` wrappers (`backtraceAtom`, 20 B; `langStartClosureAtom` and
`langStartVtableShimAtom`, 28 B each; `.data.rel.ro` vtable `langStartVtableDataAtom`) and the C-ABI
entrypoint `main` (`mainAtom`, 64 B, `@[fn_spec "main"]`) strictly over `pl : LinkPlacement`,
`MallocngIface`, `HashbrownTableAlloc`, and `RustStdIface`, parameterized over `hrust_main`
(`rustMainSpec`). `langStartClosureAtom`, `langStartVtableShimAtom`, and `mainAtom` are proved via
ProofLib V4 `Shallow` over `Generated.{LangStartClosureV4,LangStartVtableShimV4,CMainV4}`, while the
uninitialized-`STDOUT` path delegates to
`VerifiedLibraries.RustStd.lang_start_internal_uninit_ready_at_sym_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.LangStartClosureV4
open CaseStudies.Hashbrown.Generated.V4.LangStartVtableShimV4
open CaseStudies.Hashbrown.Generated.V4.CMainV4

attribute [local irreducible] langStartSigActionsPost

/-! ## 1. Wrapper Symbols, Static Placement, & Code Context -/

abbrev backtraceSym : String :=
  "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28___rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cli"

abbrev langStartClosureSym : String :=
  "_RNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cli"

abbrev langStartVtableShimSym : String :=
  "_RNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cli"

abbrev mainSym : String := "main"

abbrev langStartVtableGlobalAtom : ObjDataAtom := langStartVtableDataAtom

/-- Static symbol-to-atom, non-null global, and direct-branch (`veneerAt = none`) conditions for
    the `hashbrown_cli` C-ABI `main` and `lang_start` wrapper atoms.
    Every field defaults to `by decide` so `Link.lean` discharges `{}` in 1 line. -/
structure HashbrownMainPlacement (pl : LinkPlacement) : Prop where
  sym_main : pl.symAddr "main" = pl.atomAddr mainAtom.id := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  ven_closure_bt : pl.veneerAt langStartClosureAtom.id 0xc = none := by decide
  ven_vtable_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none := by decide
  ven_c_main_ls : pl.veneerAt mainAtom.id 0x30 = none := by decide

/-- Persistent `CodeAtomLoaded` and `RODataAtomLoaded` bundle for `hashbrown_cli`'s `lang_start`
    wrappers and C `main` entrypoint. -/
@[expose] def HashbrownMainCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded backtraceAtom pl ∗
  CodeAtomLoaded langStartClosureAtom pl ∗
  CodeAtomLoaded langStartVtableShimAtom pl ∗
  CodeAtomLoaded mainAtom pl ∗
  RODataAtomLoaded langStartVtableDataAtom pl

instance instSepPersistentHashbrownMainCodeCtx (pl : LinkPlacement) :
    SepPersistent (HashbrownMainCodeCtx pl) := by
  unfold HashbrownMainCodeCtx; infer_instance

/-- Extract 8-byte alignment and the `+0x28` (`Fn::call`) `.abs64` vtable slot pointing to
    `langStartClosureAtom` from `RODataAtomLoaded langStartVtableDataAtom pl`. -/
theorem langStartVtable_fn_slot (pl : LinkPlacement) :
    RODataAtomLoaded langStartVtableDataAtom pl ⊢
      ⌜(pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0⌝ ∗
      ptsToU64 (pl.atomAddr langStartVtableDataAtom.id + 40#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) := by
  have hdup : RODataAtomLoaded langStartVtableDataAtom pl ⊢
      RODataAtomLoaded langStartVtableDataAtom pl ∗
        RODataAtomLoaded langStartVtableDataAtom pl := by
    rw [← pers_dup (RODataAtomLoaded langStartVtableDataAtom pl)]; exact Entails.rfl
  refine Entails.trans hdup (sepConj_mono ?_
    (roDataAtomLoaded_abs64_slot (atom := langStartVtableDataAtom) (pl := pl) (off := 0x28)))
  refine Entails.trans (roDataAtomLoaded_bounds langStartVtableDataAtom pl) ?_
  apply pure_elim; rintro ⟨hal, hbnd⟩
  apply pure_intro
  change (pl.atomAddr langStartVtableDataAtom.id).toNat % 8 = 0 at hal
  change (pl.atomAddr langStartVtableDataAtom.id).toNat + 48 ≤ 2 ^ 48 at hbnd
  have hlt : (pl.atomAddr langStartVtableDataAtom.id).toNat + 40 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, show (40#64 : BitVec 64).toNat = 40 from rfl, Nat.mod_eq_of_lt hlt]
  omega

/-! ## 2. `backtrace` Leaf & ProofLib V4 `lang_start` Closure / Vtable Shim -/

/-- AAPCS64 contract for zero-argument `fn() -> ExitCode` (`u8` in `w0` low byte). -/
@[expose] def exitCodeFnSpec (retByte : BitVec 8) (fnStack : Nat)
    (fnPre fnPost : SepProp) : AbiSpec where
  stackNeed := fnStack
  pre := fun _ => fnPre
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost

#derive_abi_frames exitCodeFnSpec

/-- AAPCS64 contract for `__rust_begin_short_backtrace(f: fn() -> ExitCode) -> ExitCode` (`x0 = f`). -/
@[expose] def backtraceSpec (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat)
    (fnPre fnPost : SepProp) : AbiSpec where
  stackNeed := 16 + fnStack
  pre := fun rb => ⌜rb.x0 = fnAddr⌝ ∗ fnPre
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost

#derive_abi_frames backtraceSpec

/-- `__rust_begin_short_backtrace` (`backtraceAtom`, 20 B) calls `blr x0` after allocating a
    16-byte frame record and returns `rb'.x0.truncate 8 = retByte`. -/
theorem backtrace_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr backtraceAtom.id) ctx
      (backtraceSpec fnAddr retByte fnStack fnPre fnPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [backtraceSpec]
  apply Reaches.assert_pure (φ := rb.x0 = fnAddr) (by sep_frame)
  intro hx0
  sym_stack_alloc 16
  rw [show 16 + fnStack - 16 = fnStack by omega]
  sym_steps 2
  have hsp' : (rb.sp - 16#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 16 ≤ rb.sp.toNat; omega))]
    change (rb.sp.toNat - 16) % 16 = 0
    omega
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn { rb with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } ∗
      StackBelow (rb.sp - 16#64) fnStack ∗
      (exitCodeFnSpec retByte fnStack fnPre fnPost).pre { rb with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (by dsimp only [exitCodeFnSpec]; sep_perm) ?_
  refine step_atom_blr_frameX30 (atom := backtraceAtom) (pl := pl) (off := 8) (rn := .x0)
    (exitCodeFnSpec_frameX30 retByte fnStack fnPre fnPost)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by dsimp [MachineRegs.readReg64]; exact hx0) hsp' (Nat.le_refl _) hfn ?_
  intro rb_ret hcs
  have hpc12 : (pl.atomAddr backtraceAtom.id + BitVec.ofNat 64 8) + 4#64 =
      pl.atomAddr backtraceAtom.id + BitVec.ofNat 64 12 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc12]
  dsimp only [exitCodeFnSpec]
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retByte) (by sep_frame)
  intro hret
  have hrb_sp : rb_ret.sp = rb.sp - 16#64 := hcs.sp_eq
  have hrb_x29 : rb_ret.x29 = rb.sp - 16#64 := hcs.x29_eq
  have hreg_norm :
      regsOwn rb_ret = regsOwn { rb_ret with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } := by
    congr 1; cases rb_ret; simp_all
  rw [hreg_norm]
  sym_steps
  sym_stack_free
  rw [show fnStack + 16 = 16 + fnStack by omega]
  sym_ret

@[fn_spec "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28___rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cli"]
theorem backtrace_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr backtraceSym = pl.atomAddr backtraceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr backtraceSym) ctx
      (backtraceSpec fnAddr retByte fnStack fnPre fnPost) := by
  rw [hsym]
  exact backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode hfn

private theorem setWidth32_and_ff_eq (x : BitVec 64) :
    (BitVec.setWidth 32 x &&& 255#32) = (x.truncate 8).zeroExtend 32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.zeroExtend, BitVec.truncate]
  have h255 : ∀ (j : Nat) (hj : j < 32), (255#32)[j] = decide (j < 8) := by decide
  rw [h255 i hi]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem trunc32_and_ff_eq (x : BitVec 64) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x &&& 0xff#32))) =
      (x.truncate 8).zeroExtend 32 := by
  rw [← setWidth32_and_ff_eq x]
  ext i hi
  simp [BitVec.truncate, BitVec.zeroExtend]

private def backtraceV4Spec (ccId : CallConvId) (fnAddr : BitVec 64) (retByte : BitVec 8)
    (fnPre fnPost : SepProp) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 x0] => ⌜x0 = fnAddr⌝ ∗ fnPre
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 r0] => ⌜r0.truncate 8 = retByte⌝ ∗ fnPost
    | _ => ⌜False⌝

private theorem lang_start_closure_v4_shared_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entry : BitVec 64) (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (ccTable : CallConvTable Arm64Loc)
    (abPred : (AllocaId → BitVec 64) → Prop)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      (∀ (ccId : CallConvId) (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        readCallConvArgs calleeCc = (fun rb => [.int .w64 rb.x0]) →
        readCallConvRets calleeCc = (fun rb => [.int .w64 rb.x0]) →
        callConvToCallSig? calleeCc (16 + fnStack) .sysv = some sig →
        envCtx.calls 0 ccId spec →
        pl.isUndefWeakTarget (.atom backtraceAtom.id 0) = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom backtraceAtom.id 0) 0)
          (V4CallSpec.toCallSpec sig spec))) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx langStartClosure_cc
        (langStartClosure_hints.frameSize + (16 + fnStack)) .sysv abPred langStartClosure_l2) :
    AbiCallOk onExit entry ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ c spec => spec = backtraceV4Spec c fnAddr retByte fnPre fnPost
      callsInd := fun _ _ _ => False
      callConvs := ccTable }
  have hLow := hLower envCtx (fun ccId calleeCc sig spec hArgs hRets hSig hEq => by
    subst hEq
    refine ⟨rfl, ?_⟩
    have hEqAddr : pl.resolveTarget (.atom backtraceAtom.id 0) 0 = pl.atomAddr backtraceAtom.id := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [hEqAddr]
    refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
      (fun rb => by
        rw [hArgs]
        dsimp only [backtraceV4Spec, backtraceSpec]
        exact Entails.rfl)
      (fun rb rb' => by
        rw [hArgs, hRets]
        dsimp only [backtraceV4Spec, backtraceSpec]
        exact Entails.rfl)
      (backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode_bt hfn))
  let dataOrig : Origin := { ext := { base := mainDataPtr, len := 8 }, kind := .immut dqData }
  let initMem : MemState := mkMem1 dataOrig (leBytes64 fnAddr)
  refine abiCallOk_of_regionLiftTerm_noTpidrWith_noAllocas
    (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [], exits := [] })
    (pre := fun _ args w =>
      args = [.int .w64 mainDataPtr] ∧
      mainDataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      w = { mem := initMem, user := fnPre })
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl (by dsimp only [langStartMainCallbackSpec, langStartClosure_hints]; omega) hLow
    (fun rb => by
      dsimp only [langStartMainCallbackSpec]
      have hVa : ptsToU64 mainDataPtr dqData fnAddr ⊢
          ⌜mainDataPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 mainDataPtr dqData fnAddr := by
        refine assert_pure_left ?_
        unfold ptsToU64
        have hne : leBytes64 fnAddr ≠ [] := by
          intro h; have := congrArg List.length h; simp [leBytes64] at this
        refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro ?_)
        have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        have hlen : (leBytes64 fnAddr).length = 8 := by simp [leBytes64]
        omega
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜rb.x0 = mainDataPtr⌝ ∗ (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)) ?_
      apply pure_sepConj_elim_left; intro hx0
      refine Entails.trans (sepConj_mono_left fnPre hVa) ?_
      rw [sepConj_assoc]
      apply pure_sepConj_elim_left; intro hNoWrap
      refine Entails.trans ?_ (sepExists_intro _ { mem := initMem, user := fnPre })
      refine pure_sepConj_intro_left
        ⟨by change [Val.int W.w64 rb.x0] = _; rw [hx0], hNoWrap, rfl⟩ ?_
      simp only [interpWorld_atom_eq, sepPropState_interp, initMem, interp_mkMem1_eq, dataOrig,
        Kind.dq]
      unfold ptsToU64
      v4_frame)
    (fun rb ab _hAb => by
      intro args w F ⟨hArgs, hNoWrap, hw⟩ _hExits
      subst hArgs; subst hw
      change (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) sepPropState _ ∗ F) ⊢ _
      wp_erased_steps
      have hWs : initMem.WellSized := wellSized_mkMem1 (by simp [dataOrig, leBytes64])
      have hRes : Resolves initMem.origins mainDataPtr MemW.w64.bytes
          { origin := 0, off := 0, len := 8 } :=
        ⟨rfl, dataOrig, rfl, hNoWrap, by simp [dataOrig], by simp [dataOrig]⟩
      refine wpOps_load_world (wMem := .w64) (s := { origin := 0, off := 0, len := 8 }) (o := dataOrig)
        (by rfl) rfl hRes hWs ?_
      have hDec : Val.decodeLE .w64 (initMem.readSlice { origin := 0, off := 0, len := 8 }) =
          Val.int W.w64 fnAddr := by
        change Val.decodeLE .w64 ((leBytes64 fnAddr).take 8) = _
        rw [List.take_of_length_le (by simp [leBytes64])]
        exact val_decodeLE_w64 fnAddr
      rw [hDec]
      simp only [interpWorld_atom_eq, sepPropState_interp]
      wp_erased_call rfl with (interp (L := AtomSep.IPM.instIpmLogicAtomSep) initMem ∗ F)
      · dsimp only [backtraceV4Spec]
        refine Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      · intro rets
        dsimp only [backtraceV4Spec]
        rcases rets with _ | ⟨rv0, _ | _⟩
        · simp only; exact pure_sepConj_elim_left False.elim
        · cases rv0 with
          | int wr r0 =>
            cases wr
            · simp only; exact pure_sepConj_elim_left False.elim
            · simp only; exact pure_sepConj_elim_left False.elim
            · simp only; exact pure_sepConj_elim_left False.elim
            · rw [sepConj_assoc]
              apply pure_sepConj_elim_left; intro hret
              wp_erased_steps
              conv => pattern (V4Block.term _); whnf
              wp_erased_steps
              dsimp only [langStartMainCallbackSpec]
              exact retPost_intro fun rb' hRet => by
                have hr0' : rb'.x0 = BitVec.zeroExtend 64 (BitVec.truncate 32 r0 &&& 255#32) := by
                  change [Val.int W.w64 rb'.x0] = _ at hRet
                  injection (List.cons.inj hRet).1
                rw [hr0', trunc32_and_ff_eq, hret]
                simp only [initMem, interp_mkMem1_eq, dataOrig, Kind.dq]
                unfold ptsToU64
                exact pure_sepConj_intro_left trivial (by v4_frame)
          | _ => simp only; exact pure_sepConj_elim_left False.elim
        · simp only; exact pure_sepConj_elim_left False.elim)

/-- `lang_start` closure (`langStartClosureAtom`, 28 B) satisfies `langStartMainCallbackSpec`
    with `retCode = retByte.zeroExtend 32` and `mainStack = 32 + fnStack`. -/
theorem lang_start_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (_htp : fnPre ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ fnPre)
    (hcode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartClosureAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  have hven : ctx ⊢ AtomVeneersLoaded langStartClosureAtom pl := by
    refine Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    have hmem : r.offset = 0xc := by
      have hall : (langStartClosureAtom.relocs.all fun r' =>
          !(r'.kind == .call26 || r'.kind == .jump26) || r'.offset == 0xc) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp hall r hr
      cases hkind with
      | inl h => simp [h] at h1; exact h1
      | inr h => simp [h] at h1; exact h1
    rw [hmem]; exact hven_bt
  exact lang_start_closure_v4_shared_ok (pl.atomAddr langStartClosureAtom.id)
    mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    langStartClosure_ccTable
    (FrameChunksAbLayout langStartClosure_hints.frameSize langStartClosure_hints.chunks)
    hcode_bt hfn
    (fun envCtx hCall =>
      langStartClosure_lowerSoundWith onExit pl ctx envCtx (16 + fnStack)
        (fun _ => 16 + fnStack) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hlu hSig hc => by
          simp only [langStartClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          simp only [langStartClosure_ccTable, langStartClosure_ccEntries, List.find?] at hlu
          injection hlu with hcc; subst hcc
          exact hCall _ _ sig spec rfl rfl hSig hc))

@[fn_spec "_RNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cli"]
theorem lang_start_closure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (htp : fnPre ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ fnPre)
    (hsym : pl.symAddr langStartClosureSym = pl.atomAddr langStartClosureAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartClosureAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr langStartClosureSym) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  rw [hsym]
  exact lang_start_closure_atom_ok mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    htp hcode hcode_bt hven_bt hfn

private theorem langStartVtableShim_eq_closure :
    langStartVtableShim_cc = langStartClosure_cc ∧
    langStartVtableShim_hints.frameSize = langStartClosure_hints.frameSize ∧
    langStartVtableShim_l2 = langStartClosure_l2 := by
  decide +kernel

/-- `FnOnce::call_once` vtable shim (`langStartVtableShimAtom`, 28 B) satisfies the identical
    `langStartMainCallbackSpec` contract. -/
theorem lang_start_vtable_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (_htp : fnPre ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ fnPre)
    (hcode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr langStartVtableShimAtom.id) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  have hven : ctx ⊢ AtomVeneersLoaded langStartVtableShimAtom pl := by
    refine Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    have hmem : r.offset = 0xc := by
      have hall : (langStartVtableShimAtom.relocs.all fun r' =>
          !(r'.kind == .call26 || r'.kind == .jump26) || r'.offset == 0xc) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp hall r hr
      cases hkind with
      | inl h => simp [h] at h1; exact h1
      | inr h => simp [h] at h1; exact h1
    rw [hmem]; exact hven_bt
  rcases langStartVtableShim_eq_closure with ⟨hCc, hFs, hL2⟩
  exact lang_start_closure_v4_shared_ok (pl.atomAddr langStartVtableShimAtom.id)
    mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    langStartVtableShim_ccTable
    (FrameChunksAbLayout langStartVtableShim_hints.frameSize langStartVtableShim_hints.chunks)
    hcode_bt hfn
    (fun envCtx hCall => by
      have hL := langStartVtableShim_lowerSoundWith onExit pl ctx envCtx (16 + fnStack)
        (fun _ => 16 + fnStack) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hlu hSig hc => by
          simp only [langStartVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          simp only [langStartVtableShim_ccTable, langStartVtableShim_ccEntries, List.find?] at hlu
          injection hlu with hcc; subst hcc
          exact hCall _ _ sig spec rfl rfl hSig hc)
      rwa [hCc, hFs, hL2] at hL)

@[fn_spec "_RNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cli"]
theorem lang_start_vtable_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (htp : fnPre ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ fnPre)
    (hsym : pl.symAddr langStartVtableShimSym = pl.atomAddr langStartVtableShimAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr langStartVtableShimSym) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  rw [hsym]
  exact lang_start_vtable_shim_atom_ok mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    htp hcode hcode_bt hven_bt hfn

/-! ## 3. Uninitialized-`STDOUT` `lang_start_internal` via `VerifiedLibraries.RustStd.LangStartAt` -/

private theorem mmapAnonRwSpecAt_gib64 : mmapAnonRwSpecAt .gib64 = mmapAnonRwSpec := by
  unfold mmapAnonRwSpecAt mmapAnonRwSpec
  congr 1; funext rb
  simp only [VaGranularity.slotBytes, vaSlotsAt_gib64]

private theorem langStartMuslDeps_to_at_gib64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {tp auxvPtr : BitVec 64} {dqThr dqLibc dqAuxv dq1 dq2 : Dfrac}
    {thrByte : BitVec 8} {auxPairs : List (BitVec 64 × BitVec 64)}
    {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    (d : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2) :
    LangStartMuslDepsAt .gib64 onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2 where
  poll_ok := d.poll_ok
  signal_ok := d.signal_ok
  sysconf_ok := d.sysconf_ok
  sigaction_query_ok := d.sigaction_query_ok
  sigaction_set_ok := d.sigaction_set_ok
  sigaltstack_query_ok := d.sigaltstack_query_ok
  sigaltstack_set_ok := d.sigaltstack_set_ok
  sigaltstack_disable_ok := d.sigaltstack_disable_ok
  getauxval_ok := d.getauxval_ok
  mmap_ok := mmapAnonRwSpecAt_gib64 ▸ d.mmap_ok
  mprotect_ok := d.mprotect_ok
  munmap_ok := d.munmap_ok
  errno_ok := d.errno_ok

/-- `std::rt::lang_start_internal` on the uninitialized-`STDOUT` path (`Once = 3#32`,
    `StdoutPayloadZero pl`), delegating directly to
    `VerifiedLibraries.RustStd.lang_start_internal_uninit_ready_at_sym_ok .gib64`. -/
private theorem lang_start_internal_uninit_ready_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp)
    (hpl : RustStdPlacement pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hdeps : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr ctx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  have hls_code : ctx ⊢ langStartCodeCtx pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hst_code : ctx ⊢ stdoutCleanupUninitCodeCtx pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx, stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hlk : StdoutCleanupUninitLinked pl :=
    { hpl.toLangStartLinked with
      stdout_bound48 := hpl.stdout_bound48
      ven_stdout_cl_out72 := hpl.ven_stdout_cl_out72
      ven_stdout_cl_once := hpl.ven_stdout_cl_once }
  intro rb cap hsp_al hcap
  let argsFrame : SepProp :=
    ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3
  have hmain_args : AbiCallOk onExit mainFnAddr ctx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp rb.x2 rb.x3 dqLse dqPanic dqLibc dq1 dq2 lseFlag
          stdinBytes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp rb.x2 rb.x3 dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest))) := by
    refine AbiCallOk.conseq (Nat.le_refl mainStack) (fun r => ?_) (fun r r' => ?_)
      (AbiCallOk.frame argsFrame hmain)
    · dsimp only [AbiSpec.frame, langStartMainCallbackSpec, langStartMainArgsEnvPre, argsFrame]
      sep_perm
    · dsimp only [AbiSpec.frame, langStartMainCallbackSpec, langStartMainArgsUninitPost, argsFrame]
      sep_perm
  have hat := lang_start_internal_uninit_ready_at_sym_ok .gib64 tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr rb.x2 rb.x3 retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
    dropGlueStack P_main lineWriterPost postMainRest hlk hls_code hst_code
    (langStartMuslDeps_to_at_gib64 hdeps) hmain_args rb cap hsp_al hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hat)
  · dsimp only [langStartInternalSpec, langStartInternalAtSpec, langStartEntryPre,
      langStartEntryPreAt]
    rw [vaSlotsAt_gib64]
    ipm enter as [hctx, hregs, hstk, [pure hp, hrest]]
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    ipm frame [hctx, hregs, hstk, hrest]
    ipm goal pure
    exact ⟨h1, h2, rfl, rfl, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · intro pc'
    dsimp only [langStartInternalSpec, langStartInternalAtSpec, langStartExitPostCommon,
      langStartExitPostAtCommon]
    exact Entails.rfl

/-! ## 4. C-ABI Entrypoint `main` (`hashbrownMainSpec` & `main_sym_ok`) -/

/-- Total stack requirement for C `main` (`32` B frame + `std::rt::lang_start_internal`). -/
abbrev hashbrownCMainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  32 + (256 + Nat.max 544
    (Nat.max (32 + rustMainStackNeed m ta rs)
      (192 + Nat.max (48 + Nat.max 144 rs.deallocStackNeed) 304)))

/-- End-to-end AAPCS64 contract for C `main(argc, argv) -> i32` (`mainAtom`, 64 B):
    initializes the Rust runtime via `lang_start_internal`, invokes `hashbrown_cli::main` through
    the vtable closure + `__rust_begin_short_backtrace`, flushes/cleans up `Stdout` across both
    `cliFinalSc origStdin = false` and `cliFinalSc origStdin = true`, and returns
    `rb'.x0 = (cliExitByte origStdin).zeroExtend 64`. -/
@[expose] def hashbrownMainSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64)
    (dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin outInit errInit : List (BitVec 8)) (e1 e2 : FdEntry)
    (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := hashbrownCMainStackNeed m ta rs
  pre := fun _ =>
    ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdinStream origStdin ∗
    stdoutStream outInit ∗
    stderrStream errInit ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2 ∗
    sigActionsOwn (fun _ => {}) ∗
    sigMaskOwn 0#64 ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗
    ta.InitHeap 0 physInit slotsInit
  post := fun rb rb' =>
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
        dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      langStartSigActionsPost ∗
      sigMaskOwn 0#64 ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗
      StdinInstanceReady pl m ∗
      stdoutReentrantLockUnlocked pl ∗
      stdoutLineWriterCleaned pl ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      stdinStream [] ∗
      stdoutStream (outInit ++ cliFinalOut origStdin) ∗
      stderrStream (errInit ++ cliFinalErr origStdin) ∗
      fdOwn 1#64 dq1 e1 ∗
      fdOwn 2#64 dq2 e2 ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

private theorem cliExitByte_eq_zero_or_one (stdin : List (BitVec 8)) :
    cliExitByte stdin = 0#8 ∨ cliExitByte stdin = 1#8 := by
  unfold cliExitByte
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem cliExitByte_zeroExtend64_truncate8 (stdin : List (BitVec 8)) :
    ((cliExitByte stdin).zeroExtend 64).truncate 8 = cliExitByte stdin := by
  rcases cliExitByte_eq_zero_or_one stdin with h | h <;> simp [h]

private theorem cliExitByte_zeroExtend32_signExtend64 (stdin : List (BitVec 8)) :
    ((cliExitByte stdin).zeroExtend 32).signExtend 64 = (cliExitByte stdin).zeroExtend 64 := by
  rcases cliExitByte_eq_zero_or_one stdin with h | h <;> simp [h]

private def cMainCallSpec (pl : LinkPlacement)
    (tp auxvPtr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat) (P_user lineWriterPost postUserRest : SepProp) : CallSpec :=
  CallSpec.fn2 (32 + (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))))
    (pre := fun _ _ =>
      ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
        (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
      ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
      physMem (altStackTotalPgLen auxPairs) ∗
      vaSlots 2 ∗ P_user)
    (post := fun x0 x1 r0 => ∃ₛ base : BitVec 64,
      ⌜r0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixPostGlobals pl tp base ((x0.truncate 32).signExtend 64) x1
        dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗
      stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postUserRest)

private theorem shl32_ashr32_eq_sxtw (a : BitVec 64) :
    (a <<< 32).sshiftRight 32 = (a.truncate 32).signExtend 64 := by
  ext i hi
  simp only [BitVec.truncate, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_signExtend, BitVec.getElem_setWidth]
  by_cases h : i < 32
  · have hlt : 32 + i < 64 := by omega
    have hge : ¬ (32 + i < 32) := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp [h, hlt, hge, hsub]
    rfl
  · have hge : ¬ (32 + i < 64) := by omega
    simp [h, hge, BitVec.msb, BitVec.getMsbD]

private theorem c_main_of_lang_start_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat) (P_user lineWriterPost postUserRest : SepProp)
    (hcode_main : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hvtab_ro : ctx ⊢ RODataAtomLoaded langStartVtableDataAtom pl)
    (hcl_vtab :
      ctx ⊢ ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
        (pl.atomAddr rtCleanupClosureAtom.id))
    (hven_ls : pl.veneerAt mainAtom.id 0x30 = none)
    (hls : ∀ mainDataPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
        (langStartInternalSpec pl tp auxvPtr mainDataPtr
          (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id)
          retCode dqTidOut dqLse dqThr dqLibc dqAuxv .discarded .discarded dqOnce
          dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
          mainStack dropGlueStack
          (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
          lineWriterPost
          (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest))) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cMainCallSpec pl tp auxvPtr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce
        dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
        mainStack dropGlueStack P_user lineWriterPost postUserRest).toAbiSpec := by
  have hven : ctx ⊢ AtomVeneersLoaded mainAtom pl := by
    refine Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    have hmem : r.offset = 0x30 := by
      have hall : (mainAtom.relocs.all fun r' =>
          !(r'.kind == .call26 || r'.kind == .jump26) || r'.offset == 0x30) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp hall r hr
      cases hkind with
      | inl h => simp [h] at h1; exact h1
      | inr h => simp [h] at h1; exact h1
    rw [hmem]; exact hven_ls
  let lsNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  let vtabPtr := pl.atomAddr langStartVtableDataAtom.id
  let lsPreBody : BitVec 64 → SepProp := fun mainDataPtr =>
    ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
    ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗ ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user
  let lsV4Spec : CallConvId → BitVec 64 → V4CallSpec SepProp := fun ccId mainDataPtr =>
    { cc := ccId
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 _, .int .w64 x4] =>
          ⌜x0 = mainDataPtr ∧ x1 = vtabPtr ∧ x4 = 0#64⌝ ∗ lsPreBody mainDataPtr
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 _, .int .w64 x2, .int .w64 x3, .int .w64 _], [.int .w64 r0] =>
          ∃ₛ base : BitVec 64,
            ⌜r0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
              base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
            tpidrOwn .discarded tp ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
            langStartUnixPostGlobals pl tp base x2 x3 dqPanic dqRoot dqPoison ∗
            ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
            ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
            sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
            physMem (altStackTotalPgLen auxPairs - 4096) ∗
            stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
            ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
            ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        match cMain_hints.syms.find? (fun d => d.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none => 0#64
      calls := fun _ c spec => ∃ mainDataPtr, spec = lsV4Spec c mainDataPtr
      callsInd := fun _ _ _ => False
      callConvs := cMain_ccTable }
  have hLower := cMain_lowerSoundWith onExit pl ctx envCtx lsNeed (fun _ => lsNeed)
    hcode_main hven (fun _ _ => Nat.le_refl lsNeed)
    (fun desc calleeCc sig spec hmem hlu hSig hcall => by
      simp only [cMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      simp only [cMain_ccTable, cMain_ccEntries, List.find?] at hlu
      injection hlu with hcc; subst hcc
      rcases hcall with ⟨mainDataPtr, rfl⟩
      refine ⟨rfl, ?_⟩
      have hRes : pl.resolveTarget (.sym langStartInternalSym false) 0 =
          pl.symAddr langStartInternalSym := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hRes]
      have hvtab_slot : ctx ⊢
          ⌜(vtabPtr + 40#64).toNat % 8 = 0⌝ ∗
          ptsToU64 (vtabPtr + 40#64) .discarded (pl.atomAddr langStartClosureAtom.id) :=
        Entails.trans hvtab_ro (langStartVtable_fn_slot pl)
      have hSigEq : sig = CallSig.c 5 1 lsNeed .sysv := (Option.some.inj hSig).symm
      subst hSigEq
      refine fnSpecAt_of_abiCallOk ?_
      rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
      rw [AbiCallOk.def_iff]
      intro rb cap hsp hcap
      have hBase := hls mainDataPtr
      rw [AbiCallOk.def_iff] at hBase
      have hReach := hBase rb cap hsp hcap
      refine Reaches.conseq ?_ (fun pc' => ?_) hReach
      · dsimp only [V4CallSpec.toAbiSpec, langStartInternalSpec, langStartEntryPre]
        have hArgs5 : readCallConvArgs
            { argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
              retLocs := [Arm64Loc.x0], preservedLocs := Arm64Loc.aapcs64Preserved,
              argTys := [Ty.int W.w64, Ty.int W.w64, Ty.int W.w64, Ty.int W.w64, Ty.int W.w64],
              retTys := [Ty.int W.w64] } rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
        rw [hArgs5]
        dsimp only [lsV4Spec, lsPreBody]
        have hdup1 : ctx ⊢ ctx ∗ (⌜(vtabPtr + 40#64).toNat % 8 = 0⌝ ∗
            ptsToU64 (vtabPtr + 40#64) .discarded (pl.atomAddr langStartClosureAtom.id)) :=
          Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hvtab_slot)
        have hdup2 : ctx ⊢ ctx ∗
            ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
              (pl.atomAddr rtCleanupClosureAtom.id) :=
          Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcl_vtab)
        refine Entails.trans (sepConj_mono_left _ (Entails.trans hdup1 (sepConj_mono_left _ hdup2))) ?_
        ipm enter as [[[hctx, hcl], [pure hvtab_al, hvtab]], hregs, hstk, [pure hargs, [pure hpre, hrest]]]
        rcases hargs with ⟨hx0, hx1, hx4⟩
        rcases hpre with ⟨htp_al, he1, he2, haux51, haux_nz, haux_bnd⟩
        ipm frame [hctx, hregs, hstk, hcl, hvtab]
        ipm goal split
        · exact ⟨hx0, hx1, by rw [hx4]; rfl, hvtab_al, htp_al, he1, he2, haux51, haux_nz, haux_bnd⟩
        · ipm have [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hslot, hpu] from hyp hrest
          ipm frame!
      · dsimp only [V4CallSpec.toAbiSpec, langStartInternalSpec, langStartExitPostCommon]
        refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        have hArgs5 : readCallConvArgs
            { argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
              retLocs := [Arm64Loc.x0], preservedLocs := Arm64Loc.aapcs64Preserved,
              argTys := [Ty.int W.w64, Ty.int W.w64, Ty.int W.w64, Ty.int W.w64, Ty.int W.w64],
              retTys := [Ty.int W.w64] } rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
        have hRets5 : readCallConvRets
            { argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
              retLocs := [Arm64Loc.x0], preservedLocs := Arm64Loc.aapcs64Preserved,
              argTys := [Ty.int W.w64, Ty.int W.w64, Ty.int W.w64, Ty.int W.w64, Ty.int W.w64],
              retTys := [Ty.int W.w64] } rb' =
            [.int .w64 rb'.x0] := rfl
        rw [hArgs5, hRets5]
        dsimp only [lsV4Spec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine sepExists_elim fun base => Entails.trans ?_ (sepExists_intro _ base)
        ipm enter as [pure hp, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, _, hp9, hp10, _, hp11, hp12, hp13, hp14, hp15, [hp16, hp17, hp18, hp19, [hslot, hp20]]]
        ipm frame!)
    (fun desc hmem => by
      simp only [cMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> rfl)
  let cSpec := cMainCallSpec pl tp auxvPtr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
    mainStack dropGlueStack P_user lineWriterPost postUserRest
  let auxvOrig : Origin :=
    { ext := { base := auxvPtr, len := (encodeAuxvPairs auxPairs).length }, kind := .immut dqAuxv }
  let initMem : MemState := mkMem1 auxvOrig (encodeAuxvPairs auxPairs)
  let initUser (ab : AllocaId → BitVec 64) : SepProp :=
    ptsToUninit (ab 0) 16 ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
    ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗ P_user
  let prePure : Prop :=
    (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
    (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
    auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64
  refine abiCallOk_of_regionLiftTerm_noTpidrWith
    (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [], exits := [] })
    (pre := fun rb ab args w =>
      args = [.int .w64 rb.x0, .int .w64 rb.x1] ∧
      prePure ∧
      (ab 0).toNat + 16 ≤ 2 ^ 64 ∧
      w = { mem := initMem, user := initUser ab })
    (exitPost := fun _ _ _ => False)
    rfl rfl (Nat.le_refl _) hLower
    (fun rb ab _hAb => by
      dsimp only [cSpec, cMainCallSpec, CallSpec.toAbiSpec, CallSpec.fn2]
      change (_ ∗ allocaRes [{ size := 16, align := 8 }] ab) ⊢ _
      rw [allocaRes_singleton]
      refine Entails.trans (by dsimp only [initUser]; sep_perm :
        _ ⊢ ⌜prePure⌝ ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
          (ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ initUser ab ∗ emp)) ?_
      apply pure_sepConj_elim_left; intro hPre
      apply pure_sepConj_elim_left; intro hAllBnd
      refine Entails.trans ?_ (sepExists_intro _ { mem := initMem, user := initUser ab })
      refine pure_sepConj_intro_left ⟨rfl, hPre, hAllBnd, rfl⟩ ?_
      simp only [interpWorld_atom_eq, sepPropState_interp, initMem, interp_mkMem1_eq, auxvOrig,
        Kind.dq]
      v4_frame)
    (fun rb ab _hAb => by
      intro args w F ⟨hArgs, hPre, hAllBnd, hw⟩ _hExits
      subst hArgs; subst hw
      change (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) sepPropState _ ∗ F) ⊢ _
      simp only [interpWorld_atom_eq, sepPropState_interp, initMem, interp_mkMem1_eq, auxvOrig,
        Kind.dq, initUser]
      wp_erased_steps
      have hsym0 : arm64V4Arch.symAddr envCtx 0 = pl.symAddr rustMainSym := by
        change pl.resolveTarget (.sym rustMainSym false) 0 = pl.symAddr rustMainSym
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      have hsym1 : arm64V4Arch.symAddr envCtx 1 = vtabPtr := by
        change pl.resolveTarget (.atom langStartVtableDataAtom.id 0) 0 = vtabPtr
        simp [vtabPtr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      wp_erased_call ⟨ab 0 + 8#64, rfl⟩ with (ptsToUninit (ab 0) 8 ∗ F)
      · dsimp only [lsV4Spec, lsPreBody]
        refine Entails.trans ?_
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hsym1, rfl⟩
            (pure_sepConj_intro_left hPre Entails.rfl)))
        have hSt : ptsTo (ab 0 + 8#64) .full (leBytes64 (arm64V4Arch.symAddr envCtx 0)) =
            ptsToU64 (ab 0 + 8#64) .full (pl.symAddr rustMainSym) := by
          rw [hsym0]; rfl
        rw [show ptsTo (ab 0 + 8#64) .full (leBytes64 (arm64V4Arch.symAddr envCtx 0)) =
            ptsToU64 (ab 0 + 8#64) .full (pl.symAddr rustMainSym) from hSt]
        sep_perm
      · intro rets
        dsimp only [lsV4Spec]
        rcases rets with _ | ⟨rv0, _ | _⟩
        · simp only; exact pure_sepConj_elim_left False.elim
        · cases rv0 with
          | int wr r0 =>
            cases wr
            · simp only; exact pure_sepConj_elim_left False.elim
            · simp only; exact pure_sepConj_elim_left False.elim
            · simp only; exact pure_sepConj_elim_left False.elim
            · rw [sepExists_sepConj_left]
              refine sepExists_elim fun base => ?_
              wp_erased_steps
              conv => pattern (V4Block.term _); whnf
              wp_erased_steps
              wp_alloca_reclaim
              exact retPost_intro fun rb' hRet => by
                have hr0' : rb'.x0 = r0 := by
                  change [Val.int W.w64 rb'.x0] = [Val.int W.w64 r0] at hRet
                  injection (List.cons.inj hRet).1
                dsimp only [cSpec, cMainCallSpec, CallSpec.toAbiSpec, CallSpec.fn2, CallSpec.a64,
                  CallSpec.listGetD, AbiVal.as64, CallSig.readArgs, CallSig.readRets, CallSig.c,
                  RegLoc.gprs, List.finRange, List.take, List.map, RegLoc.read, MachineRegs.readReg64]
                change _ ⊢ ∃ₛ base' : BitVec 64,
                  ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base'.toNat ∧
                    base'.toNat % PAGE_SIZE = 0 ∧ base'.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
                  tpidrOwn .discarded tp ∗
                  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
                  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                  MuslSigactionGlobals pl ∗
                  ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
                  ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
                  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
                  langStartUnixPostGlobals pl tp base' ((rb.x0.truncate 32).signExtend 64) rb.x1
                    dqPanic dqRoot dqPoison ∗
                  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
                  ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
                  sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
                  physMem (altStackTotalPgLen auxPairs - 4096) ∗
                  stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
                  ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postUserRest
                rw [hr0']
                refine Entails.trans ?_ (sepExists_intro _ base)
                rw [shl32_ashr32_eq_sxtw rb.x0, BitVec.zero_or]
                v4_frame
          | _ => simp only; exact pure_sepConj_elim_left False.elim
        · simp only; exact pure_sepConj_elim_left False.elim)

@[fn_spec "main"]
theorem main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64)
    (dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin outInit errInit : List (BitVec 8)) (e1 e2 : FdEntry)
    (physInit slotsInit : Nat)
    (hpl : HashbrownMainPlacement pl)
    (hpl_rs : RustStdPlacement pl)
    (hmusl : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs origStdin e1 e2)
    (hmain_code : ctx ⊢ HashbrownMainCodeCtx pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hrust_main : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp 1#64 dqCap .discarded .full dqLse dqPanic lseFlag
        origStdin outInit errInit physInit slotsInit)) :
    AbiCallOk onExit (pl.symAddr "main") ctx
      (hashbrownMainSpec pl m ta rs tp auxvPtr
        dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs origStdin outInit errInit e1 e2 physInit slotsInit) := by
  rw [hpl.sym_main]
  have hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcode_cl : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcode_cm : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hvtab_ro : ctx ⊢ RODataAtomLoaded langStartVtableDataAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcl_vtab := Entails.trans hrs rs.cleanup_vtable_slot
  let rmNeed := rustMainStackNeed m ta rs
  let netBudget := Pure.hashbrownNetBudget origStdin.length
  let outAfter := outInit ++ cliFinalOut origStdin
  let errAfter := errInit ++ cliFinalErr origStdin
  let retByte := cliExitByte origStdin
  let retCode := retByte.zeroExtend 32
  let P_user :=
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdoutStream outInit ∗
    stderrStream errInit ∗
    ta.InitHeapCore 0 physInit slotsInit
  let lineWriterPost := m.HeapCore netBudget 64 ∗ stdoutStream outAfter
  let postUserRest :=
    StdinInstanceReady pl m ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdinStream [] ∗
    stderrStream errAfter ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  let fnFrame :=
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
  let fnPre :=
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    ErrnoOwn ∗ stdinStream origStdin ∗ P_user ∗ fnFrame
  have hfnPre_tp : fnPre ⊢ ∃ₛ tp' : BitVec 64, tpidrOwn .discarded tp' ∗ fnPre := by
    dsimp only [fnPre]
    refine Entails.trans ?_ (sepExists_intro _ tp)
    have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
      Entails.of_eq (pers_dup _)
    exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  have hbase_call : ∀ (hstdin_len : origStdin.length ≤ HashbrownCliMaxStdin)
      (hphys_in : hashbrownMainPhysNeed origStdin.length ≤ physInit)
      (hslots_in : hashbrownMainSlotsNeed ≤ slotsInit)
      (htp_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0),
      AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
        (hashbrownMainSpec pl m ta rs tp auxvPtr
          dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs origStdin outInit errInit e1 e2 physInit slotsInit) := by
    intro hstdin_len hphys_in hslots_in htp_al
    have hinvs : StdoutCliInvs pl tp 1#64 :=
      { stdout_nonnull := hpl.stdout_nonnull
        tid_nonnull := by decide
        tls_align := htp_al }
    have hrust_framed := AbiCallOk.frame fnFrame hrust_main
    have hpre_rust : ∀ r, (exitCodeFnSpec retByte rmNeed fnPre emp).pre r ⊢
        ((rustMainSpec pl m ta rs tp 1#64 dqCap .discarded .full dqLse dqPanic lseFlag
          origStdin outInit errInit physInit slotsInit).frame fnFrame).pre r := fun _ => by
      dsimp only [AbiSpec.frame, exitCodeFnSpec, rustMainSpec, fnPre, P_user, StdoutCliEnv,
        stdinGlobalPanicCountSym, globalPanicCountSym]
      rw [show StdoutCliOwn pl m true outInit =
            RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outInit from rfl,
        ta.initHeap_eq_errno_sep 0 physInit slotsInit]
      ipm enter as [h1, h2, h3, h4, h5, h6, [hp1, hp2, hp3, hp4, hp5, hp6, hp7], hfr]
      ipm frame!
    have hc := c_main_of_lang_start_ok tp auxvPtr retCode
      .full dqLse dqThr dqLibc dqAuxv .full dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs origStdin e1 e2
      (32 + rmNeed) (48 + Nat.max 144 rs.deallocStackNeed)
      P_user lineWriterPost postUserRest
      hcode_cm hvtab_ro hcl_vtab hpl.ven_c_main_ls
      (fun mainDataPtr => by
        cases hsc : cliFinalSc origStdin
        · -- `cliFinalSc origStdin = false`: `STDOUT` initialized during `rustMainSym`
          let fnPost :=
            langStartMainInitPost pl tp .full dqLse .full dqPanic dqLibc lseFlag
              (StdoutLineWriterReady pl m [] ∗ m.HeapCore netBudget 64 ∗ stdoutStream outAfter)
              postUserRest
          have hfn_ok : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
              (exitCodeFnSpec retByte rmNeed fnPre fnPost) := by
            refine AbiCallOk.conseq (Nat.le_refl rmNeed) hpre_rust (fun _ rb' => ?_) hrust_framed
            dsimp only [AbiSpec.frame, exitCodeFnSpec, rustMainSpec, fnPost, langStartMainInitPost,
              postUserRest, fnFrame, StdoutCliEnv, stdinGlobalPanicCountSym, globalPanicCountSym,
              netBudget, outAfter, errAfter, retByte]
            rw [hsc,
              show StdoutCliOwn pl m false (outInit ++ cliFinalOut origStdin) =
                StdoutInstanceReady pl m [] ∗ stdoutStream (outInit ++ cliFinalOut origStdin) from rfl,
              m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
            ipm enter as [[pure h0, h1, [h2, h3, h4, h5], [h6, h7], h8, h9, h10, h11, h12, h13], [hf1, hf2, hf3]]
            ipm have [_, hs1, hs2, hs3, hs4] consuming h6 by stdoutReady_to_cleanup pl m []
            ipm frame!
            rw [h0]; exact cliExitByte_zeroExtend64_truncate8 origStdin
          have hclos := lang_start_closure_atom_ok mainDataPtr (pl.symAddr rustMainSym) .full
            retByte rmNeed fnPre fnPost hfnPre_tp hcode_cl hcode_bt hpl.ven_closure_bt hfn_ok
          have hclos' : AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
              (langStartMainCallbackSpec mainDataPtr retCode (32 + rmNeed)
                (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag origStdin e1 e2
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user))
                (langStartMainInitPost pl tp .full dqLse .full dqPanic dqLibc lseFlag
                  (StdoutLineWriterReady pl m [] ∗ m.HeapCore netBudget 64 ∗ stdoutStream outAfter)
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest))) := by
            refine AbiCallOk.conseq (Nat.le_refl (32 + rmNeed)) (fun _ => ?_) (fun _ _ => ?_) hclos
            · dsimp only [langStartMainCallbackSpec, langStartMainEnvPre, fnPre, fnFrame]
              sep_perm
            · dsimp only [langStartMainCallbackSpec, langStartMainInitPost, fnPost, retCode]
              sep_perm
          have hls0 := rs.lang_start_internal_ok hrs tp auxvPtr mainDataPtr
            (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) retCode
            .full dqLse dqThr dqLibc dqAuxv .discarded .discarded .full dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs origStdin [] outAfter e1 e2
            (32 + rmNeed) netBudget 64
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)
            hmusl hclos'
          rw [List.append_nil] at hls0
          exact hls0
        · -- `cliFinalSc origStdin = true`: `STDOUT` never initialized during `rustMainSym`
          let fnPost :=
            langStartMainUninitPost pl tp .full dqLse dqPanic dqLibc lseFlag
              (StdoutPayloadZero pl) (lineWriterPost ∗ postUserRest)
          have hfn_ok : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
              (exitCodeFnSpec retByte rmNeed fnPre fnPost) := by
            refine AbiCallOk.conseq (Nat.le_refl rmNeed) hpre_rust (fun _ rb' => ?_) hrust_framed
            dsimp only [AbiSpec.frame, exitCodeFnSpec, rustMainSpec, fnPost, langStartMainUninitPost,
              lineWriterPost, postUserRest, fnFrame, StdoutCliEnv, stdinGlobalPanicCountSym,
              globalPanicCountSym, netBudget, outAfter, errAfter, retByte]
            rw [hsc,
              show StdoutCliOwn pl m true (outInit ++ cliFinalOut origStdin) =
                RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream (outInit ++ cliFinalOut origStdin) from rfl,
              m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
            ipm enter as [[pure h0, h1, [h2, h3, h4, h5], [h6, h7], h8, h9, h10, h11, h12, h13], [hf1, hf2, hf3]]
            ipm have [_, hs1, hs2, hs3] consuming h6 by stdoutGlobal_rwInit_split pl
            ipm frame!
            rw [h0]; exact cliExitByte_zeroExtend64_truncate8 origStdin
          have hclos := lang_start_closure_atom_ok mainDataPtr (pl.symAddr rustMainSym) .full
            retByte rmNeed fnPre fnPost hfnPre_tp hcode_cl hcode_bt hpl.ven_closure_bt hfn_ok
          have hclos' : AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
              (langStartMainCallbackSpec mainDataPtr retCode (32 + rmNeed)
                (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag origStdin e1 e2
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user))
                (langStartMainUninitPost pl tp .full dqLse dqPanic dqLibc lseFlag
                  (StdoutPayloadZero pl)
                  (lineWriterPost ∗
                    (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)))) := by
            refine AbiCallOk.conseq (Nat.le_refl (32 + rmNeed)) (fun _ => ?_) (fun _ _ => ?_) hclos
            · dsimp only [langStartMainCallbackSpec, langStartMainEnvPre, fnPre, fnFrame]
              sep_perm
            · dsimp only [langStartMainCallbackSpec, langStartMainUninitPost, fnPost, retCode]
              sep_perm
          exact lang_start_internal_uninit_ready_sym_ok tp auxvPtr mainDataPtr
            (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) retCode
            .full dqLse dqThr dqLibc dqAuxv .discarded .discarded dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs origStdin e1 e2
            (32 + rmNeed) (48 + Nat.max 144 rs.deallocStackNeed)
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
            lineWriterPost
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)
            hpl_rs hrs_code hmusl hclos')
    refine AbiCallOk.conseq (Nat.le_refl (hashbrownCMainStackNeed m ta rs))
      (fun _ => ?_) (fun rb rb' => ?_) hc
    · dsimp only [hashbrownMainSpec, cMainCallSpec, CallSpec.toAbiSpec, CallSpec.fn2, P_user]
      rw [ta.initHeap_eq_errno_sep 0 physInit slotsInit]
      apply pure_sepConj_elim_left
      rintro ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ ?_
      sep_perm
    · change (∃ₛ base : BitVec 64,
        ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
        tpidrOwn .discarded tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
          dqPanic dqRoot dqPoison ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
        ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
        sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
        physMem (altStackTotalPgLen auxPairs - 4096) ∗
        stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ postUserRest) ⊢ _
      dsimp only [hashbrownMainSpec, lineWriterPost, postUserRest,
        netBudget, outAfter, errAfter, retCode, retByte]
      apply sepExists_mono; intro base
      rw [cliExitByte_zeroExtend32_signExtend64 origStdin,
        m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
      sep_perm
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hashbrownMainSpec]
  apply Reaches.assert_pure
    (φ := (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit)
    (by sep_frame)
  rintro ⟨htp_al, hstdin_len, hphys_in, hslots_in⟩
  exact hbase_call hstdin_len hphys_in hslots_in htp_al rb _ hsp (Nat.le_refl _)

end CaseStudies.Hashbrown.Proofs.V4

end
