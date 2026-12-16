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
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.V4.StartupTlsBaseV4
import VerifiedLibraries.MuslRust.Generated.LibcStartMainInitDecomp
import VerifiedLibraries.MuslRust.Generated.InitSspDecomp
import VerifiedLibraries.MuslRust.Generated.FuncsOnExitDecomp

/-!
# MuslRust CRT Stubs, `_init`/`_fini`, & `__do_init`/`__do_fini` (`VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy`)

Verifies `7` CRT startup/teardown helper functions in `MuslRust` via ProofLib V4 (`Shallow`):
1. `libc_start_main_initAtom` (`dummy`), `init_sspAtom` (`dummy1` / `__init_ssp`), and
   `funcs_on_exitAtom` (`dummy` / `__funcs_on_exit`): 1-instruction `ret` (`dummyNoopSpec`).
2. `_init` (`initAtom` + fallthrough `crtn_init_s3Atom`) and `_fini` (`finiAtom` + fallthrough
   `crtn_fini_s4Atom`): 16-byte CRT prologue/epilogue (`initFiniNoopSpec`).
3. `__do_init` (`do_initAtom`) and `__do_fini` (`do_finiAtom`) from GCC `crtbegin.o`: mark
   `__initialized` / `__finalized` := `1#8` and return cleanly when weak DWARF/atexit hooks
   (`__register_frame_info`, `__cxa_finalize`, `__deregister_frame_info`) resolve to `0#64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.LibcStartMainInitDecomp
open VerifiedLibraries.MuslRust.Generated.InitSspDecomp
open VerifiedLibraries.MuslRust.Generated.FuncsOnExitDecomp

private theorem dummy_v4_ok_fn {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn} {abiSpec : AbiSpec}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ emp)
    (hPost : ∀ rb rb' : MachineRegs, emp ⊢ abiSpec.post rb rb')
    (hAlloc : fn.allocas = [])
    (hBlk : fn.blocks[fn.entry]? = some { params := [], ops := [], term := .ret [] })
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx
      (Arm64EnvCtx.empty (fun _ => 0#64)) cc stackNeed .sysv fn) :
    AbiCallOk onExit entry ctx abiSpec := by
  let v4Spec : V4CallSpec SepProp := { cc := 0, pre := fun _ => emp, post := fun _ _ => emp }
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := v4Spec) hAlloc hStack hPre hPost hLower
    fun _ _ => ?_
  refine wpFnTerm_enter_erased (A := arm64V4Arch) hBlk ?_
  dsimp only [wpOps]
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact Entails.refl _

private theorem dummy_v4_ok {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {abiSpec : AbiSpec}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ emp)
    (hPost : ∀ rb rb' : MachineRegs, emp ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx
      (Arm64EnvCtx.empty (fun _ => 0#64)) cc0_0 stackNeed .sysv dummy_l2) :
    AbiCallOk onExit entry ctx abiSpec := by
  let v4Spec : V4CallSpec SepProp := { cc := 0, pre := fun _ => emp, post := fun _ _ => emp }
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) hStack hPre hPost hLower fun _ _ _ => ?_
  dsimp only [allocaRes, allocaResAux]
  refine wpFnTerm_enter_erased (A := arm64V4Arch)
    (blk := { params := [], ops := [], term := .ret [] }) rfl ?_
  dsimp only [wpOps]
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact Entails.trans (by sep_perm : (emp ∗ emp) ⊢ (emp ∗ emp)) (bupd_intro _)

private theorem page_add_lo12 (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0x0000000000000fff#64) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

public section

/-! ## 1. 1-Instruction `ret` Stubs (`dummy`, `dummy1` / `__init_ssp`, `__funcs_on_exit`) -/

/-- `libc_start_main_initAtom` (`dummy` in `__libc_start_main.lo`) satisfies `dummyNoopSpec`. -/
theorem libc_start_main_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr libc_start_main_initAtom.id)
      (CodeAtomLoaded libc_start_main_initAtom pl) dummyNoopSpec :=
  dummy_v4_ok_fn (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by rw [libcStartMainInit_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) rfl
    (libcStartMainInit_lowerSound onExit pl _ (Arm64EnvCtx.empty (fun _ => 0#64))
      (Entails.refl _) (Entails.trans (affine_elim _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)))

/-- `init_sspAtom` (`dummy1` / `__init_ssp`) satisfies `dummyNoopSpec`. -/
theorem init_ssp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr init_sspAtom.id)
      (CodeAtomLoaded init_sspAtom pl) dummyNoopSpec :=
  dummy_v4_ok_fn (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by rw [initSsp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) rfl
    (initSsp_lowerSound onExit pl _ (Arm64EnvCtx.empty (fun _ => 0#64))
      (Entails.refl _) (Entails.trans (affine_elim _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "__init_ssp"]
theorem init_ssp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id) :
    AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_sspAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact init_ssp_atom_ok onExit pl

/-- `funcs_on_exitAtom` (`dummy` / `__funcs_on_exit`) satisfies `dummyNoopSpec`. -/
theorem funcs_on_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr funcs_on_exitAtom.id)
      (CodeAtomLoaded funcs_on_exitAtom pl) dummyNoopSpec :=
  dummy_v4_ok_fn (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by rw [funcsOnExit_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) rfl
    (funcsOnExit_lowerSound onExit pl _ (Arm64EnvCtx.empty (fun _ => 0#64))
      (Entails.refl _) (Entails.trans (affine_elim _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "__funcs_on_exit"]
theorem funcs_on_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit")
      (CodeAtomLoaded funcs_on_exitAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact funcs_on_exit_atom_ok onExit pl

/-! ## 2. 16-Byte `_init` and `_fini` (`crti.o` + `crtn.o`, `initFiniNoopSpec`) -/

/-- Persistent code context for `_init` (`crti.o` prologue + `crtn.o` epilogue). -/
@[expose] def crtInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded initAtom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl

instance instSepPersistentCrtInitCtx (pl : LinkPlacement) :
    SepPersistent (crtInitCtx pl) := by
  unfold crtInitCtx
  infer_instance

/-- `_init` (`initAtom` falling through at `+8#64` to `crtn_init_s3Atom`) satisfies
    `initFiniNoopSpec`. -/
theorem init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    AbiCallOk onExit (pl.atomAddr initAtom.id) (crtInitCtx pl) initFiniNoopSpec :=
  dummy_v4_ok (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (init_lower_l2 pl (crtInitCtx pl) _ (Entails.refl _) hfall)

@[fn_spec "_init"]
theorem init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    AbiCallOk onExit (pl.symAddr "_init") (crtInitCtx pl) initFiniNoopSpec := by
  rw [hsym]
  exact init_atom_ok onExit pl hfall

/-- Persistent code context for `_fini` (`crti.o` prologue + `crtn.o` epilogue). -/
@[expose] def crtFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded finiAtom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl

instance instSepPersistentCrtFiniCtx (pl : LinkPlacement) :
    SepPersistent (crtFiniCtx pl) := by
  unfold crtFiniCtx
  infer_instance

/-- `_fini` (`finiAtom` falling through at `+8#64` to `crtn_fini_s4Atom`) satisfies
    `initFiniNoopSpec`. -/
theorem fini_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    AbiCallOk onExit (pl.atomAddr finiAtom.id) (crtFiniCtx pl) initFiniNoopSpec :=
  dummy_v4_ok (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fini_lower_l2 pl (crtFiniCtx pl) _ (Entails.refl _) hfall)

@[fn_spec "_fini"]
theorem fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    AbiCallOk onExit (pl.symAddr "_fini") (crtFiniCtx pl) initFiniNoopSpec := by
  rw [hsym]
  exact fini_atom_ok onExit pl hfall

/-! ## 3. GCC `crtbegin.o` `__do_init` and `__do_fini` -/

/-- Persistent code and GOT context for `__do_init` (`do_initAtom`). -/
@[expose] def doInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded do_initAtom pl ∗
  GotSlotFrozen pl (.sym "__register_frame_info" true)

instance instSepPersistentDoInitCtx (pl : LinkPlacement) :
    SepPersistent (doInitCtx pl) := by
  unfold doInitCtx
  infer_instance

/-- Contract for `__do_init` when weak `__register_frame_info` is undefined (`0#64`):
    transitions `initialized_3266Atom` from `[0#8]` to `[1#8]`. -/
@[expose] def doInitSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8]
  post := fun _ _ => ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8]

#derive_abi_frames doInitSpec

/-- `do_initAtom` satisfies `doInitSpec pl` when `pl.symAddr "__register_frame_info" = 0#64`. -/
theorem do_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hreg_zero : pl.symAddr "__register_frame_info" = 0#64) :
    AbiCallOk onExit (pl.atomAddr do_initAtom.id) (doInitCtx pl) (doInitSpec pl) := by
  let initAddr := pl.atomAddr initialized_3266Atom.id
  let regPage := Arm64.Obj.pageOf (pl.gotSlot (.sym "__register_frame_info" true))
  let envCtx := Arm64EnvCtx.empty (fun s =>
    match s with
    | 0 => initAddr
    | 1 => pl.symAddr "__register_frame_info"
    | 2 => regPage
    | _ => 0#64)
  have hLower := do_init_lower_l2 (onExit := onExit) pl (doInitCtx pl) envCtx
    (sepConj_elim_left _ _) (sepConj_elim_right _ _) rfl rfl rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun _ => ptsTo initAddr .full [0#8]
      post := fun _ _ => ptsTo initAddr .full [1#8] }
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower fun tp _ ab => ?_
  dsimp only [allocaRes, allocaResAux, v4Spec]
  refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap initAddr .full [0#8])) ?_
  refine Entails.trans (by sep_perm :
    ((⌜initAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗ ptsTo initAddr .full [0#8]) ∗ emp) ⊢
    (⌜initAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗ (ptsTo initAddr .full [0#8] ∗ emp))) ?_
  refine pure_sepConj_elim_left fun hNw => ?_
  rw [← memStateSingleMut_interp_eq initAddr [0#8]]
  have hSym0 : arm64V4Arch.symAddr envCtx 0 = initAddr := rfl
  have hSym1 : arm64V4Arch.symAddr envCtx 1 = 0#64 := hreg_zero
  -- Block 0: load `initialized_3266Atom` (`0#8`), branch to Block 1
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := ⟨.mut, ⟨initAddr, 1⟩⟩) (off := 0)
    rfl hNw (memStateSingleMut_wellSized initAddr [0#8]) ?_ (Nat.le_refl 1) ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      hSym0, BitVec.add_zero, page_add_lo12]
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  -- Block 1: store `1#8` at `initialized_3266Atom`, assert GOT page, check `__register_frame_info == 0`
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 0) (o := ⟨.mut, ⟨initAddr, 1⟩⟩) (off := 0)
    rfl rfl hNw (memStateSingleMut_wellSized initAddr [0#8]) ?_ (Nat.le_refl 1) ?_
  · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, Val.as64, hSym0, BitVec.add_zero, page_add_lo12]
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, beq_self_eq_true]) ?_
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, hSym1]; rfl) ?_
  -- Block 3: return `[]`
  wp_erased_enter
  dsimp only [wpOps]
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  change ((ptsTo initAddr .full [1#8] ∗ emp) ∗ emp) ⊢ |==> (emp ∗ ptsTo initAddr .full [1#8])
  exact Entails.trans (by sep_perm) (bupd_intro _)

/-- Persistent code and GOT context for `__do_fini` (`do_finiAtom`). -/
@[expose] def doFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded do_finiAtom pl ∗
  GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
  GotSlotFrozen pl (.sym "__deregister_frame_info" true)

instance instSepPersistentDoFiniCtx (pl : LinkPlacement) :
    SepPersistent (doFiniCtx pl) := by
  unfold doFiniCtx
  infer_instance

/-- Contract for `__do_fini` when weak `__cxa_finalize` and `__deregister_frame_info` are `0#64`:
    transitions `finalized_3275Atom` from `[0#8]` to `[1#8]`. -/
@[expose] def doFiniSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8]
  post := fun _ _ => ptsTo (pl.atomAddr finalized_3275Atom.id) .full [1#8]

#derive_abi_frames doFiniSpec

/-- `do_finiAtom` satisfies `doFiniSpec pl` when weak `__cxa_finalize` and
    `__deregister_frame_info` resolve to `0#64`. -/
theorem do_fini_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcxa_zero : pl.symAddr "__cxa_finalize" = 0#64)
    (hdereg_zero : pl.symAddr "__deregister_frame_info" = 0#64) :
    AbiCallOk onExit (pl.atomAddr do_finiAtom.id) (doFiniCtx pl) (doFiniSpec pl) := by
  let finAddr := pl.atomAddr finalized_3275Atom.id
  let cxaPage := Arm64.Obj.pageOf (pl.gotSlot (.sym "__cxa_finalize" true))
  let deregPage := Arm64.Obj.pageOf (pl.gotSlot (.sym "__deregister_frame_info" true))
  let envCtx := Arm64EnvCtx.empty (fun s =>
    match s with
    | 0 => finAddr
    | 1 => pl.symAddr "__cxa_finalize"
    | 2 => cxaPage
    | 3 => pl.symAddr "__deregister_frame_info"
    | 4 => deregPage
    | _ => 0#64)
  have hLower := do_fini_lower_l2 (onExit := onExit) pl (doFiniCtx pl) envCtx
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
    rfl rfl rfl rfl rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun _ => ptsTo finAddr .full [0#8]
      post := fun _ _ => ptsTo finAddr .full [1#8] }
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower fun tp _ ab => ?_
  dsimp only [allocaRes, allocaResAux, v4Spec]
  refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap finAddr .full [0#8])) ?_
  refine Entails.trans (by sep_perm :
    ((⌜finAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗ ptsTo finAddr .full [0#8]) ∗ emp) ⊢
    (⌜finAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗ (ptsTo finAddr .full [0#8] ∗ emp))) ?_
  refine pure_sepConj_elim_left fun hNw => ?_
  rw [← memStateSingleMut_interp_eq finAddr [0#8]]
  have hSym0 : arm64V4Arch.symAddr envCtx 0 = finAddr := rfl
  have hSym1 : arm64V4Arch.symAddr envCtx 1 = 0#64 := hcxa_zero
  have hSym3 : arm64V4Arch.symAddr envCtx 3 = 0#64 := hdereg_zero
  -- Block 0: load `finalized_3275Atom` (`0#8`), branch to Block 1
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := ⟨.mut, ⟨finAddr, 1⟩⟩) (off := 0)
    rfl hNw (memStateSingleMut_wellSized finAddr [0#8]) ?_ (Nat.le_refl 1) ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      hSym0, BitVec.add_zero, page_add_lo12]
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  -- Block 1: store `1#8` at `finalized_3275Atom`, assert GOT page, check `__cxa_finalize == 0`
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 0) (o := ⟨.mut, ⟨finAddr, 1⟩⟩) (off := 0)
    rfl rfl hNw (memStateSingleMut_wellSized finAddr [0#8]) ?_ (Nat.le_refl 1) ?_
  · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, Val.as64, hSym0, BitVec.add_zero, page_add_lo12]
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, beq_self_eq_true]) ?_
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, hSym1]; rfl) ?_
  -- Block 3: check `__deregister_frame_info == 0`, branch to Block 5
  wp_erased_enter
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, hSym3]; rfl) ?_
  -- Block 5: return `[]`
  wp_erased_enter
  dsimp only [wpOps]
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  change ((ptsTo finAddr .full [1#8] ∗ emp) ∗ emp) ⊢ |==> (emp ∗ ptsTo finAddr .full [1#8])
  exact Entails.trans (by sep_perm) (bupd_intro _)

end -- public section

end VerifiedLibraries.MuslRust
