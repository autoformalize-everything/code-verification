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
public import VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartMain
import VerifiedLibraries.MuslRust.Proofs.V4.StartupMainV4

/-!
# MuslRust CRT Entry Proofs `_start` & `_start_c` (`VerifiedLibraries.MuslRust.Proofs.Startup.Start`)

Verifies GCC-compiled `crt1.o` entry sequence (`startAtom` and `start_cAtom`) from Linux `execve`
initial stack state to process exit via ProofLib V4 (`StartupMainV4`):
1. `start_cAtom` (`_start_c(sp)`): copies `x0` (`sp`) into `x2`, loads frozen GOT slots for `_fini`,
   `_init`, and `main` via interleaved `.adrGotPage` + `.ld64GotLo12Nc` relocations, clears `x5 = 0`,
   loads 64-bit `argc` via `ldr x1, [x2], #8` (`x2 = sp + 8 = argv`), and tail-jumps via
   `b __libc_start_main` into `libc_start_main_reaches`.
2. `startAtom` (`_start`): clears `x29 = 0` and `x30 = 0`, moves `sp` into `x0`, resolves weak
   `_DYNAMIC` into `x1`, aligns `sp` via `and sp, x0, #-16`, and tail-jumps via `b _start_c`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process
open VerifiedLibraries.MuslRust.V4

public section

/-- Pure symbol-resolution and veneer-absence side conditions for `_start`, `_start_c`,
    `__libc_start_main`, `libc_start_init`, and `exit`. Every field defaults to `by decide`. -/
structure MuslRustStartPlacement (pl : LinkPlacement) : Prop extends
    MuslRustLibcStartMainPlacement pl where
  start_sym : pl.symAddr "_start" = pl.atomAddr startAtom.id := by decide
  start_c_sym : pl.symAddr "_start_c" = pl.atomAddr start_cAtom.id := by decide
  ven_start_c : pl.veneerAt startAtom.id 0x18 = none := by decide
  ven_lsm : pl.veneerAt start_cAtom.id 0x24 = none := by decide

/-- Persistent code and GOT context required by `start_cAtom` and downstream `__libc_start_main`. -/
@[expose] def startCRustCtx (pl : LinkPlacement) (fn0 fn1 fn2 fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  libcStartMainRustCtx pl fn0 fn1 fn2 fnFini0

instance instSepPersistentStartCRustCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    SepPersistent (startCRustCtx pl fn0 fn1 fn2 fnFini0) := by
  unfold startCRustCtx; infer_instance

/-- Persistent code and GOT context required by `startAtom` (`_start`) and `_start_c`. -/
@[expose] def muslRustStartCtx (pl : LinkPlacement) (fn0 fn1 fn2 fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded startAtom pl ∗
  startCRustCtx pl fn0 fn1 fn2 fnFini0

instance instSepPersistentMuslRustStartCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    SepPersistent (muslRustStartCtx pl fn0 fn1 fn2 fnFini0) := by
  unfold muslRustStartCtx; infer_instance

end -- public section

private theorem zeroExtend64_truncate32_argc {inputs : ProcessInputs} (hv : inputs.Valid) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
      BitVec.ofNat 64 inputs.argv.length := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

public section

theorem libcStartEnvpPtr_eq_execveEnvpPtr {sp : BitVec 64} {inputs : ProcessInputs}
    (hv : inputs.Valid) :
    libcStartEnvpPtr (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr sp) =
      execveEnvpPtr sp inputs := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  unfold libcStartEnvpPtr
  rw [sxtw_w_lsl3_eq hlt, execveEnvpPtr_eq_argvPtr_add, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (8 * inputs.argv.length) + BitVec.ofNat 64 8 =
    BitVec.ofNat 64 (8 * (inputs.argv.length + 1))
  rw [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

end -- public section

private theorem execveStackLayout_startup_dup64 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = execveInitialSp inputs ∧ sp.toNat % 16 = 0⌝ ∗
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr sp) .discarded (execveArgvStrBase inputs) ∗
      ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ∗
      ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr := by
  let E := ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
  change E ⊢ _
  rw [pers_dup E]
  refine sepConj_mono ExecveStackLayout.valid_and_sp ?_
  rw [pers_dup E]
  refine sepConj_mono ExecveStackLayout.argc_ptsTo ?_
  rw [pers_dup E]
  refine sepConj_mono ExecveStackLayout.argv0_ptr_ptsTo ?_
  rw [← pers_dup E]
  exact Entails.refl E

public section

/-- `start_cAtom` (`_start_c`) with `rb.x0 = rb.sp` reads 64-bit `argc` and `argv` from
    `ExecveStackLayout`, loads `_init`, `_fini`, and `main` via GOT, and tail-jumps into
    `__libc_start_main`. -/
theorem start_c_reaches {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hx0 : rb.x0 = rb.sp)
    (hcap : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr start_cAtom.id)
      (ctx ∗ regsOwn rb ∗ ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R) post := by
  have hcode_sc : ctx ⊢ CodeAtomLoaded start_cAtom pl := Entails.trans hctx (sepConj_elim_left _ _)
  have hr1 := Entails.trans hctx (sepConj_elim_right _ _)
  have hgot_init : ctx ⊢ GotSlotFrozen pl (.sym "_init" true) :=
    Entails.trans hr1 (sepConj_elim_left _ _)
  have hr2 := Entails.trans hr1 (sepConj_elim_right _ _)
  have hgot_fini : ctx ⊢ GotSlotFrozen pl (.sym "_fini" true) :=
    Entails.trans hr2 (sepConj_elim_left _ _)
  have hr3 := Entails.trans hr2 (sepConj_elim_right _ _)
  have hgot_main : ctx ⊢ GotSlotFrozen pl (.sym "main" false) :=
    Entails.trans hr3 (sepConj_elim_left _ _)
  have hctx_lsm : ctx ⊢ libcStartMainRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hr3 (sepConj_elim_right _ _)
  have hctx_body :
      ctx ⊢ (CodeAtomLoaded start_cAtom pl ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗
        GotSlotFrozen pl (.sym "_init" true) ∗
        GotSlotFrozen pl (.sym "main" false)) := by
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_sc ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hgot_fini ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hgot_init hgot_main)
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗
      ptsToU64 rb.sp .discarded (BitVec.ofNat 64 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr rb.sp) .discarded (execveArgvStrBase inputs) ∗
      StackBelow rb.sp cap ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ execveStackLayout_startup_dup64)))
        ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨hv, _, hsp_al⟩ => ?_
  -- Stage 1 (+0x00..+0x20): V4 body lowering (3× interleaved GOT + `ldr x1, [x2], #8`)
  let F1 : SepProp :=
    ctx ∗
    ptsToU64 (execveArgvPtr rb.sp) .discarded (execveArgvStrBase inputs) ∗
    StackBelow rb.sp cap ∗
    (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
    (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R)
  refine Reaches.mono_pre
    (P' := ((CodeAtomLoaded start_cAtom pl ∗
      GotSlotFrozen pl (.sym "_fini" true) ∗
      GotSlotFrozen pl (.sym "_init" true) ∗
      GotSlotFrozen pl (.sym "main" false)) ∗
      regsOwn rb ∗ ptsToU64 rb.sp .discarded (BitVec.ofNat 64 inputs.argv.length)) ∗ F1)
    (by
      dsimp only [F1]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hctx_body)) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F1
      (start_c_body_reaches_v4 pl rb (BitVec.ofNat 64 inputs.argv.length) hx0 hsp_al))
      fun pc1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr start_cAtom.id + 0x24#64⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = rb.sp ∧
          rb1.x0 = pl.symAddr "main" ∧
          rb1.x1 = BitVec.ofNat 64 inputs.argv.length ∧
          rb1.x2 = rb.sp + 8#64 ∧
          rb1.x3 = pl.targetBase (.sym "_init" true) ∧
          rb1.x4 = pl.targetBase (.sym "_fini" true) ∧
          rb1.x5 = 0#64⌝ ∗
        regsOwn rb1 ∗ ptsToU64 rb.sp .discarded (BitVec.ofNat 64 inputs.argv.length)) ∗ F1))
    (by sep_perm) (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜rb1.sp = rb.sp ∧
        rb1.x0 = pl.symAddr "main" ∧
        rb1.x1 = BitVec.ofNat 64 inputs.argv.length ∧
        rb1.x2 = rb.sp + 8#64 ∧
        rb1.x3 = pl.targetBase (.sym "_init" true) ∧
        rb1.x4 = pl.targetBase (.sym "_fini" true) ∧
        rb1.x5 = 0#64⌝ ∗
      (ctx ∗ regsOwn rb1 ∗
        (StackBelow rb.sp cap ∗
          ptsToU64 (execveArgvPtr rb.sp) .discarded (execveArgvStrBase inputs) ∗
          (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
          (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))))
    (by dsimp only [F1]; sep_cancel)
    (Reaches.pure_left fun ⟨h1Sp, h1X0, h1X1, h1X2, _, _, _⟩ => ?_)
  -- Stage 2 (+0x24): `b __libc_start_main`
  have hrel_lsm : relocSiteAt start_cAtom.relocs 0x24 =
      some { offset := 0x24, kind := .jump26, target := .sym "__libc_start_main" false, addend := 0 } := by
    decide
  have hcall_lsm :
      pl.callTarget start_cAtom.id 0x24 (.sym "__libc_start_main" false) =
        pl.atomAddr libc_start_mainAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_lsm, LinkPlacement.targetBase, hpl.start_main_sym]
  refine step_atom_jump26 (atom := start_cAtom) (pl := pl) (off := 0x24)
    hcode_sc hrel_lsm (by decide) (by decide) rfl (by decide) (by decide) ?_
  rw [hcall_lsm]
  have henvp_val :
      libcStartEnvpPtr (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr rb.sp) =
        execveEnvpPtr rb.sp inputs :=
    libcStartEnvpPtr_eq_execveEnvpPtr hv
  have hargc_trunc :
      BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
        BitVec.ofNat 64 inputs.argv.length :=
    zeroExtend64_truncate32_argc hv
  have hargv_eq : rb1.x2 = execveArgvPtr rb.sp := h1X2
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
      ptsToU64 rb1.x2 .discarded (execveArgvStrBase inputs) ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by rw [h1Sp, hargv_eq]; sep_perm) ?_
  refine libc_start_main_reaches
    (preInit := ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit)
    (R := ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R)
    (R_main := R_main) (R_exit := R_exit)
    hpl.toMuslRustLibcStartMainPlacement hk hctx_lsm
    (by rw [h1Sp]; exact hsp_al) hcap hinit_libc
    (fun rb_in hx0_in hx1_in => ?_)
    (fun rb_in rb_out hcs_i hx0_in hx1_in => ?_)
    hpost_locks
    (by rw [h1X0]; exact hmain)
    hmain_x30
    (fun rb_in hx0_m hx1_m hx2_m => ?_)
    (fun rb_in rb_main hcs_m hx0_m hx1_m hx2_m => ?_)
  · simp only [h1X1, hargv_eq, henvp_val] at hx0_in
    exact hinit_pre rb_in hv hx0_in hx1_in
  · simp only [h1X1, hargv_eq, henvp_val] at hx0_in
    exact hinit_post rb_in rb_out hcs_i hv hx0_in hx1_in
  · simp only [h1X1, hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
    refine Entails.trans ?_ (hmain_pre rb_in hv hx0_m hx1_m hx2_m)
    refine Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _)) ?_
    sep_perm
  · simp only [h1X1, hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
    exact hmain_post rb_in rb_main hcs_m hv hx0_m hx1_m hx2_m

/-- `startAtom` (`_start`) clears `x29` and `x30`, moves `sp` into `x0`, resolves `_DYNAMIC` into
    `x1`, aligns `sp` by `-16`, and tail-jumps via `b _start_c` into `start_c_reaches`. -/
theorem muslRust_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗ ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R) post := by
  have hcode_start : ctx ⊢ CodeAtomLoaded startAtom pl := Entails.trans hctx (sepConj_elim_left _ _)
  have hctx_sc : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hctx (sepConj_elim_right _ _)
  have hexec_valid :
      ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ⊢
        ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
          ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr := by
    let E := ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr
    change E ⊢ _; rw [pers_dup E]
    exact sepConj_mono_left E ExecveStackLayout.valid_and_sp
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = execveInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗ ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
      StackBelow rb.sp cap ∗ preInit ∗ R)
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hexec_valid))) ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨_, _, hsp_al⟩ => ?_
  -- Stage 1 (+0x00..+0x14): non-ABI CRT entry body lowering
  let F1 : SepProp :=
    ctx ∗ ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
    StackBelow rb.sp cap ∗ preInit ∗ R
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded startAtom pl ∗ regsOwn rb) ∗ F1)
    (by
      dsimp only [F1]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hcode_start)) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F1 (start_body_reaches_v4 pl rb hsp_al)) fun pc1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr startAtom.id + 0x18#64⌝ ∗
      ((∃ₛ rb1 : MachineRegs, ⌜rb1.sp = rb.sp ∧ rb1.x0 = rb.sp⌝ ∗ regsOwn rb1) ∗ F1))
    (by sep_perm) (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜rb1.sp = rb.sp ∧ rb1.x0 = rb.sp⌝ ∗
      (ctx ∗ regsOwn rb1 ∗
        (ExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
          StackBelow rb.sp cap ∗ preInit ∗ R)))
    (by dsimp only [F1]; sep_perm)
    (Reaches.pure_left fun ⟨h1Sp, h1X0⟩ => ?_)
  -- Stage 2 (+0x18): `b _start_c`
  have hrel_sc : relocSiteAt startAtom.relocs 0x18 =
      some { offset := 0x18, kind := .jump26, target := .sym "_start_c" false, addend := 0 } := by
    decide
  have hcall_sc :
      pl.callTarget startAtom.id 0x18 (.sym "_start_c" false) =
        pl.atomAddr start_cAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_start_c, LinkPlacement.targetBase, hpl.start_c_sym]
  refine step_atom_jump26 (atom := startAtom) (pl := pl) (off := 0x18)
    hcode_start hrel_sc (by decide) (by decide) rfl (by decide) (by decide) ?_
  rw [hcall_sc]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ ExecveStackLayout rb1.sp inputs phdrAddr phent phnum entryAddr ∗
      StackBelow rb1.sp cap ∗ preInit ∗ R)
    (by rw [h1Sp]; sep_perm) ?_
  exact start_c_reaches hpl hk hctx_sc (by rw [h1Sp, h1X0]) hcap hinit_libc
    (by rw [h1Sp]; exact hinit_pre)
    (by rw [h1Sp]; exact hinit_post)
    hpost_locks hmain hmain_x30
    (by rw [h1Sp]; exact hmain_pre)
    (by rw [h1Sp]; exact hmain_post)

/-- Non-returning contract for `_start_c` (`rb.x0 = sp0`, `rb.sp = sp0`). -/
@[expose] def startCRustSpec (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

@[fn_spec "_start_c"]
theorem start_c_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {sp0 : BitVec 64}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    AbiCallOk onExit (pl.symAddr "_start_c") ctx
      (startCRustSpec sp0 inputs phdrAddr phent phnum entryAddr
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) := by
  rw [hpl.start_c_sym]
  apply AbiCallOk.of_exact_stack
  intro rb _; dsimp only [startCRustSpec]
  let need := max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini)
  have hp :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp need ∗
        (⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
          ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R)) ⊢
      (⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
        (ctx ∗ regsOwn rb ∗ ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗
          StackBelow rb.sp need ∗ preInit ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp (Reaches.pure_left fun ⟨hx0, hsp0⟩ => ?_)
  subst hsp0
  exact start_c_reaches hpl hk hctx hx0 (Nat.le_refl _)
    hinit_libc hinit_pre hinit_post hpost_locks hmain hmain_x30 hmain_pre hmain_post

/-- Non-returning contract for `_start` (`rb.sp = sp0`). -/
@[expose] def startRustSpec (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.sp = sp0⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

@[fn_spec "_start"]
theorem start_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {sp0 : BitVec 64}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    AbiCallOk onExit (pl.symAddr "_start") ctx
      (startRustSpec sp0 inputs phdrAddr phent phnum entryAddr
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) := by
  rw [hpl.start_sym]
  apply AbiCallOk.of_exact_stack
  intro rb _; dsimp only [startRustSpec]
  let need := max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini)
  have hp :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp need ∗
        (⌜rb.sp = sp0⌝ ∗
          ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R)) ⊢
      (⌜rb.sp = sp0⌝ ∗
        (ctx ∗ regsOwn rb ∗ ExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗
          StackBelow rb.sp need ∗ preInit ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp (Reaches.pure_left fun hsp0 => ?_)
  subst hsp0
  exact muslRust_start_reaches hpl hk hctx (Nat.le_refl _)
    hinit_libc hinit_pre hinit_post hpost_locks hmain hmain_x30 hmain_pre hmain_post

end -- public section

end VerifiedLibraries.MuslRust
