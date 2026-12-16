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
public import VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartInit
public import VerifiedLibraries.MuslRust.Proofs.Startup.Exit
import VerifiedLibraries.MuslRust.Proofs.V4.StartupMainV4

/-!
# MuslRust `__libc_start_main` & `libc_start_main_stage2` Proofs

Verifies GCC-compiled `libc_start_main_stage2Atom` and `libc_start_mainAtom` in `MuslRust` via
ProofLib V4 (`StartupMainV4`):
1. `libc_start_main_stage2(main, argc, argv)` (`48`-byte frame): calls `__libc_start_init`
   (`_init` + 3-entry `.init_array`), computes `envp = (argv + (w1 sxtw #3)) + 8`, invokes
   `main(argc, argv, envp)` indirectly via `blr x21`, and passes `x0` to non-returning `exit`.
2. `__libc_start_main(main, argc, argv, _init, _fini, ldso_fini)` (`48`-byte frame): loads
   `argv[0] = *argv`, invokes `__init_libc(envp, argv[0])`, absorbs the newly-frozen persistent
   `postCtx` (such as `LibcPostInitCtx`) into `ctx ∗ postCtx`, frees its 48-byte frame, and
   tail-jumps via `br x16` into `libc_start_main_stage2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

public section

/-- Pure symbol-resolution, veneer-absence, `.init_array` (3 entries), and `.fini_array` (1 entry)
    placement facts for `__libc_start_main`, `libc_start_main_stage2`, `libc_start_init`, and
    `exit`. Every field defaults to `by decide`. -/
structure MuslRustLibcStartMainPlacement (pl : LinkPlacement) : Prop extends
    MuslRustExitPlacement pl where
  start_main_sym : pl.symAddr "__libc_start_main" = pl.atomAddr libc_start_mainAtom.id := by decide
  ven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x28 = none := by decide
  start_init_sym :
    pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id := by decide
  ndef_start_init : pl.undefWeak "__libc_start_init" = false := by decide
  ven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x24 = none := by decide
  init_sym : pl.symAddr "_init" = pl.atomAddr initAtom.id := by decide
  fall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64 := by decide
  ndef_init : pl.undefWeak "_init" = false := by decide
  ven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none := by decide
  init_array_end :
    pl.symAddr "__init_array_end" = pl.symAddr "__init_array_start" + 24#64 := by decide
  init_array_bound : (pl.symAddr "__init_array_start").toNat + 24 < 2 ^ 64 := by decide
  ven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x38 = none := by decide

/-- Persistent context for `libc_start_main_stage2Atom` (post-`__init_libc`). -/
@[expose] def libcStartMainStage2RustCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  libcStartInitRustCtx pl (pl.symAddr "__init_array_start") fn0 fn1 fn2 ∗
  exitRustCtx pl fnFini0

instance instSepPersistentLibcStartMainStage2RustCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    SepPersistent (libcStartMainStage2RustCtx pl fn0 fn1 fn2 fnFini0) := by
  unfold libcStartMainStage2RustCtx; infer_instance

/-- Pre-`__init_libc` persistent context for `libc_start_mainAtom`: purely read-only code, GOT,
    `.init_array`, and `.fini_array` atoms, without requiring `libc.need_locks` to be frozen yet. -/
@[expose] def libcStartMainRustCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded libc_start_mainAtom pl ∗
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  libcStartInitRustCtx pl (pl.symAddr "__init_array_start") fn0 fn1 fn2 ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  libcExitFiniRustCtx pl (pl.symAddr "__fini_array_start") fnFini0 ∗
  CodeAtomLoaded stdio_exitAtom pl ∗
  CodeAtomLoaded close_fileAtom pl ∗
  CodeAtomLoaded ofl_lockAtom pl

instance instSepPersistentLibcStartMainRustCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    SepPersistent (libcStartMainRustCtx pl fn0 fn1 fn2 fnFini0) := by
  unfold libcStartMainRustCtx; infer_instance

theorem libcStartMainRustCtx_to_stage2 (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    (libcStartMainRustCtx pl fn0 fn1 fn2 fnFini0 ∗
      ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ⊢
      libcStartMainStage2RustCtx pl fn0 fn1 fn2 fnFini0 := by
  unfold libcStartMainRustCtx libcStartMainStage2RustCtx exitRustCtx stdioExitRustCtx oflLockRustCtx
  refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
  sep_perm

/-- Computes `envp = (argv + (w_argc sxtw #3)) + 8` as constructed by `__libc_start_main`
    and `libc_start_main_stage2`. -/
@[expose] def libcStartEnvpPtr (argcReg argvPtr : BitVec 64) : BitVec 64 :=
  (argvPtr + ((argcReg.truncate 32).signExtend 64 <<< 3)) + 8#64

/-- Stack bytes required inside `libc_start_main_stage2` (`48` B frame + max of callees). -/
@[expose] def stage2StackNeed (sInit mainNeed sFini : Nat) : Nat :=
  48 + max (32 + max 16 sInit) (max mainNeed (32 + max (32 + sFini) 48))

/-- Bundled `.init_array` (3 entries), `.fini_array` (1 entry), and untouched-stdio `exit`
    callee contracts and spatial state transitions under persistent context `ctx`. -/
structure MuslRustStage2Hooks (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) where
  fn0 : BitVec 64
  fn1 : BitVec 64
  fn2 : BitVec 64
  fnFini0 : BitVec 64
  sInit : Nat
  sFini : Nat
  spec0 : AbiSpec
  spec1 : AbiSpec
  spec2 : AbiSpec
  specFini0 : AbiSpec
  P0 : SepProp
  P1 : SepProp
  P2 : SepProp
  P3 : SepProp
  R0 : SepProp
  R1 : SepProp
  R2 : SepProp
  QFini0 : SepProp
  QFini1 : SepProp
  RFini0 : SepProp
  dqOfl : Dfrac
  dqStdin : Dfrac
  dqStdout : Dfrac
  dqStderr : Dfrac
  dqFile : Dfrac
  fPtr : BitVec 64
  fileBs : List (BitVec 8)
  outBytes : List (BitVec 8)
  errBytes : List (BitVec 8)
  dqFs : Dfrac
  entries : FsPath → Option FsEntry
  hs0 : spec0.stackNeed ≤ sInit
  hs1 : spec1.stackNeed ≤ sInit
  hs2 : spec2.stackNeed ≤ sInit
  hx30_0 : spec0.FrameX30
  hx30_1 : spec1.FrameX30
  hx30_2 : spec2.FrameX30
  hfn0 : AbiCallOk onExit fn0 ctx spec0
  hfn1 : AbiCallOk onExit fn1 ctx spec1
  hfn2 : AbiCallOk onExit fn2 ctx spec2
  hpre0 : ∀ rb_i, P0 ⊢ spec0.pre rb_i ∗ R0
  hpost0 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (spec0.post rb_i rb_o ∗ R0) ⊢ P1
  hpre1 : ∀ rb_i, P1 ⊢ spec1.pre rb_i ∗ R1
  hpost1 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (spec1.post rb_i rb_o ∗ R1) ⊢ P2
  hpre2 : ∀ rb_i, P2 ⊢ spec2.pre rb_i ∗ R2
  hpost2 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (spec2.post rb_i rb_o ∗ R2) ⊢ P3
  hsFini : specFini0.stackNeed ≤ sFini
  hx30_fini : specFini0.FrameX30
  hfnFini0 : AbiCallOk onExit fnFini0 ctx specFini0
  hpreFini0 : ∀ rb_i, QFini0 ⊢ specFini0.pre rb_i ∗ RFini0
  hpostFini0 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o →
    (specFini0.post rb_i rb_o ∗ RFini0) ⊢ QFini1
  hf_ne : fPtr ≠ 0#64
  huntouched : UntouchedFileBytes fileBs
  hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
    (lockNoopSpec (pl.symAddr "__libc") .discarded)

/-- Resulting `exitRustSpec` for a `MuslRustStage2Hooks` configuration. -/
abbrev MuslRustStage2Hooks.exitSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hk : MuslRustStage2Hooks onExit pl ctx) : AbiSpec :=
  exitRustSpec onExit pl hk.sFini hk.QFini0 hk.dqOfl hk.dqStdin hk.dqStdout hk.dqStderr hk.dqFile
    hk.fPtr hk.fileBs hk.outBytes hk.errBytes hk.dqFs hk.entries

end -- public section

private theorem truncate32_zeroExtend64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  simp

private theorem sp_sub48_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) :
    (sp - 48#64).toNat % 16 = 0 := by
  bv_omega

private theorem abiCallOk_specialize2 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx preS postS : SepProp} {spec : AbiSpec} {v0 v1 : BitVec 64}
    (hpre : ∀ rb : MachineRegs, rb.x0 = v0 → rb.x1 = v1 → preS ⊢ spec.pre rb)
    (hpost : ∀ rb rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      rb.x0 = v0 → rb.x1 = v1 → spec.post rb rb' ⊢ postS)
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ preS
        post := fun _ _ => postS } := by
  intro rb cap hsp hle; dsimp only
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ preS)) ⊢
      (⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preS)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb hx0 hx1))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs =>
        pure_sepConj_intro_left hcs
          (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs hx0 hx1)))))
    (hok rb cap hsp hle)

private theorem step_atom_blr_dep {onExit : ProcessOutcome → Prop}
    {ctx G P_cur R_frame : SepProp} [SepPersistent ctx]
    {postS : MachineRegs → SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn : Reg} {entry : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hcap : spec.stackNeed ≤ cap)
    (hpre : P_cur ⊢ spec.pre rb)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ⊢ postS rb')
    (hok : AbiCallOk onExit entry ctx spec)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (hperm : G ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame)
    (htarget : rb.readReg64 rn = entry) (hsp : rb.sp.toNat % 16 = 0)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗ postS rb' ∗ R_frame) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) G post := by
  refine Reaches.mono_pre hperm ?_
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hw := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hpure : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode : ctx ⊢ codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign_pc => ?_
  have hmono :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ R_frame) := by
    rw [hx30.1 rb (pc + 4#64)]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpre)))
  refine Reaches.mono_pre hmono ?_
  refine AbiCallOk.step_blr hcode halign_pc hdec htarget hsp hcap hok fun rb' hcs => ?_
  rw [hx30.2 rb rb' (pc + 4#64), ← hcs.sp_eq]
  have hpc_add : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = BitVec.ofNat 64 (off + 4)
    rw [← BitVec.ofNat_add]
  rw [hpc_add]
  refine Reaches.mono_pre ?_ (hcont rb' hcs)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (hpost rb' hcs))))

public section

/-- `libc_start_main_stage2Atom` runs `__libc_start_init`, invokes `main(argc, argv, envp)`, and
    exits via `exit(ret)`. -/
theorem libc_start_main_stage2_reaches {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustLibcStartMainPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl ctx)
    (hctx : ctx ⊢ libcStartMainStage2RustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini ≤ cap)
    (hmain : AbiCallOk onExit rb.x0 ctx mainSpec)
    (_hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) → rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 → (hk.P3 ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) → rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr libc_start_main_stage2Atom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ hk.P0 ∗ R) post := by
  have hcode_self : ctx ⊢ CodeAtomLoaded libc_start_main_stage2Atom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hr1 := Entails.trans hctx (sepConj_elim_right _ _)
  have hctx_init :
      ctx ⊢ libcStartInitRustCtx pl (pl.symAddr "__init_array_start") hk.fn0 hk.fn1 hk.fn2 :=
    Entails.trans hr1 (sepConj_elim_left _ _)
  have hctx_exit : ctx ⊢ exitRustCtx pl hk.fnFini0 :=
    Entails.trans hr1 (sepConj_elim_right _ _)
  dsimp only [stage2StackNeed] at hcap
  have hcap48 : 48 ≤ cap := by omega
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 := sp_sub48_mod16 hsp
  have hcap_init : (libcStartInitRustSpec hk.sInit hk.P0 hk.P3).stackNeed ≤ cap - 48 := by
    dsimp only [libcStartInitRustSpec]; omega
  -- Stage 1 (+0x00..+0x20): V4 prologue lowering
  let F1 : SepProp := ctx ∗ hk.P0 ∗ R
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_main_stage2Atom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ F1)
    (by
      dsimp only [F1]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hcode_self)) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F1 (libc_start_main_stage2_prologue_reaches_v4 pl rb cap hsp hcap48))
      fun pc1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr libc_start_main_stage2Atom.id + 0x24#64⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = rb.sp - 48#64 ∧
          rb1.x19 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
          rb1.x20 = rb.x2 ∧
          rb1.x21 = rb.x0 ∧
          rb1.x22 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48)) ∗ F1))
    (by sep_perm) (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜rb1.sp = rb.sp - 48#64 ∧
        rb1.x19 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
        rb1.x20 = rb.x2 ∧
        rb1.x21 = rb.x0 ∧
        rb1.x22 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64⌝ ∗
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗ hk.P0 ∗ R))
    (by dsimp only [F1]; sep_perm)
    (Reaches.pure_left fun ⟨h1Sp, h1X19, h1X20, h1X21, h1X22⟩ => ?_)
  -- Stage 2 (+0x24): `bl __libc_start_init`
  have hok_init := libc_start_init_sym_ok hpl.start_init_sym hctx_init
    hpl.init_sym hpl.fall_init hpl.ndef_init hpl.ven_init rfl hpl.init_array_end
    hpl.init_array_bound hk.hs0 hk.hs1 hk.hs2 hk.hx30_0 hk.hx30_1 hk.hx30_2
    hk.hfn0 hk.hfn1 hk.hfn2 hk.hpre0 hk.hpost0 hk.hpre1 hk.hpost1 hk.hpre2 hk.hpost2
  have hrel_init : relocSiteAt libc_start_main_stage2Atom.relocs 0x24 =
      some { offset := 0x24, kind := .call26, target := .sym "__libc_start_init" true, addend := 0 } := by
    decide
  have htgt_init :
      pl.callTarget libc_start_main_stage2Atom.id 0x24 (.sym "__libc_start_init" true) =
        pl.symAddr "__libc_start_init" := by
    simp [LinkPlacement.callTarget, hpl.ven_start_init, LinkPlacement.targetBase]
  have h1SpAl : rb1.sp.toNat % 16 = 0 := by rw [h1Sp]; exact hsp48
  rw [← h1Sp]
  refine step_atom_call26 (atom := libc_start_main_stage2Atom) (pl := pl) (off := 0x24)
    (R := R) hcode_self hrel_init (by decide) (by decide)
    (by simpa [LinkPlacement.isUndefWeakTarget] using hpl.ndef_start_init)
    (by decide) (by decide) h1SpAl hcap_init (by rw [htgt_init]; exact hok_init)
    fun rb2 hcs2 => ?_
  have hpc28 : pl.atomAddr libc_start_main_stage2Atom.id + BitVec.ofNat 64 0x24 + 4#64 =
      pl.atomAddr libc_start_main_stage2Atom.id + 0x28#64 := by bv_omega
  rw [hpc28]
  have h2SpAl : rb2.sp.toNat % 16 = 0 := by rw [hcs2.sp_eq]; exact h1SpAl
  -- Stage 3 (+0x28..+0x30): V4 `main` argument setup
  let F2 : SepProp := ctx ∗ StackBelow rb1.sp (cap - 48) ∗ hk.P3 ∗ R
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_main_stage2Atom pl ∗ regsOwn rb2) ∗ F2)
    (by
      dsimp only [F2, libcStartInitRustSpec]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hcode_self)) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F2 (libc_start_main_stage2_prep_main_reaches_v4 pl rb2 h2SpAl))
      fun pc2 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc2 = pl.atomAddr libc_start_main_stage2Atom.id + 0x34#64⌝ ∗
      ((∃ₛ rb3 : MachineRegs,
        ⌜rb3.sp = rb2.sp ∧
          rb3.x0 = BitVec.zeroExtend 64 (rb2.x19.truncate 32) ∧
          rb3.x1 = rb2.x20 ∧ rb3.x2 = rb2.x22 ∧ rb3.x21 = rb2.x21⌝ ∗
        regsOwn rb3) ∗ F2))
    (by sep_perm) (Reaches.pure_left fun hpc2 => ?_)
  subst hpc2
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rb3 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜rb3.sp = rb2.sp ∧
        rb3.x0 = BitVec.zeroExtend 64 (rb2.x19.truncate 32) ∧
        rb3.x1 = rb2.x20 ∧ rb3.x2 = rb2.x22 ∧ rb3.x21 = rb2.x21⌝ ∗
      (ctx ∗ regsOwn rb3 ∗ StackBelow rb3.sp (cap - 48) ∗ (hk.P3 ∗ R)))
    (by
      dsimp only [F2]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb3.sp = rb2.sp ∧
          rb3.x0 = BitVec.zeroExtend 64 (rb2.x19.truncate 32) ∧
          rb3.x1 = rb2.x20 ∧ rb3.x2 = rb2.x22 ∧ rb3.x21 = rb2.x21⌝ ∗
        (ctx ∗ regsOwn rb3 ∗ StackBelow rb1.sp (cap - 48) ∗ (hk.P3 ∗ R))) ?_
      refine pure_sepConj_elim_left fun h => ?_
      refine pure_sepConj_intro_left h ?_
      rw [h.1, hcs2.sp_eq]; exact Entails.refl _)
    (Reaches.pure_left fun ⟨h3Sp, h3X0, h3X1, h3X2, h3X21⟩ => ?_)
  -- Stage 4 (+0x34): `blr x21` (`main(argc, argv, envp)`)
  have hcap_main : mainSpec.stackNeed ≤ cap - 48 := by omega
  let mainSpecS : AbiSpec :=
    { stackNeed := mainSpec.stackNeed
      pre := fun rb_in =>
        ⌜rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
          rb_in.x1 = rb.x2 ∧ rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2⌝ ∗ (hk.P3 ∗ R)
      post := fun _ rb_main => hk.exitSpec.pre rb_main ∗ R_exit }
  have hx30_mainS : mainSpecS.FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hok_mainS : AbiCallOk onExit rb.x0 ctx mainSpecS := by
    intro rb_in cap_m hsp_m hle_m; dsimp only [mainSpecS]
    have hp :
        (ctx ∗ regsOwn rb_in ∗ StackBelow rb_in.sp cap_m ∗
          (⌜rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
            rb_in.x1 = rb.x2 ∧ rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2⌝ ∗ (hk.P3 ∗ R))) ⊢
        (⌜rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
          rb_in.x1 = rb.x2 ∧ rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2⌝ ∗
          (ctx ∗ regsOwn rb_in ∗ StackBelow rb_in.sp cap_m ∗ (hk.P3 ∗ R))) := by sep_perm
    refine Reaches.mono_pre hp (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
    refine Reaches.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hmain_pre rb_in hx0 hx1 hx2))))
      (fun _ => sepConj_mono_right _ (sepExists_mono fun rb_main =>
        pure_sepConj_elim_left fun hcs_m => pure_sepConj_intro_left hcs_m
          (sepConj_mono_right _ (sepConj_mono_right _ (hmain_post rb_in rb_main hcs_m hx0 hx1 hx2)))))
      (AbiCallOk.frame R_main hmain rb_in cap_m hsp_m hle_m)
  have h3SpAl : rb3.sp.toNat % 16 = 0 := by rw [h3Sp]; exact h2SpAl
  have h3X0' : rb3.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) := by
    rw [h3X0, hcs2.x19_eq, h1X19, truncate32_zeroExtend64]
  have h3X1' : rb3.x1 = rb.x2 := by rw [h3X1, hcs2.x20_eq, h1X20]
  have h3X2' : rb3.x2 = libcStartEnvpPtr rb.x1 rb.x2 := by rw [h3X2, hcs2.x22_eq, h1X22]; rfl
  have h3Tgt : rb3.readReg64 (.gpr 21#5) = rb.x0 := by
    change rb3.x21 = rb.x0; rw [h3X21, hcs2.x21_eq, h1X21]
  refine step_atom_blr_dep (atom := libc_start_main_stage2Atom) (off := 0x34)
    (rn := .gpr 21#5) (P_cur := hk.P3 ∗ R) (R_frame := emp)
    (postS := fun rb_main => hk.exitSpec.pre rb_main ∗ R_exit)
    hx30_mainS hcode_self hcap_main
    (by dsimp only [mainSpecS]; exact pure_sepConj_intro_left ⟨h3X0', h3X1', h3X2'⟩ (Entails.refl _))
    (fun _ _ => Entails.refl _) hok_mainS (by decide) (by decide) (by decide) (by decide) (by decide)
    (by sep_perm) h3Tgt h3SpAl fun rb_main hcs_main => ?_
  -- Stage 5 (+0x38): `bl exit`
  have hok_exit := exit_sym_ok (dqOfl := hk.dqOfl) (dqStdin := hk.dqStdin)
    (dqStdout := hk.dqStdout) (dqStderr := hk.dqStderr) (dqFile := hk.dqFile)
    (outBytes := hk.outBytes) (errBytes := hk.errBytes)
    (dqFs := hk.dqFs) (entries := hk.entries)
    hpl.toMuslRustExitPlacement hctx_exit hk.hsFini hk.hx30_fini hk.hfnFini0
    hk.hpreFini0 hk.hpostFini0 hk.hf_ne hk.huntouched hk.hlock
  have hrel_exit : relocSiteAt libc_start_main_stage2Atom.relocs 0x38 =
      some { offset := 0x38, kind := .call26, target := .sym "exit" false, addend := 0 } := by
    decide
  have htgt_exit :
      pl.callTarget libc_start_main_stage2Atom.id 0x38 (.sym "exit" false) = pl.symAddr "exit" := by
    simp [LinkPlacement.callTarget, hpl.ven_exit, LinkPlacement.targetBase]
  have hsp_m : rb_main.sp.toNat % 16 = 0 := by rw [hcs_main.sp_eq]; exact h3SpAl
  have hcap_exit : hk.exitSpec.stackNeed ≤ cap - 48 := by
    change 32 + max (32 + hk.sFini) 48 ≤ cap - 48; omega
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
      hk.exitSpec.pre { rb_main with x30 := (pl.atomAddr libc_start_main_stage2Atom.id + BitVec.ofNat 64 0x38) + 4#64 } ∗
      (R_exit ∗ emp))
    (by
      dsimp only [MuslRustStage2Hooks.exitSpec, exitRustSpec]
      sep_perm)
    (step_atom_call26 (atom := libc_start_main_stage2Atom) (pl := pl) (off := 0x38)
      (R := R_exit ∗ emp) hcode_self hrel_exit (by decide) (by decide) rfl (by decide)
      (by decide) hsp_m hcap_exit (by rw [htgt_exit]; exact hok_exit) fun _ _ => ?_)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by dsimp only [MuslRustStage2Hooks.exitSpec, exitRustSpec]; sep_cancel)
    (Reaches.pure_left False.elim)

/-- `libc_start_mainAtom` runs `__init_libc(envp, argv[0])`, absorbs the newly-frozen persistent
    `postCtx` into `ctx ∗ postCtx`, frees its 48-byte frame, and jumps via `br x16` into
    `libc_start_main_stage2_reaches`. -/
theorem libc_start_main_reaches {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustLibcStartMainPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ libcStartMainRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr rb.x1 rb.x2 → rb_in.x1 = argv0Ptr → preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr rb.x1 rb.x2 → rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit rb.x0 (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) → rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (hk.P3 ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) → rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ preInit ∗ R) post := by
  have hcode_lsm : ctx ⊢ CodeAtomLoaded libc_start_mainAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hcap48 : 48 ≤ cap := by omega
  have hcap_il : initLibcSpec.stackNeed ≤ cap - 48 := by omega
  have hcap_s2 : stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini ≤ cap := by omega
  -- Stage 1 (+0x00..+0x24): V4 prologue lowering
  let F1 : SepProp := ctx ∗ preInit ∗ R
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 rb.x2 argv0Dq argv0Ptr) ∗ F1)
    (by
      dsimp only [F1]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hcode_lsm)) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F1 (libc_start_main_prologue_reaches_v4 pl rb cap argv0Dq argv0Ptr hsp hcap48))
      fun pc1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr libc_start_mainAtom.id + 0x28#64⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = rb.sp - 48#64 ∧
          48 ≤ rb.sp.toNat ∧
          rb1.x0 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64 ∧
          rb1.x1 = argv0Ptr ∧
          rb1.x19 = rb.x2 ∧
          rb1.x20 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
          rb1.x21 = rb.x0⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ lsmSavedFrame rb.sp rb) ∗ F1))
    (by sep_perm) (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜rb1.sp = rb.sp - 48#64 ∧
        48 ≤ rb.sp.toNat ∧
        rb1.x0 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64 ∧
        rb1.x1 = argv0Ptr ∧
        rb1.x19 = rb.x2 ∧
        rb1.x20 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
        rb1.x21 = rb.x0⌝ ∗
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗
        (⌜rb1.x0 = libcStartEnvpPtr rb.x1 rb.x2 ∧ rb1.x1 = argv0Ptr⌝ ∗ preInit) ∗
        (ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ lsmSavedFrame rb.sp rb ∗ R)))
    (by
      dsimp only [F1]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb1.sp = rb.sp - 48#64 ∧
          48 ≤ rb.sp.toNat ∧
          rb1.x0 = (rb.x2 + ((rb.x1.truncate 32).signExtend 64 <<< 3)) + 8#64 ∧
          rb1.x1 = argv0Ptr ∧
          rb1.x19 = rb.x2 ∧
          rb1.x20 = BitVec.zeroExtend 64 (rb.x1.truncate 32) ∧
          rb1.x21 = rb.x0⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 48#64) (cap - 48) ∗ preInit ∗
          (ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ lsmSavedFrame rb.sp rb ∗ R))) ?_
      refine pure_sepConj_elim_left fun h => ?_
      refine pure_sepConj_intro_left h ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨h.2.2.1, h.2.2.2.1⟩ (Entails.refl _))))))
    (Reaches.pure_left fun ⟨h1Sp, hSpBound, _h1X0, _h1X1, h1X19, h1X20, h1X21⟩ => ?_)
  -- Stage 2 (+0x28): `bl __init_libc`
  have hok_il := abiCallOk_specialize2 hinit_pre hinit_post hinit_libc
  have hrel_il : relocSiteAt libc_start_mainAtom.relocs 0x28 =
      some { offset := 0x28, kind := .call26, target := .sym "__init_libc" false, addend := 0 } := by
    decide
  have htgt_il :
      pl.callTarget libc_start_mainAtom.id 0x28 (.sym "__init_libc" false) =
        pl.symAddr "__init_libc" := by
    simp [LinkPlacement.callTarget, hpl.ven_init_libc, LinkPlacement.targetBase]
  have h1SpAl : rb1.sp.toNat % 16 = 0 := by rw [h1Sp]; exact sp_sub48_mod16 hsp
  rw [← h1Sp]
  refine step_atom_call26 (atom := libc_start_mainAtom) (pl := pl) (off := 0x28)
    (spec := { stackNeed := initLibcSpec.stackNeed
               pre := fun rb_i => ⌜rb_i.x0 = libcStartEnvpPtr rb.x1 rb.x2 ∧ rb_i.x1 = argv0Ptr⌝ ∗ preInit
               post := fun _ _ => postCtx ∗ hk.P0 })
    (R := ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ lsmSavedFrame rb.sp rb ∗ R)
    hcode_lsm hrel_il (by decide) (by decide) rfl (by decide) (by decide)
    h1SpAl hcap_il (by rw [htgt_il]; exact hok_il) fun rb2 hcs2 => ?_
  have hpc2c : pl.atomAddr libc_start_mainAtom.id + BitVec.ofNat 64 0x28 + 4#64 =
      pl.atomAddr libc_start_mainAtom.id + 0x2c#64 := by bv_omega
  rw [hpc2c]
  -- Stage 3 (+0x2c..+0x4c): V4 epilogue + `adrp+add libc_start_main_stage2` + stack free
  have h2Sp : rb2.sp = rb.sp - 48#64 := by rw [hcs2.sp_eq, h1Sp]
  let F2 : SepProp := (ctx ∗ postCtx) ∗ hk.P0 ∗ ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ R
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_mainAtom pl ∗ regsOwn rb2 ∗
      StackBelow (rb.sp - 48#64) (cap - 48) ∗ lsmSavedFrame rb.sp rb) ∗ F2)
    (by
      dsimp only [F2]
      rw [h1Sp]
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hcode_lsm)) ?_
      sep_perm)
    (Reaches.bind (Reaches.frame F2
      (libc_start_main_epilogue_reaches_v4 pl rb.sp rb rb2 cap hsp hSpBound hcap48 h2Sp))
      fun pc2 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc2 = pl.atomAddr libc_start_mainAtom.id + 0x50#64⌝ ∗
      ((∃ₛ rb3 : MachineRegs,
        ⌜rb3.sp = rb.sp ∧
          rb3.x0 = rb2.x21 ∧
          rb3.x1 = BitVec.zeroExtend 64 (rb2.x20.truncate 32) ∧
          rb3.x2 = rb2.x19 ∧
          rb3.x16 = pl.atomAddr libc_start_main_stage2Atom.id⌝ ∗
        regsOwn rb3 ∗ StackBelow rb.sp cap) ∗ F2))
    (by sep_perm) (Reaches.pure_left fun hpc2 => ?_)
  subst hpc2
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun rb3 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜rb3.sp = rb.sp ∧
        rb3.x0 = rb2.x21 ∧
        rb3.x1 = BitVec.zeroExtend 64 (rb2.x20.truncate 32) ∧
        rb3.x2 = rb2.x19 ∧
        rb3.x16 = pl.atomAddr libc_start_main_stage2Atom.id⌝ ∗
      ((ctx ∗ postCtx) ∗ regsOwn rb3 ∗
        (StackBelow rb.sp cap ∗ hk.P0 ∗ (ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ R))))
    (by dsimp only [F2]; sep_perm)
    (Reaches.pure_left fun ⟨h3Sp, h3X0, h3X1, h3X2, h3X16⟩ => ?_)
  -- Stage 4 (+0x50): `br x16` → `libc_start_main_stage2_reaches`
  have hcode_lsm2 : (ctx ∗ postCtx) ⊢ CodeAtomLoaded libc_start_mainAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode_lsm
  refine step_atom_pure_noReloc (atom := libc_start_mainAtom) (pl := pl) (off := 0x50)
    hcode_lsm2 (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE libc_start_mainAtom.bytes 0x50) =
      some (.br (.gpr 16#5)))
    (by rfl) ?_
  have hBrTgt : rb3.readReg64 (.gpr 16#5) = pl.atomAddr libc_start_main_stage2Atom.id := h3X16
  rw [hBrTgt]
  have hctx_s2 : (ctx ∗ postCtx) ⊢ libcStartMainStage2RustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans (sepConj_mono hctx hpost_locks)
      (libcStartMainRustCtx_to_stage2 pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have h3X0' : rb3.x0 = rb.x0 := by rw [h3X0, hcs2.x21_eq, h1X21]
  have h3X1' : rb3.x1 = BitVec.zeroExtend 64 (rb.x1.truncate 32) := by
    rw [h3X1, hcs2.x20_eq, h1X20, truncate32_zeroExtend64]
  have h3X2' : rb3.x2 = rb.x2 := by rw [h3X2, hcs2.x19_eq, h1X19]
  refine Reaches.mono_pre
    (P' := (ctx ∗ postCtx) ∗ regsOwn rb3 ∗ StackBelow rb3.sp cap ∗ hk.P0 ∗
      (ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ R))
    (by rw [h3Sp]; sep_perm) ?_
  exact libc_start_main_stage2_reaches
    (ctx := ctx ∗ postCtx) (R := ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ R)
    (R_main := R_main) (R_exit := R_exit)
    hpl hk hctx_s2 (by rw [h3Sp]; exact hsp) hcap_s2 (by rw [h3X0']; exact hmain) hmain_x30
    (fun rb_in hx0 hx1 hx2 => by
      simp only [h3X1', h3X2', libcStartEnvpPtr, truncate32_zeroExtend64] at hx0 hx1 hx2
      exact hmain_pre rb_in hx0 hx1 hx2)
    (fun rb_in rb_main hcs_m hx0 hx1 hx2 => by
      simp only [h3X1', h3X2', libcStartEnvpPtr, truncate32_zeroExtend64] at hx0 hx1 hx2
      exact hmain_post rb_in rb_main hcs_m hx0 hx1 hx2)

/-- Non-returning AAPCS64 contract for `__libc_start_main`. -/
@[expose] def libcStartMainRustSpec (mainAddr argcReg argvPtr : BitVec 64)
    (argv0Dq : Dfrac) (argv0Ptr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
    ptsToU64 argvPtr argv0Dq argv0Ptr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

@[fn_spec "__libc_start_main"]
theorem libc_start_main_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {mainAddr argcReg argvPtr : BitVec 64}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64} {initLibcSpec mainSpec : AbiSpec}
    (hpl : MuslRustLibcStartMainPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ libcStartMainRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr → rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr → rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit mainAddr (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) → rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (hk.P3 ∗ ptsToU64 argvPtr argv0Dq argv0Ptr ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) → rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    AbiCallOk onExit (pl.symAddr "__libc_start_main") ctx
      (libcStartMainRustSpec mainAddr argcReg argvPtr argv0Dq argv0Ptr
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) := by
  rw [hpl.start_main_sym]
  apply AbiCallOk.of_exact_stack
  intro rb hsp; dsimp only [libcStartMainRustSpec]
  let need := max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini)
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp need ∗
        (⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
          ptsToU64 argvPtr argv0Dq argv0Ptr ∗ preInit ∗ R)) ⊢
      (⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp need ∗
          ptsToU64 argvPtr argv0Dq argv0Ptr ∗ preInit ∗ R)) := by sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  subst hx0; subst hx1; subst hx2
  exact libc_start_main_reaches hpl hk hctx hsp (Nat.le_refl _)
    hinit_libc hinit_pre hinit_post hpost_locks hmain hmain_x30 hmain_pre hmain_post

end -- public section

end VerifiedLibraries.MuslRust
