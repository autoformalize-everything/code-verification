/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.ExitFini
import VerifiedLibraries.Musl.Proofs.InitDummy
import VerifiedLibraries.Musl.Proofs.UnderExit
import ProofLib.Sep.Tactics

/-!
# Musl `exit` Proof (`VerifiedLibraries.Musl.Proofs.Exit`)

Verifies `exitAtom` (`exit(status)`: `stp x29, x30, [sp, #-0x20]!; str x19, [sp, #0x10];
mov x29, sp; mov w19, w0; bl __funcs_on_exit; bl __libc_exit_fini; bl __stdio_exit; mov w0, w19;
bl _Exit`) directly via `sym_stack_alloc`, `sym_steps`, and `sym_call` with `stackNeed := 64`,
establishing both `exit_reaches` and the non-returning `@[fn_spec "exit"]` contract `exit_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem truncate32_zeroExtend64_truncate32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

public section

/-- Persistent code and GOT context required by `exitAtom` and its callees
    (`__funcs_on_exit`, `__libc_exit_fini`, `_fini`, `__stdio_exit`, `_Exit`). -/
@[expose] def exitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  libcExitFiniCtx pl

instance instSepPersistentExitCtx (pl : LinkPlacement) :
    SepPersistent (exitCtx pl) := by
  unfold exitCtx
  infer_instance

theorem exitCtx_code_exit (pl : LinkPlacement) :
    exitCtx pl ⊢ CodeAtomLoaded exitAtom pl :=
  sepConj_elim_left _ _

theorem exitCtx_code_under_exit (pl : LinkPlacement) :
    exitCtx pl ⊢ CodeAtomLoaded exit_exitAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

theorem exitCtx_fini_ctx (pl : LinkPlacement) :
    exitCtx pl ⊢ libcExitFiniCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

theorem exitCtx_code_funcs (pl : LinkPlacement) :
    exitCtx pl ⊢ CodeAtomLoaded funcs_on_exitAtom pl :=
  Entails.trans (exitCtx_fini_ctx pl)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))

/-- Non-returning AAPCS64 contract for `exit(status)`: requires `64` bytes of downward stack space
    (`32` for `exit`'s frame + `32` for `__libc_exit_fini`), consumes the output streams and
    filesystem state together with the pure `onExit` obligation for `(rb.x0.truncate 32).signExtend 64`,
    and establishes `post := fun _ _ => ⌜False⌝`. -/
@[expose] def exitSpec (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dq entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames exitSpec

/-- `exitAtom` satisfies the non-returning `exitSpec` (`stackNeed := 64`). -/
theorem exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.atomAddr exitAtom.id)
      (exitCtx pl)
      (exitSpec onExit outBytes errBytes dq entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [exitSpec]
  have hCallFuncs : AbiCallOk onExit (pl.symAddr "__funcs_on_exit") (exitCtx pl) dummyNoopSpec :=
    (funcs_on_exit_sym_ok (onExit := onExit) hfuncs).mono_ctx (exitCtx_code_funcs pl)
  have hCallFini : AbiCallOk onExit (pl.symAddr "__libc_exit_fini") (exitCtx pl)
      libcExitFiniEmptySpec :=
    (libc_exit_fini_sym_ok (onExit := onExit) hexit_fini hfini hndef_fini hven_fini hempty).mono_ctx
      (exitCtx_fini_ctx pl)
  have hCallStdio : AbiCallOk onExit (pl.symAddr "__stdio_exit") (exitCtx pl) dummyNoopSpec :=
    (stdio_exit_sym_ok (onExit := onExit) hstdio).mono_ctx (exitCtx_code_funcs pl)
  have hCallUnder : AbiCallOk onExit (pl.symAddr "_Exit") (exitCtx pl)
      (underExitSpec onExit outBytes errBytes dq entries) :=
    (under_exit_sym_ok (onExit := onExit) outBytes errBytes dq entries hunder_exit).mono_ctx
      (exitCtx_code_under_exit pl)
  refine Reaches.mono_pre (P' :=
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    (exitCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 64 ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) (by sep_perm) ?_
  refine Reaches.pure_left fun hexit => ?_
  sym_stack_alloc 32
  sym_steps
  sym_call hCallFuncs
  sym_call hCallFini
  sym_call hCallStdio
  sym_steps
  have hexit' :
      ∀ fs : FsState, fs.entries = entries →
        onExit { exitCode :=
            ((BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                    BitVec.zeroExtend 64
                      (BitVec.truncate 32
                        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                          BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)))))).truncate 32).signExtend 64 &&& 0xff#64,
                 signal := none,
                 stdout := outBytes,
                 stderr := errBytes,
                 fs := fs } := by
    simpa [BitVec.zero_or, truncate32_zeroExtend64_truncate32] using hexit
  sym_call hCallUnder
  exact Reaches.mono_pre
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
    (Reaches.pure_left False.elim)

/-- `exitAtom` (`exit`) runs `__funcs_on_exit`, `__libc_exit_fini`, `__stdio_exit`, and `_Exit`,
    terminating via `SYS_exit_group` with exit code `(rb.x0.truncate 32).signExtend 64` and
    establishing `Reaches` for any `post`. -/
theorem exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ exitCtx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 64 ≤ cap)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗ R)
      post := by
  have hAbi := (exit_atom_ok onExit pl outBytes errBytes dq entries
    hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit).mono_ctx hctx
  have hReach := (AbiCallOk.def_iff.mp hAbi) rb cap hsp hcap
  refine Reaches.conseq ?_ ?_ (Reaches.frame (R := R) hReach)
  · dsimp only [exitSpec]
    refine Entails.trans (Q :=
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) ∗ R)) (by sep_perm) ?_
    refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact pure_sepConj_intro_left hexit (Entails.refl _)
  · intro pc'
    dsimp only [exitSpec]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine sepExists_elim fun _ => ?_
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)))

@[fn_spec "exit"]
theorem exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.symAddr "exit")
      (exitCtx pl)
      (exitSpec onExit outBytes errBytes dq entries) := by
  rw [hsym]
  exact exit_atom_ok onExit pl outBytes errBytes dq entries
    hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit

end

end VerifiedLibraries.Musl
