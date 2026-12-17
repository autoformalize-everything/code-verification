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
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.ExitFini
public import VerifiedLibraries.MuslRust.Proofs.Startup.StdioExit
public import VerifiedLibraries.MuslRust.Proofs.Startup.UnderExit
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.V4.ExitV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics

/-!
# MuslRust `exit` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.Exit`)

Verifies GCC-compiled `exit_exitAtom` (`exit(status)`: 32-byte frame, `bl __funcs_on_exit`,
`bl __libc_exit_fini` [1-entry `.fini_array` + `_fini`], `bl __stdio_exit` [untouched stdio
shutdown], `mov w0, w19`, `bl _Exit` [`SYS_exit_group`]) via ProofLib V4 (`ExitV4`), providing:
- `MuslRustExitPlacement`: `by decide`-defaulted symbol, veneer, and `.fini_array` placement bundle,
- `exit_reaches`: direct `Reaches` theorem for arbitrary continuations `post`, and
- `@[fn_spec "exit"] exit_sym_ok`: non-returning `AbiCallOk` contract (`exitRustSpec`,
  `post := fun _ _ => ⌜False⌝`) consumed by `libc_start_main_stage2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4

public section

/-- Pure symbol-resolution, veneer-absence, and 1-entry `.fini_array` bounds for `exit` and its
    teardown callees on `pl : LinkPlacement`. Every field defaults to `by decide`. -/
structure MuslRustExitPlacement (pl : LinkPlacement) : Prop where
  exit_sym : pl.symAddr "exit" = pl.atomAddr exit_exitAtom.id := by decide
  funcs_sym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id := by decide
  ndef_funcs : pl.undefWeak "__funcs_on_exit" = false := by decide
  ven_funcs : pl.veneerAt exit_exitAtom.id 0x10 = none := by decide
  exit_fini_sym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id := by decide
  ndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false := by decide
  ven_exit_fini : pl.veneerAt exit_exitAtom.id 0x14 = none := by decide
  fini_sym : pl.symAddr "_fini" = pl.atomAddr finiAtom.id := by decide
  fall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64 := by decide
  ndef_fini : pl.undefWeak "_fini" = false := by decide
  ven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none := by decide
  fini_array_end :
    pl.symAddr "__fini_array_end" = pl.symAddr "__fini_array_start" + 8#64 := by decide
  fini_array_bound : (pl.symAddr "__fini_array_start").toNat + 8 < 2 ^ 64 := by decide
  stdio_exit_sym : pl.symAddr "__stdio_exit" = pl.atomAddr stdio_exitAtom.id := by decide
  ndef_stdio_exit : pl.undefWeak "__stdio_exit" = false := by decide
  ven_stdio_exit : pl.veneerAt exit_exitAtom.id 0x18 = none := by decide
  ofl_lock_sym : pl.symAddr "__ofl_lock" = pl.atomAddr ofl_lockAtom.id := by decide
  ven_ofl_lock : pl.veneerAt stdio_exitAtom.id 0x0c = none := by decide
  ven_lock : pl.veneerAt ofl_lockAtom.id 0x10 = none := by decide
  ndef_stdin : pl.undefWeak "__stdin_used" = false := by decide
  ven_close_stdin : pl.veneerAt stdio_exitAtom.id 0x30 = none := by decide
  ndef_stdout : pl.undefWeak "__stdout_used" = false := by decide
  ven_close_stdout : pl.veneerAt stdio_exitAtom.id 0x3c = none := by decide
  ndef_stderr : pl.undefWeak "__stderr_used" = false := by decide
  ven_close_stderr : pl.veneerAt stdio_exitAtom.id 0x50 = none := by decide
  under_exit_sym : pl.symAddr "_Exit" = pl.atomAddr exitAtom.id := by decide
  ven_under_exit : pl.veneerAt exit_exitAtom.id 0x20 = none := by decide

/-- Persistent code, GOT, `.fini_array`, and `libc.need_locks` context required by `exit`. -/
@[expose] def exitRustCtx (pl : LinkPlacement) (fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  libcExitFiniRustCtx pl (pl.symAddr "__fini_array_start") fnFini0 ∗
  stdioExitRustCtx pl

instance instSepPersistentExitRustCtx (pl : LinkPlacement) (fnFini0 : BitVec 64) :
    SepPersistent (exitRustCtx pl fnFini0) := by
  unfold exitRustCtx; infer_instance

/-- Non-returning AAPCS64 contract for `exit(status)` (`stackNeed := 32 + max (32 + sFini) 48`). -/
@[expose] def exitRustSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sFini : Nat) (QFini0 : SepProp)
    (dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac)
    (fPtr : BitVec 64) (fileBs : List (BitVec 8))
    (outBytes errBytes : List (BitVec 8))
    (dqFs : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 32 + Nat.max (32 + sFini) 48
  pre := fun rb =>
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    QFini0 ∗
    StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames exitRustSpec

end -- public section

private theorem sp_sub32_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) :
    (sp - 32#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 32 + sp.toNat) % 2 ^ 64 % 16 = 0
  omega

/-- Full whole-atom V4 `wpFnTerm` proof for `exit_exit_l2` (ready for direct lowering once a
    `tpidr`-free bridge is used on arbitrary `QFini0 : SepProp`). -/
private theorem exit_exit_l2_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {x0 : BitVec 64} {QFini0 QFini1 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {specFuncs specFini specStdio specUExit : V4CallSpec SepProp}
    (hCallFuncs : envCtx.calls 0 0 specFuncs)
    (hFuncsPre : emp ⊢ specFuncs.pre [])
    (hFuncsPost : specFuncs.post [] [] ⊢ emp)
    (hFuncsNonNil : ∀ r rs, specFuncs.post [] (r :: rs) ⊢ ⌜False⌝)
    (hCallFini : envCtx.calls 1 0 specFini)
    (hFiniPre : QFini0 ⊢ specFini.pre [])
    (hFiniPost : specFini.post [] [] ⊢ QFini1)
    (hFiniNonNil : ∀ r rs, specFini.post [] (r :: rs) ⊢ ⌜False⌝)
    (hCallStdio : envCtx.calls 2 0 specStdio)
    (hStdioPre :
      StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ⊢
        specStdio.pre [])
    (hStdioPost : specStdio.post [] [] ⊢ emp)
    (hStdioNonNil : ∀ r rs, specStdio.post [] (r :: rs) ⊢ ⌜False⌝)
    (hCallUExit : envCtx.calls 3 2 specUExit)
    (hUExitPre :
      (stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries) ⊢
        specUExit.pre [.int .w64 (BitVec.zeroExtend 64 (x0.truncate 32))])
    (hUExitPost : ∀ rets,
      specUExit.post [.int .w64 (BitVec.zeroExtend 64 (x0.truncate 32))] rets ⊢ ⌜False⌝) :
    (QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } exit_exit_l2 ab
        post tailPost (fun out _ => onExit out) [.int .w64 x0] := by
  wp_erased_enter
  wp_erased_pure
  -- Call 0: `__funcs_on_exit`
  refine wpOps_call_void_erased (A := arm64V4Arch) (spec := specFuncs) hCallFuncs
    (F := QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)
    (postBody := emp)
    (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hFuncsPre))
    hFuncsPost hFuncsNonNil ?_
  refine Entails.trans (by sep_perm : (emp ∗ _) ⊢ _) ?_
  -- Call 1: `__libc_exit_fini`
  refine wpOps_call_void_erased (A := arm64V4Arch) (spec := specFini) hCallFini
    (F := StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)
    (postBody := QFini1)
    (sepConj_mono_left _ hFiniPre)
    hFiniPost hFiniNonNil ?_
  -- Call 2: `__stdio_exit`
  change (QFini1 ∗ _) ⊢ _
  refine wpOps_call_void_erased (A := arm64V4Arch) (spec := specStdio) hCallStdio
    (F := QFini1 ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)
    (postBody := emp)
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hStdioPre))
    hStdioPost hStdioNonNil ?_
  change (emp ∗ _) ⊢ _
  -- `mov w0, w19`
  wp_erased_pure
  -- Call 3: `_Exit` (postcondition `⌜False⌝`)
  have hTrunc :
      BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0))) =
      BitVec.zeroExtend 64 (x0.truncate 32) := by
    simp
  refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := tp } ab (fun out _ => onExit out)
    (spec := specUExit) hCallUExit (F := QFini1) ?_ ?_
  · simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
      List.getElem?_cons_zero, Option.getD_some, BitVec.zero_or, hTrunc]
    refine Entails.trans
      (Q := (stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries) ∗ QFini1)
      (by sep_perm) ?_
    exact sepConj_mono_left QFini1 hUExitPre
  · intro rets
    simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
      List.getElem?_cons_zero, Option.getD_some, BitVec.zero_or, hTrunc]
    exact Entails.trans (sepConj_mono_left QFini1 (hUExitPost rets)) (pure_sepConj_elim_left False.elim)

private theorem exit_reaches_exact {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
      post := by
  have hcode_self : ctx ⊢ CodeAtomLoaded exit_exitAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hr1 := Entails.trans hctx (sepConj_elim_right _ _)
  have hcode_funcs : ctx ⊢ CodeAtomLoaded funcs_on_exitAtom pl :=
    Entails.trans hr1 (sepConj_elim_left _ _)
  have hr2 := Entails.trans hr1 (sepConj_elim_right _ _)
  have hcode_uexit : ctx ⊢ CodeAtomLoaded exitAtom pl :=
    Entails.trans hr2 (sepConj_elim_left _ _)
  have hr3 := Entails.trans hr2 (sepConj_elim_right _ _)
  have hfini_ctx : ctx ⊢ libcExitFiniRustCtx pl (pl.symAddr "__fini_array_start") fnFini0 :=
    Entails.trans hr3 (sepConj_elim_left _ _)
  have hstdio_ctx : ctx ⊢ stdioExitRustCtx pl :=
    Entails.trans hr3 (sepConj_elim_right _ _)
  have hcall_funcs : AbiCallOk onExit (pl.callTarget exit_exitAtom.id 0x10 (.sym "__funcs_on_exit" true))
      ctx dummyNoopSpec := by
    simp only [LinkPlacement.callTarget, hpl.ven_funcs, LinkPlacement.targetBase]
    exact (funcs_on_exit_sym_ok hpl.funcs_sym).mono_ctx hcode_funcs
  have hcall_fini : AbiCallOk onExit (pl.callTarget exit_exitAtom.id 0x14 (.sym "__libc_exit_fini" true))
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
    simp only [LinkPlacement.callTarget, hpl.ven_exit_fini, LinkPlacement.targetBase]
    exact libc_exit_fini_sym_ok hpl.exit_fini_sym hfini_ctx
      hpl.fini_sym hpl.fall_fini hpl.ndef_fini hpl.ven_fini rfl hpl.fini_array_end
      hpl.fini_array_bound hs0 hx30_0 hfn0 hpre0 hpost0
  have hcall_stdio : AbiCallOk onExit (pl.callTarget exit_exitAtom.id 0x18 (.sym "__stdio_exit" true))
      ctx (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) := by
    simp only [LinkPlacement.callTarget, hpl.ven_stdio_exit, LinkPlacement.targetBase]
    exact stdio_exit_sym_ok
      (dqOfl := dqOfl) (dqStdin := dqStdin) (dqStdout := dqStdout)
      (dqStderr := dqStderr) (dqFile := dqFile)
      hpl.stdio_exit_sym hstdio_ctx
      hpl.ofl_lock_sym hpl.ven_ofl_lock hpl.ven_lock
      hpl.ndef_stdin hpl.ven_close_stdin hpl.ndef_stdout hpl.ven_close_stdout
      hpl.ndef_stderr hpl.ven_close_stderr hf_ne huntouched hlock
  have hcall_uexit : AbiCallOk onExit (pl.callTarget exit_exitAtom.id 0x20 (.sym "_Exit" false))
      ctx (underExitSpec onExit outBytes errBytes dqFs entries) := by
    simp only [LinkPlacement.callTarget, hpl.ven_under_exit, LinkPlacement.targetBase]
    exact (under_exit_sym_ok outBytes errBytes dqFs entries hpl.under_exit_sym).mono_ctx hcode_uexit
  -- Stage 1 (`+0x00..+0x0c`): V4 prologue lowering (`exit_exit_prologue_reaches_v4`), framing `QFini0` outside `tpidrOwn`
  let base := pl.atomAddr exit_exitAtom.id
  let capRem := Nat.max (32 + sFini) 48
  let Frame0 :=
    ctx ∗ QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R
  have hPrologue := Reaches.frame (R := Frame0)
    (exit_exit_prologue_reaches_v4 (onExit := onExit) pl rb (32 + capRem) hsp (Nat.le_add_right 32 capRem))
  have hDupCtx : ctx ⊢ ctx ∗ CodeAtomLoaded exit_exitAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode_self)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp (32 + capRem)) ∗ Frame0)
    (by
      dsimp only [Frame0, capRem]
      refine Entails.trans (sepConj_mono_left _ hDupCtx) ?_
      sep_perm)
    (Reaches.bind hPrologue fun pc1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc1 = base + 0x10#64⌝ ∗
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = rb.sp - 32#64 ∧ rb1.x19 = BitVec.zeroExtend 64 (rb.x0.truncate 32)⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) capRem) ∗ Frame0)
    (by
      have hSub : 32 + capRem - 32 = capRem := Nat.add_sub_cancel_left 32 capRem
      rw [hSub]; sep_perm)
    (Reaches.pure_left fun hPc1 => ?_)
  subst hPc1
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜rb1.sp = rb.sp - 32#64 ∧ rb1.x19 = BitVec.zeroExtend 64 (rb.x0.truncate 32)⌝ ∗
      (regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) capRem ∗ Frame0))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hSp1, hX19_1⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp capRem ∗ emp ∗
      (QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R))
    (by rw [hSp1]; dsimp only [Frame0]; sep_perm) ?_
  -- `+0x10`: `bl __funcs_on_exit`
  have hSp1Al : rb1.sp.toNat % 16 = 0 := by rw [hSp1]; exact sp_sub32_mod16 hsp
  have hStepFuncs := step_atom_call26 (atom := exit_exitAtom) (pl := pl) (off := 0x10)
    (r := { offset := 0x10, kind := .call26, target := .sym "__funcs_on_exit" true, addend := 0 })
    (cap := capRem) (spec := dummyNoopSpec) (flavor := .sysv)
    hcode_self rfl rfl rfl (by simpa [LinkPlacement.isUndefWeakTarget] using hpl.ndef_funcs)
    rfl rfl hSp1Al (Nat.zero_le capRem) hcall_funcs (R :=
      QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
    (post := post)
  refine hStepFuncs fun rb2 hCs2 => ?_
  have hAdd14 : (base + 0x10#64) + 4#64 = base + 0x14#64 := by bv_omega
  rw [hAdd14]
  have hSp2 : rb2.sp = rb1.sp := hCs2.sp_eq
  have hX19_2 : rb2.x19 = rb1.x19 := hCs2.x19_eq
  have hSp2Al : rb2.sp.toNat % 16 = 0 := by rw [hSp2]; exact hSp1Al
  -- `+0x14`: `bl __libc_exit_fini`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp capRem ∗ QFini0 ∗
      (StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R))
    (by rw [hSp2]; dsimp only [dummyNoopSpec]; sep_perm) ?_
  have hStepFini := step_atom_call26 (atom := exit_exitAtom) (pl := pl) (off := 0x14)
    (r := { offset := 0x14, kind := .call26, target := .sym "__libc_exit_fini" true, addend := 0 })
    (cap := capRem) (spec := libcExitFiniRustSpec sFini QFini0 QFini1) (flavor := .sysv)
    hcode_self rfl rfl rfl (by simpa [LinkPlacement.isUndefWeakTarget] using hpl.ndef_exit_fini)
    rfl rfl hSp2Al (Nat.le_max_left (32 + sFini) 48) hcall_fini (R :=
      StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
    (post := post)
  refine hStepFini fun rb3 hCs3 => ?_
  have hAdd18 : (base + 0x14#64) + 4#64 = base + 0x18#64 := by bv_omega
  rw [hAdd18]
  have hSp3 : rb3.sp = rb2.sp := hCs3.sp_eq
  have hX19_3 : rb3.x19 = rb2.x19 := hCs3.x19_eq
  have hSp3Al : rb3.sp.toNat % 16 = 0 := by rw [hSp3]; exact hSp2Al
  -- `+0x18`: `bl __stdio_exit`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb3 ∗ StackBelow rb3.sp capRem ∗
      StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
      (QFini1 ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R))
    (by rw [hSp3]; dsimp only [libcExitFiniRustSpec]; sep_perm) ?_
  have hStepStdio := step_atom_call26 (atom := exit_exitAtom) (pl := pl) (off := 0x18)
    (r := { offset := 0x18, kind := .call26, target := .sym "__stdio_exit" true, addend := 0 })
    (cap := capRem) (spec := stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs) (flavor := .sysv)
    hcode_self rfl rfl rfl (by simpa [LinkPlacement.isUndefWeakTarget] using hpl.ndef_stdio_exit)
    rfl rfl hSp3Al (Nat.le_max_right (32 + sFini) 48) hcall_stdio (R :=
      QFini1 ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
    (post := post)
  refine hStepStdio fun rb4 hCs4 => ?_
  have hAdd1c : (base + 0x18#64) + 4#64 = base + 0x1c#64 := by bv_omega
  rw [hAdd1c]
  have hSp4 : rb4.sp = rb3.sp := hCs4.sp_eq
  have hX19_4 : rb4.x19 = rb3.x19 := hCs4.x19_eq
  -- `+0x1c`: `mov w0, w19` via V4 `exit_exit_mov_w0_w19_reaches_v4`
  let Frame4 :=
    ctx ∗ StackBelow rb3.sp capRem ∗
      (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs).post
        { rb3 with x30 := base + 0x1c#64 } rb4 ∗
      QFini1 ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R
  have hMov := Reaches.frame (R := Frame4) (exit_exit_mov_w0_w19_reaches_v4 (onExit := onExit) pl rb4)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb4) ∗ Frame4)
    (by
      dsimp only [Frame4]
      refine Entails.trans (sepConj_mono_left _ hDupCtx) ?_
      sep_perm)
    (Reaches.bind hMov fun pc5 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜pc5 = base + 0x20#64⌝ ∗
      (∃ₛ rb5 : MachineRegs,
        ⌜rb5.sp = rb4.sp ∧ rb5.x0 = BitVec.zeroExtend 64 (rb4.x19.truncate 32)⌝ ∗
        regsOwn rb5) ∗ Frame4)
    (by sep_perm)
    (Reaches.pure_left fun hPc5 => ?_)
  subst hPc5
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb5 => ?_
  refine Reaches.mono_pre
    (P' := ⌜rb5.sp = rb4.sp ∧ rb5.x0 = BitVec.zeroExtend 64 (rb4.x19.truncate 32)⌝ ∗
      (regsOwn rb5 ∗ Frame4))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hSp5, hX0_5⟩ => ?_)
  have hSp5Eq : rb5.sp = rb3.sp := hSp5.trans hSp4
  have hSp5Al : rb5.sp.toNat % 16 = 0 := by rw [hSp5Eq]; exact hSp3Al
  have hX0_eq : rb5.x0.truncate 32 = rb.x0.truncate 32 := by
    rw [hX0_5, hX19_4, hX19_3, hX19_2, hX19_1]
    simp
  have hexit5 : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb5.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs } := by
    rw [hX0_eq]; exact hexit
  -- `+0x20`: `bl _Exit` (postcondition `⌜False⌝`)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb5 ∗ StackBelow rb5.sp capRem ∗
      (underExitSpec onExit outBytes errBytes dqFs entries).pre
        { rb5 with x30 := (base + 0x20#64) + 4#64 } ∗
      ((stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs).post
        { rb3 with x30 := base + 0x1c#64 } rb4 ∗ QFini1 ∗ R))
    (by
      rw [hSp5Eq]
      dsimp only [Frame4, underExitSpec]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (pure_sepConj_intro_left hexit5 (Entails.refl _))))))
      sep_perm) ?_
  have hStepUExit := step_atom_call26 (atom := exit_exitAtom) (pl := pl) (off := 0x20)
    (r := { offset := 0x20, kind := .call26, target := .sym "_Exit" false, addend := 0 })
    (cap := capRem) (spec := underExitSpec onExit outBytes errBytes dqFs entries) (flavor := .sysv)
    hcode_self rfl rfl rfl rfl rfl rfl hSp5Al (Nat.zero_le capRem) hcall_uexit
    (R := (stdioExitRustSpec pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs).post
      { rb3 with x30 := base + 0x1c#64 } rb4 ∗ QFini1 ∗ R)
    (post := post)
  refine hStepUExit fun _ _ => ?_
  dsimp only [underExitSpec]
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ _) (by sep_perm) (Reaches.pure_left False.elim)

public section

/-- `exit_exitAtom` (`exit`) runs `__funcs_on_exit`, `__libc_exit_fini`, `__stdio_exit`, and
    `_Exit`, terminating with exit code `(rb.x0.truncate 32).signExtend 64`. -/
theorem exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 32 + Nat.max (32 + sFini) 48 ≤ cap)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
      post := by
  have hlift :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
        QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗
        ((⌜cap ≤ rb.sp.toNat⌝ ∗
            ptsToUninit (rb.sp - BitVec.ofNat 64 cap) (cap - (32 + Nat.max (32 + sFini) 48))) ∗ R)) := by
    rw [stackBelow_split_bottom hcap]
    sep_perm
  refine Reaches.mono_pre hlift ?_
  exact exit_reaches_exact hpl hctx hsp hs0 hx30_0 hfn0 hpre0 hpost0 hf_ne huntouched hlock hexit

/-- `exit_exitAtom` satisfies the non-returning `exitRustSpec`. -/
theorem exit_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.atomAddr exit_exitAtom.id) ctx
      (exitRustSpec onExit pl sFini QFini0 dqOfl dqStdin dqStdout dqStderr dqFile
        fPtr fileBs outBytes errBytes dqFs entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [exitRustSpec]
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
        (⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
                     signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
          QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)) ⊢
      (⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + Nat.max (32 + sFini) 48) ∗
          QFini0 ∗ StdioExitUntouchedGlobals pl dqOfl dqStdin dqStdout dqStderr dqFile fPtr fileBs ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ emp)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun hexit => ?_)
  exact exit_reaches hpl hctx hsp (Nat.le_refl _) hs0 hx30_0 hfn0 hpre0 hpost0
    hf_ne huntouched hlock hexit

@[fn_spec "exit"]
theorem exit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {fnFini0 : BitVec 64} {sFini : Nat} {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    {dqOfl dqStdin dqStdout dqStderr dqFile : Dfrac}
    {fPtr : BitVec 64} {fileBs : List (BitVec 8)}
    {outBytes errBytes : List (BitVec 8)}
    {dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    (hpl : MuslRustExitPlacement pl)
    (hctx : ctx ⊢ exitRustCtx pl fnFini0)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb0, QFini0 ⊢ specFini0.pre rb0 ∗ RFini0)
    (hpost0 : ∀ rb0 rb1, CalleeSavedPreserved rb0 rb1 → (specFini0.post rb0 rb1 ∗ RFini0) ⊢ QFini1)
    (hf_ne : fPtr ≠ 0#64)
    (huntouched : UntouchedFileBytes fileBs)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded)) :
    AbiCallOk onExit (pl.symAddr "exit") ctx
      (exitRustSpec onExit pl sFini QFini0 dqOfl dqStdin dqStdout dqStderr dqFile
        fPtr fileBs outBytes errBytes dqFs entries) := by
  rw [hpl.exit_sym]
  exact exit_atom_ok hpl hctx hs0 hx30_0 hfn0 hpre0 hpost0 hf_ne huntouched hlock

end -- public section

end VerifiedLibraries.MuslRust
