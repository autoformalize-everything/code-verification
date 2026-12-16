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
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibc
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcParam
public import VerifiedLibraries.MuslRust.Proofs.Startup.Start

/-!
# MuslRust End-to-End `execve` Startup Bridge (`VerifiedLibraries.MuslRust.Proofs.Startup.ExecveBridge`)

Composes the complete static Musl+Rust CRT startup and process-exit chain on a fresh `execve(2)`
user stack (`phent = 56`, single `PT_TLS` program header with `filesz = 48`, `memsz = 80`,
`align = 8`):
`_start` → `_start_c` → `__libc_start_main` → `__init_libc` (`__init_tls` → `__copy_tls` +
`__init_tp` → `__set_thread_area`, `__init_ssp`, `LibcPostInitCtx` freezing) →
`libc_start_main_stage2` → `libc_start_init` (`_init` + 3-entry `.init_array`) →
`main(argc, argv, envp)` → `exit` (`__funcs_on_exit` → `__libc_exit_fini` 1-entry `.fini_array` +
`_fini` → `__stdio_exit_needed` → `_Exit`).

Every field of `MuslRustStartupPlacement` defaults to `:= by decide`, allowing concrete linked ELF
placements (such as `CaseStudies/LineCountCli`) to discharge placement side conditions in 1 line
(`{}`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process

/-- Combined pure symbol-resolution, weak-binding, veneer-absence, `.init_array`/`.fini_array`
    size, `.bss` bound, and untouched-stdio side conditions for the complete Musl+Rust CRT startup
    and exit chain on `pl : LinkPlacement`. Every field defaults to `by decide` so concrete linked
    ELF placements discharge `MuslRustStartupPlacement pl` via `{}`. -/
structure MuslRustStartupPlacement (pl : LinkPlacement) : Prop extends
    MuslRustStartPlacement pl, MuslRustInitLibcPlacement pl where
  stdin_used_sym :
    pl.symAddr "__stdin_used" = pl.atomAddr stdio_exit_stderr_usedAtom.id := by decide
  stdout_used_sym :
    pl.symAddr "__stdout_used" = pl.atomAddr stderr_usedAtom.id := by decide
  stderr_used_sym :
    pl.symAddr "__stderr_used" = pl.atomAddr stderr_stderr_usedAtom.id := by decide
  stderr_file_sym :
    pl.symAddr "__stderr_FILE" = pl.atomAddr stderr_FILEAtom.id := by decide
  stderr_file_ne_zero : pl.atomAddr stderr_FILEAtom.id ≠ 0#64 := by decide

/-- Combined persistent code-atom, GOT, and `.init_array`/`.fini_array` context for `_start`,
    `_start_c`, `__libc_start_main`, `__init_libc`, `libc_start_init`, and `exit`. -/
def MuslRustStartupCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) : SepProp :=
  muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗
  initLibcRustCtx pl

instance instSepPersistentMuslRustStartupCtx (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    SepPersistent (MuslRustStartupCtx pl fn0 fn1 fn2 fnFini0) := by
  unfold MuslRustStartupCtx; infer_instance

theorem MuslRustStartupCtx_start (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    MuslRustStartupCtx pl fn0 fn1 fn2 fnFini0 ⊢
      muslRustStartCtx pl fn0 fn1 fn2 fnFini0 :=
  sepConj_elim_left _ _

theorem MuslRustStartupCtx_initLibc (pl : LinkPlacement)
    (fn0 fn1 fn2 fnFini0 : BitVec 64) :
    MuslRustStartupCtx pl fn0 fn1 fn2 fnFini0 ⊢ initLibcRustCtx pl :=
  sepConj_elim_right _ _

/-- Initial untouched open-file list and standard-stream globals consumed at process exit by
    `__stdio_exit_needed`. -/
def MuslRustStdioGlobalsInit (pl : LinkPlacement) : SepProp :=
  BssDataAtomInit ofl_headAtom pl ∗
  BssDataAtomInit stdio_exit_stderr_usedAtom pl ∗
  BssDataAtomInit stderr_usedAtom pl ∗
  RWDataAtomInit stderr_stderr_usedAtom pl ∗
  RWDataAtomInit stderr_FILEAtom pl

/-- Initial writable `.data` and zero-initialized `.bss` globals required at `_start` by
    `__init_libc` together with `MuslRustStdioGlobalsInit`. -/
def MuslRustStartupGlobalsInit (pl : LinkPlacement) : SepProp :=
  initLibcRustGlobalsInit pl ∗
  MuslRustStdioGlobalsInit pl

/-- Unpack `MuslRustStdioGlobalsInit pl` into `StdioExitUntouchedGlobals` with `.full` ownership
    and an untouched `232`-byte `__stderr_FILE` buffer. -/
theorem unpack_muslRustStdioGlobalsInit {pl : LinkPlacement}
    (hpl : MuslRustStartupPlacement pl) :
    MuslRustStdioGlobalsInit pl ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        StdioExitUntouchedGlobals pl .full .full .full .full .full
          (pl.atomAddr stderr_FILEAtom.id) fileBs := by
  unfold MuslRustStdioGlobalsInit StdioExitUntouchedGlobals
  have hofl : BssDataAtomInit ofl_headAtom pl = ptsToU64 (pl.atomAddr ofl_headAtom.id) .full 0#64 := rfl
  have hstdin : BssDataAtomInit stdio_exit_stderr_usedAtom pl =
      ptsToU64 (pl.symAddr "__stdin_used") .full 0#64 := by
    rw [hpl.stdin_used_sym]; rfl
  have hstdout : BssDataAtomInit stderr_usedAtom pl =
      ptsToU64 (pl.symAddr "__stdout_used") .full 0#64 := by
    rw [hpl.stdout_used_sym]; rfl
  have hstderr : RWDataAtomInit stderr_stderr_usedAtom pl ⊢
      ptsToU64 (pl.symAddr "__stderr_used") .full (pl.atomAddr stderr_FILEAtom.id) := by
    rw [hpl.stderr_used_sym, ← hpl.stderr_file_sym]
    exact rwDataAtomInit_stderr_used_eq pl
  rw [hofl, hstdin, hstdout]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hstderr (rwDataAtomInit_stderr_file_untouched pl))))) ?_
  simp only [sepExists_sepConj_right]
  refine sepExists_mono fun fileBs => ?_
  sep_cancel

/-- Pure ELF program-header (`phent = 56`) and single `PT_TLS` (`filesz = 48`, `memsz = 80`,
    `align = 8`) side conditions required by `initLibcRustSpec`. Every field defaults to
    `by decide` so concrete linked ELF images discharge `MuslRustTlsPhdrLayout` via `{}`. -/
structure MuslRustTlsPhdrLayout (phdrAddr : BitVec 64) (phnum : Nat)
    (tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) : Prop where
  phnum_lt : phnum < 2 ^ 64 := by decide
  phdr_pos : 0 < phdrAddr.toNat := by decide
  phdr_len : phdrBytes.length = 56 * phnum := by decide
  phdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide
  tls_lt : tlsIdx < phnum := by decide
  phdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
    word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr := by decide
  tls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx := by decide
  tls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr := by decide
  tls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 := by decide
  tls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 := by decide
  tls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 := by decide
  tdata_align : tdataVaddr.toNat % 8 = 0 := by decide
  tdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64 := by decide
  tdata_len : tdataBytes.length = 48 := by decide

/-- Post-`__init_libc` initialized runtime state handed to `.init_array[0]` (`hk.P0`), bundling
    8-byte aligned `TPIDR_EL0`, `ErrnoOwn`, the 80-byte TLS block (`48` B `.tdata` + `32` B zeroed
    `.tbss`), `.phdr` and `.tdata` read-only image bytes, and mutable musl globals (`__environ`,
    `__progname`, etc.). -/
def MuslRustPostInitState (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr tdataVaddr : BitVec 64) (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  let tp := Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  ⌜tp.toNat % 8 = 0⌝ ∗
  tpidrOwn .discarded tp ∗
  ErrnoOwn ∗
  ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  initLibcRustGlobalsPost pl sp0 inputs

/-- Bundled `.init_array` (3 entries), `.fini_array` (1 entry), and `__lock` contracts for
    `muslRust_execve_start_reaches` when musl's `FILE*` globals remain untouched across `main`
    (discharging `StdioExitUntouchedGlobals` automatically from `MuslRustStartupGlobalsInit`). -/
structure MuslRustExecveHooks (onExit : ProcessOutcome → Prop)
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
  hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
    (lockNoopSpec (pl.symAddr "__libc") .discarded)

/-- Lift `MuslRustExecveHooks` to `MuslRustStage2Hooks` given an unpacked `__stderr_FILE` slice. -/
def MuslRustExecveHooks.toStage2Hooks {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hk : MuslRustExecveHooks onExit pl ctx)
    (hpl : MuslRustStartupPlacement pl)
    (fileBs : List (BitVec 8)) (hunt : UntouchedFileBytes fileBs) :
    MuslRustStage2Hooks onExit pl ctx :=
  { hk with
    dqOfl := .full
    dqStdin := .full
    dqStdout := .full
    dqStderr := .full
    dqFile := .full
    fPtr := pl.atomAddr stderr_FILEAtom.id
    fileBs := fileBs
    hf_ne := hpl.stderr_file_ne_zero
    huntouched := hunt }

/-- End-to-end CRT entry theorem parameterized over a pre-verified `initLibcRustSpec` contract on
    `ctx`: starting at `pl.atomAddr startAtom.id` (`_start`) on a fresh `execve(2)` user stack,
    initializes musl globals, 80-byte TLS, `ErrnoOwn`, and frozen `LibcPostInitCtx`, runs `_init` +
    3-entry `.init_array`, invokes `main(argc, argv, envp)`, and exits via 1-entry `.fini_array` +
    `_fini` + `__stdio_exit_needed` + `_Exit`. -/
theorem muslRust_execve_start_reaches_of_initLibc {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx
      (initLibcRustSpec pl rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp))
    (hinit_post :
      MuslRustPostInitState pl rb.sp inputs phdrAddr tdataVaddr phdrBytes tdataBytes ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = hk.entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := hk.outBytes,
                   stderr := hk.errBytes,
                   fs := fs }⌝ ∗
        hk.QFini0 ∗
        stdoutStream hk.outBytes ∗
        stderrStream hk.errBytes ∗
        fsEntries hk.dqFs hk.entries ∗
        R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post := by
  have hunpack :
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R) ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        (ctx ∗ regsOwn rb ∗
          ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
          StackBelow rb.sp cap ∗
          (ptsTo phdrAddr .discarded phdrBytes ∗
            ptsTo tdataVaddr .discarded tdataBytes ∗
            initLibcRustGlobalsInit pl ∗
            tpidrOwn .full oldTp) ∗
          (R ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full
            (pl.atomAddr stderr_FILEAtom.id) fileBs)) := by
    unfold MuslRustStartupGlobalsInit
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (sepConj_mono_right _
            (unpack_muslRustStdioGlobalsInit hpl))))))))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_mono fun fileBs => ?_
    sep_cancel
  refine Reaches.mono_pre hunpack (Reaches.exists_left fun fileBs =>
    Reaches.pure_left fun hunt => ?_)
  let S_stdio := StdioExitUntouchedGlobals pl .full .full .full .full .full
    (pl.atomAddr stderr_FILEAtom.id) fileBs
  exact muslRust_start_reaches
    (postCtx := LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs))
    (preInit := ptsTo phdrAddr .discarded phdrBytes ∗
      ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsInit pl ∗
      tpidrOwn .full oldTp)
    (initLibcSpec := initLibcRustSpec pl rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      phdrBytes tdataBytes oldTp)
    (mainSpec := mainSpec)
    (R := R ∗ S_stdio)
    (R_main := R_main ∗ S_stdio)
    (R_exit := R_exit)
    hpl.toMuslRustStartPlacement
    (hk.toStage2Hooks hpl fileBs hunt)
    hctx
    hcap
    hinit_libc
    (fun rb_in _ hx0 hx1 => by
      dsimp only [initLibcRustSpec]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
          htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
          htls.tls_memsz, htls.tls_align, htls.tdata_align, htls.tdata_bound, htls.tdata_len⟩
        Entails.rfl)
    (fun _ _ _ _ _ _ => by
      dsimp only [initLibcRustSpec, MuslRustExecveHooks.toStage2Hooks]
      refine Entails.trans ?hpost_frame (sepConj_mono_right _ hinit_post)
      case hpost_frame =>
        dsimp only [MuslRustPostInitState]
        sep_cancel)
    libcPostInitCtx_need_locks_zero
    hmain
    hmain_x30
    (fun rb_in hv hx0 hx1 hx2 => by
      dsimp only [MuslRustExecveHooks.toStage2Hooks]
      have hm := hmain_pre rb_in hv hx0 hx1 hx2
      refine Entails.trans ?h1 (Entails.trans (sepConj_mono_left S_stdio hm) ?h2)
      case h1 => sep_perm
      case h2 => sep_perm)
    (fun rb_in rb_main hcs hv hx0 hx1 hx2 => by
      dsimp only [MuslRustExecveHooks.toStage2Hooks, MuslRustStage2Hooks.exitSpec, exitRustSpec]
      have hm := hmain_post rb_in rb_main hcs hv hx0 hx1 hx2
      refine Entails.trans ?h1 (Entails.trans (sepConj_mono_left S_stdio hm) ?h2)
      case h1 => sep_perm
      case h2 => sep_perm)

/-- Turnkey end-to-end `_start → __init_libc → .init_array → main → .fini_array → exit` bridge
    composing `muslRust_execve_start_reaches_of_initLibc` with `init_libc_sym_ok`. -/
theorem muslRust_execve_start_reaches {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes))
    (hinit_post :
      MuslRustPostInitState pl rb.sp inputs phdrAddr tdataVaddr phdrBytes tdataBytes ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = hk.entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := hk.outBytes,
                   stderr := hk.errBytes,
                   fs := fs }⌝ ∗
        hk.QFini0 ∗
        stdoutStream hk.outBytes ∗
        stderrStream hk.errBytes ∗
        fsEntries hk.dqFs hk.entries ∗
        R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post := by
  have hctx_start : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hctx (MuslRustStartupCtx_start pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hctx_init : ctx ⊢ initLibcRustCtx pl :=
    Entails.trans hctx (MuslRustStartupCtx_initLibc pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hinit_ok :
      AbiCallOk onExit (pl.symAddr "__init_libc") ctx
        (initLibcRustSpec pl rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          phdrBytes tdataBytes oldTp) :=
    AbiCallOk.mono_ctx hctx_init
      (init_libc_sym_ok rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp hpl.toMuslRustInitLibcPlacement hmemset hmemcpy)
  exact muslRust_execve_start_reaches_of_initLibc hpl htls hk hctx_start hcap
    hinit_ok hinit_post hmain hmain_x30 hmain_pre hmain_post

/-! ## Parameterized `PT_TLS` (`builtin_tls` & Large `SYS_mmap` Slow Path) & `tls_tid_off` -/

/-- Pure ELF program-header (`phent = 56`) and single `PT_TLS` side conditions for arbitrary
    `(filesz, memsz, align)` with power-of-2 `align ≥ 8`. Every field defaults to `by decide` so
    concrete linked ELF images discharge `MuslRustTlsPhdrLayoutParam` via `{}`. -/
structure MuslRustTlsPhdrLayoutParam (phdrAddr : BitVec 64) (phnum : Nat)
    (tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) : Prop where
  phnum_lt : phnum < 2 ^ 64 := by decide
  phdr_pos : 0 < phdrAddr.toNat := by decide
  phdr_len : phdrBytes.length = 56 * phnum := by decide
  phdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 := by decide
  tls_lt : tlsIdx < phnum := by decide
  phdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
    word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr := by decide
  tls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx := by decide
  tls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr := by decide
  tls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz := by decide
  tls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz := by decide
  tls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align := by decide
  align_ok : Pure.IsTlsAlign align := by decide
  filesz_le_memsz : filesz ≤ memsz := by decide
  size_noWrap : memsz + 3 * align + 0x100 < 2 ^ 64 := by decide
  tdata_bound : tdataVaddr.toNat + filesz ≤ 2 ^ 64 := by decide
  tdata_len : tdataBytes.length = filesz := by decide

/-- Pure alignment and `.tbss` bounds certifying that a zero-initialized 8-byte TLS slot
    at `tp + tlsTidOff` (such as `std::thread::current::id::ID` at `0x58` or `0x258`) lies inside
    the `.tbss` region of the main `PT_TLS` module. Every field defaults to `by decide`. -/
structure MuslRustTlsTidLayout (tdataVaddr : BitVec 64)
    (filesz memsz align : Nat) (tlsTidOff : BitVec 64) : Prop where
  tid_mod8 : tlsTidOff.toNat % 8 = 0 := by decide
  tid_lo : (Pure.tlsModuleOffset tdataVaddr align).toNat + filesz ≤ tlsTidOff.toNat := by decide
  tid_hi : tlsTidOff.toNat + 8 ≤
    (Pure.tlsModuleOffset tdataVaddr align).toNat + (Pure.tlsModuleSize tdataVaddr memsz align).toNat :=
    by decide

/-- Post-`__init_libc` runtime state for a parameterized small `PT_TLS` segment (`totSize ≤ 336`,
    allocated in `builtin_tls`). -/
def MuslRustPostInitStateSmallParam (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr tdataVaddr : BitVec 64) (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let tp := Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id)
  ⌜tp.toNat % align = 0 ∧
    tp.toNat % 8 = 0 ∧
    tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗
  ErrnoOwn ∗
  ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  initLibcRustGlobalsPost pl sp0 inputs

/-- Post-`__init_libc` runtime state for a large `PT_TLS` segment (`totSize > 336`, allocated via
    musl's inline `SYS_mmap` slow path), exposing an existentially quantified `mem` with its
    page-aligned bounds, `tpidrOwn .discarded tp`, `ErrnoOwn`, initialized TLS block, and
    `anonRange mem (Arm64.pageAlignUp totSize)`. -/
def MuslRustPostInitStateMmap (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr tdataVaddr : BitVec 64) (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  let pgLen := Arm64.pageAlignUp totSize
  (∃ₛ mem : BitVec 64,
    let tp := Pure.copyTlsTp align mem
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧
      mem.toNat % PAGE_SIZE = 0 ∧
      mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
      tp.toNat % align = 0 ∧
      tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    anonRange mem pgLen) ∗
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  initLibcRustGlobalsPost pl sp0 inputs

/-- Extract an 8-byte aligned zero-initialized TLS slot `ptsToU64 (tp + tlsTidOff) .full 0#64`
    (for arbitrary `tlsTidOff` such as `0x58` or `0x258`) from `MuslRustPostInitStateSmallParam`. -/
theorem MuslRustPostInitStateSmallParam.extract_tls_tid
    {pl : LinkPlacement} {sp0 : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr tdataVaddr : BitVec 64} {filesz memsz align : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {tlsTidOff : BitVec 64}
    (halign : Pure.IsTlsAlign align)
    (hfilesz_le : filesz ≤ memsz)
    (hnoWrap : memsz + 3 * align + 0x100 < 2 ^ 64)
    (htdata_len : tdataBytes.length = filesz)
    (htid : MuslRustTlsTidLayout tdataVaddr filesz memsz align tlsTidOff) :
    let tp := Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id)
    MuslRustPostInitStateSmallParam pl sp0 inputs phdrAddr tdataVaddr filesz memsz align
        phdrBytes tdataBytes ⊢
      ⌜tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧ (tp + tlsTidOff).toNat % 8 = 0⌝ ∗
      tpidrOwn .discarded tp ∗
      ErrnoOwn ∗
      ptsToU64 (tp + tlsTidOff) .full 0#64 ∗
      ptsTo phdrAddr .discarded phdrBytes ∗
      ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsPost pl sp0 inputs := by
  dsimp only [MuslRustPostInitStateSmallParam]
  have ⟨hmod_ge, _⟩ := Pure.tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have hmod_lt := (Pure.tlsModuleSize tdataVaddr memsz align).isLt
  refine pure_sepConj_elim_left fun ⟨hmodAl, hmod8, _⟩ => ?_
  have htid8 : (Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id) + tlsTidOff).toNat % 8 = 0 :=
    Pure.tp_add_tlsTidOff_mod8 hmod8 htid.tid_mod8
  have hExt := extract_tls_tbss_u64_slot (Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id))
    (modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat)
    (filesz := filesz)
    (tbssLen := (Pure.tlsModuleSize tdataVaddr memsz align).toNat - filesz)
    tlsTidOff tdataBytes htdata_len htid.tid_lo
    (by have := htid.tid_hi; omega) (by omega)
  refine pure_sepConj_intro_left ⟨hmodAl, hmod8, htid8⟩ ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hExt))) ?_
  sep_perm

/-- Extract an 8-byte aligned zero-initialized TLS slot `ptsToU64 (tp + tlsTidOff) .full 0#64`
    (for arbitrary `tlsTidOff` such as `0x258`) from `MuslRustPostInitStateMmap`. -/
theorem MuslRustPostInitStateMmap.extract_tls_tid
    {pl : LinkPlacement} {sp0 : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr tdataVaddr : BitVec 64} {filesz memsz align : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {tlsTidOff : BitVec 64}
    (halign : Pure.IsTlsAlign align)
    (hfilesz_le : filesz ≤ memsz)
    (hnoWrap : memsz + 3 * align + 0x100 < 2 ^ 64)
    (htdata_len : tdataBytes.length = filesz)
    (htid : MuslRustTlsTidLayout tdataVaddr filesz memsz align tlsTidOff) :
    MuslRustPostInitStateMmap pl sp0 inputs phdrAddr tdataVaddr filesz memsz align
        phdrBytes tdataBytes ⊢
      (∃ₛ tp : BitVec 64,
        ⌜tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧ (tp + tlsTidOff).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded tp ∗
        ErrnoOwn ∗
        ptsToU64 (tp + tlsTidOff) .full 0#64) ∗
      ptsTo phdrAddr .discarded phdrBytes ∗
      ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsPost pl sp0 inputs := by
  dsimp only [MuslRustPostInitStateMmap]
  have ⟨hmod_ge, _⟩ := Pure.tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have hmod_lt := (Pure.tlsModuleSize tdataVaddr memsz align).isLt
  refine sepConj_mono_left _ (sepExists_elim fun mem => ?_)
  refine pure_sepConj_elim_left fun ⟨_, _, _, hmodAl, hmod8, _⟩ => ?_
  let tp := Pure.copyTlsTp align mem
  have htid8 : (tp + tlsTidOff).toNat % 8 = 0 := Pure.tp_add_tlsTidOff_mod8 hmod8 htid.tid_mod8
  have hExt := extract_tls_tbss_u64_slot tp
    (modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat)
    (filesz := filesz)
    (tbssLen := (Pure.tlsModuleSize tdataVaddr memsz align).toNat - filesz)
    tlsTidOff tdataBytes htdata_len htid.tid_lo
    (by have := htid.tid_hi; omega) (by omega)
  refine Entails.trans ?_ (sepExists_intro _ tp)
  refine pure_sepConj_intro_left ⟨hmodAl, hmod8, htid8⟩ ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hExt))) ?_
  sep_cancel

private theorem muslRust_execve_start_reaches_of_custom_initLibc {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit extraPre : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_need : initLibcSpec.stackNeed ≤ 496)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs →
      rb_in.x1 = execveArgvStrBase inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        extraPre) ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs →
      rb_in.x1 = execveArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs) ∗
        hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = hk.entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := hk.outBytes,
                   stderr := hk.errBytes,
                   fs := fs }⌝ ∗
        hk.QFini0 ∗
        stdoutStream hk.outBytes ∗
        stderrStream hk.errBytes ∗
        fsEntries hk.dqFs hk.entries ∗
        R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        extraPre ∗
        R)
      post := by
  have hunpack :
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        extraPre ∗
        R) ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        (ctx ∗ regsOwn rb ∗
          ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
          StackBelow rb.sp cap ∗
          (ptsTo phdrAddr .discarded phdrBytes ∗
            ptsTo tdataVaddr .discarded tdataBytes ∗
            initLibcRustGlobalsInit pl ∗
            tpidrOwn .full oldTp ∗
            extraPre) ∗
          (R ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full
            (pl.atomAddr stderr_FILEAtom.id) fileBs)) := by
    unfold MuslRustStartupGlobalsInit
    refine Entails.trans (by sep_perm : _ ⊢ MuslRustStdioGlobalsInit pl ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (unpack_muslRustStdioGlobalsInit hpl)) ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_mono fun fileBs => ?_
    sep_cancel
  refine Reaches.mono_pre hunpack (Reaches.exists_left fun fileBs =>
    Reaches.pure_left fun hunt => ?_)
  let S_stdio := StdioExitUntouchedGlobals pl .full .full .full .full .full
    (pl.atomAddr stderr_FILEAtom.id) fileBs
  exact muslRust_start_reaches
    (postCtx := LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs))
    (preInit := ptsTo phdrAddr .discarded phdrBytes ∗
      ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsInit pl ∗
      tpidrOwn .full oldTp ∗
      extraPre)
    (initLibcSpec := initLibcSpec)
    (mainSpec := mainSpec)
    (R := R ∗ S_stdio)
    (R_main := R_main ∗ S_stdio)
    (R_exit := R_exit)
    hpl.toMuslRustStartPlacement
    (hk.toStage2Hooks hpl fileBs hunt)
    hctx
    (by
      dsimp only [MuslRustExecveHooks.toStage2Hooks]
      have h1 : 48 + initLibcSpec.stackNeed ≤ 544 := by omega
      have h2 : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤
          max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) :=
        Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
      exact Nat.le_trans h2 hcap)
    hinit_libc
    hinit_pre
    (fun rb_in rb_out hcs hv hx0 hx1 => by
      dsimp only [MuslRustExecveHooks.toStage2Hooks]
      exact hinit_post rb_in rb_out hcs hv hx0 hx1)
    libcPostInitCtx_need_locks_zero
    hmain
    hmain_x30
    (fun rb_in hv hx0 hx1 hx2 => by
      dsimp only [MuslRustExecveHooks.toStage2Hooks]
      have hm := hmain_pre rb_in hv hx0 hx1 hx2
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left S_stdio hm) (by sep_perm)))
    (fun rb_in rb_main hcs hv hx0 hx1 hx2 => by
      dsimp only [MuslRustExecveHooks.toStage2Hooks, MuslRustStage2Hooks.exitSpec, exitRustSpec]
      have hm := hmain_post rb_in rb_main hcs hv hx0 hx1 hx2
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left S_stdio hm) (by sep_perm)))

/-- Turnkey end-to-end CRT entry bridge for parameterized small `PT_TLS` segments
    (`totSize ≤ 336`, `builtin_tls` fast path). -/
theorem muslRust_execve_start_reaches_small_param {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {filesz memsz align : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (htls : MuslRustTlsPhdrLayoutParam phdrAddr phnum tdataVaddr tlsIdx filesz memsz align phdrBytes tdataBytes)
    (htot_le : (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes := by decide)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate filesz 0#8) tdataBytes))
    (hinit_post :
      MuslRustPostInitStateSmallParam pl rb.sp inputs phdrAddr tdataVaddr filesz memsz align
        phdrBytes tdataBytes ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = hk.entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := hk.outBytes,
                   stderr := hk.errBytes,
                   fs := fs }⌝ ∗
        hk.QFini0 ∗
        stdoutStream hk.outBytes ∗
        stderrStream hk.errBytes ∗
        fsEntries hk.dqFs hk.entries ∗
        R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post := by
  have hctx_start : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hctx (MuslRustStartupCtx_start pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hctx_init : ctx ⊢ initLibcRustCtx pl :=
    Entails.trans hctx (MuslRustStartupCtx_initLibc pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hinit_ok := AbiCallOk.mono_ctx hctx_init
    (init_libc_small_param_sym_ok rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      filesz memsz align phdrBytes tdataBytes oldTp hpl.toMuslRustInitLibcPlacement hmemset hmemcpy)
  refine Reaches.mono_pre (by sep_perm)
    (muslRust_execve_start_reaches_of_custom_initLibc
      (tdataVaddr := tdataVaddr) (phdrBytes := phdrBytes) (tdataBytes := tdataBytes)
      (oldTp := oldTp) (extraPre := emp) hpl hk hctx_start hcap
      (Nat.le_refl 496) hinit_ok
      (fun rb_in _ hx0 hx1 => by
        dsimp only [initLibcSmallParamSpec]
        refine pure_sepConj_intro_left
          ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
            htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
            htls.tls_memsz, htls.tls_align, htls.align_ok, htls.filesz_le_memsz,
            htls.size_noWrap, htot_le, htls.tdata_bound, htls.tdata_len⟩ (by sep_perm))
      (fun _ _ _ _ _ _ => by
        dsimp only [initLibcSmallParamSpec]
        refine Entails.trans ?_ (sepConj_mono_right _ hinit_post)
        dsimp only [MuslRustPostInitStateSmallParam]; sep_cancel)
      hmain hmain_x30 hmain_pre hmain_post)

/-- Turnkey end-to-end CRT entry bridge for large `PT_TLS` segments (`totSize > 336`, `SYS_mmap`
    slow path) in bounded VA/RAM mode (`vg : VaGranularity`), consuming
    `physMem (Arm64.pageAlignUp totSize) ∗ vaSlotsAt vg 2`. -/
theorem muslRust_execve_start_reaches_mmap_bounded (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {filesz memsz align : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (htls : MuslRustTlsPhdrLayoutParam phdrAddr phnum tdataVaddr tlsIdx filesz memsz align phdrBytes tdataBytes)
    (htot_gt : Pure.builtinTlsBytes < (Pure.tlsTotalSize tdataVaddr memsz align).toNat := by decide)
    (hpg_slot : Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ vg.slotBytes := by decide)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate filesz 0#8) tdataBytes))
    (hinit_post :
      MuslRustPostInitStateMmap pl rb.sp inputs phdrAddr tdataVaddr filesz memsz align
        phdrBytes tdataBytes ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = hk.entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := hk.outBytes,
                   stderr := hk.errBytes,
                   fs := fs }⌝ ∗
        hk.QFini0 ∗
        stdoutStream hk.outBytes ∗
        stderrStream hk.errBytes ∗
        fsEntries hk.dqFs hk.entries ∗
        R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        physMem (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat) ∗
        vaSlotsAt vg 2 ∗
        R)
      post := by
  have hctx_start : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hctx (MuslRustStartupCtx_start pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hctx_init : ctx ⊢ initLibcRustCtx pl :=
    Entails.trans hctx (MuslRustStartupCtx_initLibc pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hinit_ok := AbiCallOk.mono_ctx hctx_init
    (init_libc_mmap_bounded_sym_ok vg rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      filesz memsz align phdrBytes tdataBytes oldTp hpl.toMuslRustInitLibcPlacement hmemset hmemcpy)
  refine Reaches.mono_pre (by sep_perm)
    (muslRust_execve_start_reaches_of_custom_initLibc
      (tdataVaddr := tdataVaddr) (phdrBytes := phdrBytes) (tdataBytes := tdataBytes)
      (oldTp := oldTp)
      (extraPre := physMem (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat) ∗ vaSlotsAt vg 2)
      hpl hk hctx_start hcap (Nat.le_refl 496) hinit_ok
      (fun rb_in _ hx0 hx1 => by
        dsimp only [initLibcMmapBoundedSpec]
        refine pure_sepConj_intro_left
          ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
            htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
            htls.tls_memsz, htls.tls_align, htls.align_ok, htls.filesz_le_memsz,
            htls.size_noWrap, htot_gt, hpg_slot, htls.tdata_bound, htls.tdata_len⟩ (by sep_perm))
      (fun _ _ _ _ _ _ => by
        dsimp only [initLibcMmapBoundedSpec]
        refine Entails.trans ?_ (sepConj_mono_right _ hinit_post)
        dsimp only [MuslRustPostInitStateMmap]; sep_cancel)
      hmain hmain_x30 hmain_pre hmain_post)

/-- Turnkey end-to-end CRT entry bridge for large `PT_TLS` segments (`totSize > 336`, `SYS_mmap`
    slow path) in `.oomAllowed` mode, preserving `oomAllowed ∗ vaSlots 1` untouched into `hk.P0`. -/
theorem muslRust_execve_start_reaches_mmap_oom {onExit : ProcessOutcome → Prop}
    {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {filesz memsz align : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (htls : MuslRustTlsPhdrLayoutParam phdrAddr phnum tdataVaddr tlsIdx filesz memsz align phdrBytes tdataBytes)
    (htot_gt : Pure.builtinTlsBytes < (Pure.tlsTotalSize tdataVaddr memsz align).toNat := by decide)
    (hpg_36 : Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ 2 ^ 36 := by decide)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate filesz 0#8) tdataBytes))
    (hinit_post :
      (oomAllowed ∗ vaSlots 1 ∗
        MuslRustPostInitStateMmap pl rb.sp inputs phdrAddr tdataVaddr filesz memsz align
          phdrBytes tdataBytes) ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = hk.entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := hk.outBytes,
                   stderr := hk.errBytes,
                   fs := fs }⌝ ∗
        hk.QFini0 ∗
        stdoutStream hk.outBytes ∗
        stderrStream hk.errBytes ∗
        fsEntries hk.dqFs hk.entries ∗
        R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗
        ExecveStackLayout rb.sp inputs phdrAddr 56 phnum entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        oomAllowed ∗
        vaSlots 1 ∗
        R)
      post := by
  have hctx_start : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hctx (MuslRustStartupCtx_start pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hctx_init : ctx ⊢ initLibcRustCtx pl :=
    Entails.trans hctx (MuslRustStartupCtx_initLibc pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
  have hinit_ok := AbiCallOk.mono_ctx hctx_init
    (init_libc_mmap_oom_sym_ok rb.sp inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      filesz memsz align phdrBytes tdataBytes oldTp hpl.toMuslRustInitLibcPlacement hmemset hmemcpy)
  refine Reaches.mono_pre (by sep_perm)
    (muslRust_execve_start_reaches_of_custom_initLibc
      (tdataVaddr := tdataVaddr) (phdrBytes := phdrBytes) (tdataBytes := tdataBytes)
      (oldTp := oldTp) (extraPre := oomAllowed ∗ vaSlots 1)
      hpl hk hctx_start hcap (Nat.le_refl 496) hinit_ok
      (fun rb_in _ hx0 hx1 => by
        dsimp only [initLibcMmapOomSpec]
        refine pure_sepConj_intro_left
          ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
            htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
            htls.tls_memsz, htls.tls_align, htls.align_ok, htls.filesz_le_memsz,
            htls.size_noWrap, htot_gt, hpg_36, htls.tdata_bound, htls.tdata_len⟩ (by sep_perm))
      (fun _ _ _ _ _ _ => by
        dsimp only [initLibcMmapOomSpec]
        refine Entails.trans ?_ (sepConj_mono_right _ hinit_post)
        dsimp only [MuslRustPostInitStateMmap]; sep_cancel)
      hmain hmain_x30 hmain_pre hmain_post)

end VerifiedLibraries.MuslRust

end
