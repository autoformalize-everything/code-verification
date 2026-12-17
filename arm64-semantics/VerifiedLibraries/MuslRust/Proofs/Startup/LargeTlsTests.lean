/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParam
import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcParam
import VerifiedLibraries.MuslRust.Proofs.Startup.ExecveBridge

/-!
# Large & Parameterized `PT_TLS` Startup Regression Tests

Exercises the parameterized `PT_TLS` startup pipeline (`__copy_tls`, `static_init_tls`,
`__init_libc`, and `ExecveBridge`) on:
1. A large `PT_TLS` segment (`p_filesz = 96`, `p_memsz = 592`, `p_align = 8`, `totSize = 832 > 336`,
   `tls_tid_off = 0x258`) taking the inline `SYS_mmap` slow path under both bounded (`VaGranularity`)
   and `.oomAllowed` modes, extracting `ptsToU64 (tp + 0x258#64) .full 0#64`.
2. A `16`-byte-aligned large `PT_TLS` segment with non-`16`-aligned `p_vaddr` (`0x420008`),
   exercising non-zero `tlsModuleOffset` and `tlsModuleSize` rounding.
3. A small parameterized non-`48/80` `PT_TLS` segment (`p_filesz = 16`, `p_memsz = 64`,
   `tls_tid_off = 0x48`, `totSize = 304 ≤ 336`) taking the `builtin_tls` fast path.
4. The legacy `48/80` `MuslRustTlsPhdrLayout` + `muslRust_execve_start_reaches` API for
   backwards compatibility.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Tests.LargeTls

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process
open VerifiedLibraries.MuslRust

private def mkPhdr56 (pType : BitVec 32) (vaddr filesz memsz align : BitVec 64) : List (BitVec 8) :=
  leBytes32 pType ++
  leBytes32 4#32 ++
  leBytes64 0#64 ++
  leBytes64 vaddr ++
  leBytes64 vaddr ++
  leBytes64 filesz ++
  leBytes64 memsz ++
  leBytes64 align

private def testPhdrAddr : BitVec 64 := 0x400040#64

/-- Fixture A: large `PT_TLS` (`p_filesz = 96`, `p_memsz = 592`, `p_align = 8`,
    `tls_tid_off = 0x258`, `totSize = 832 > 336`, `pageAlignUp = 4096`). -/
private def tdataVaddrA : BitVec 64 := 0x420000#64
private def tdataBytesA : List (BitVec 8) := List.replicate 96 0x5a#8
private def phdrBytesA : List (BitVec 8) :=
  mkPhdr56 6#32 testPhdrAddr 112#64 112#64 8#64 ++
  mkPhdr56 7#32 tdataVaddrA 96#64 592#64 8#64

/-- Fixture B: `16`-byte-aligned large `PT_TLS` with non-`16`-aligned `p_vaddr = 0x420008`
    (`p_filesz = 96`, `p_memsz = 592`, `p_align = 16`, `tls_tid_off = 0x258`). -/
private def tdataVaddrB : BitVec 64 := 0x420008#64
private def phdrBytesB : List (BitVec 8) :=
  mkPhdr56 6#32 testPhdrAddr 112#64 112#64 8#64 ++
  mkPhdr56 7#32 tdataVaddrB 96#64 592#64 16#64

/-- Fixture C: small parameterized non-`48/80` `PT_TLS` (`p_filesz = 16`, `p_memsz = 64`,
    `p_align = 8`, `tls_tid_off = 0x48`, `totSize = 304 ≤ 336`). -/
private def tdataVaddrC : BitVec 64 := 0x420000#64
private def tdataBytesC : List (BitVec 8) := List.replicate 16 0x33#8
private def phdrBytesC : List (BitVec 8) :=
  mkPhdr56 6#32 testPhdrAddr 112#64 112#64 8#64 ++
  mkPhdr56 7#32 tdataVaddrC 16#64 64#64 8#64

/-- Fixture D: legacy `48/80` `PT_TLS` (`p_filesz = 48`, `p_memsz = 80`, `p_align = 8`). -/
private def tdataBytesD : List (BitVec 8) := List.replicate 48 0x11#8
private def phdrBytesD : List (BitVec 8) :=
  mkPhdr56 6#32 testPhdrAddr 112#64 112#64 8#64 ++
  mkPhdr56 7#32 tdataVaddrA 48#64 80#64 8#64

/-! ### 1. Pure Layout & Default `by decide` Discharges -/

example : (Pure.tlsModuleOffset tdataVaddrA 8).toNat = 16 := by decide
example : (Pure.tlsModuleSize tdataVaddrA 592 8).toNat = 592 := by decide
example : (Pure.tlsTotalSize tdataVaddrA 592 8).toNat = 832 := by decide
example : Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddrA 592 8).toNat = 4096 := by decide

example : (Pure.tlsModuleOffset tdataVaddrB 16).toNat = 24 := by decide
example : (Pure.tlsModuleSize tdataVaddrB 592 16).toNat = 600 := by decide
example : (Pure.tlsTotalSize tdataVaddrB 592 16).toNat = 856 := by decide
example : Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddrB 592 16).toNat = 4096 := by decide

example : (Pure.tlsTotalSize tdataVaddrC 64 8).toNat = 304 := by decide

private theorem layoutA :
    MuslRustTlsPhdrLayoutParam testPhdrAddr 2 tdataVaddrA 1 96 592 8 phdrBytesA tdataBytesA := {}

private theorem tidLayoutA :
    MuslRustTlsTidLayout tdataVaddrA 96 592 8 0x258#64 := {}

private theorem layoutB :
    MuslRustTlsPhdrLayoutParam testPhdrAddr 2 tdataVaddrB 1 96 592 16 phdrBytesB tdataBytesA := {}

private theorem tidLayoutB :
    MuslRustTlsTidLayout tdataVaddrB 96 592 16 0x258#64 := {}

private theorem layoutC :
    MuslRustTlsPhdrLayoutParam testPhdrAddr 2 tdataVaddrC 1 16 64 8 phdrBytesC tdataBytesC := {}

private theorem tidLayoutC :
    MuslRustTlsTidLayout tdataVaddrC 16 64 8 0x48#64 := {}

private theorem layoutD :
    MuslRustTlsPhdrLayout testPhdrAddr 2 tdataVaddrA 1 phdrBytesD tdataBytesD := {}

/-! ### 2. Subroutine-Level Instantiations (`__copy_tls`, `static_init_tls`, `__init_libc`) -/

private theorem largeTls96_592_copy_tls_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MuslRustInitLibcPlacement pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (libcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__copy_tls") (initLibcRustCtx pl)
      (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddrA
        96 592 8 16 832 4096 .full .discarded .full tdataBytesA libcBs) :=
  copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddrA
    96 592 8 16 832 4096 .full .discarded .full tdataBytesA libcBs
    hpl.copy_tls_sym hpl.ven_memcpy (by unfold initLibcRustCtx; sep_cancel) hmemcpy

private theorem largeTls96_592_static_init_tls_mmap_bounded_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (oldTp : BitVec 64)
    (auxBytes stackSzBs libcBs sysinfoBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") (initLibcRustCtx pl)
      (staticInitTlsMmapBoundedSpec vg pl oldTp testPhdrAddr 2#64 tdataVaddrA 1 96 592 8
        .full auxBytes .discarded phdrBytesA .discarded tdataBytesA
        stackSzBs libcBs .full sysinfoBs) :=
  static_init_tls_mmap_bounded_sym_ok vg oldTp testPhdrAddr 2#64 tdataVaddrA 1 96 592 8
    .full auxBytes .discarded phdrBytesA .discarded tdataBytesA
    stackSzBs libcBs .full sysinfoBs
    hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
    hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    hmemcpy

private theorem largeTls96_592_static_init_tls_mmap_oom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (oldTp : BitVec 64)
    (auxBytes stackSzBs libcBs sysinfoBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") (initLibcRustCtx pl)
      (staticInitTlsMmapOomSpec pl oldTp testPhdrAddr 2#64 tdataVaddrA 1 96 592 8
        .full auxBytes .discarded phdrBytesA .discarded tdataBytesA
        stackSzBs libcBs .full sysinfoBs) :=
  static_init_tls_mmap_oom_sym_ok oldTp testPhdrAddr 2#64 tdataVaddrA 1 96 592 8
    .full auxBytes .discarded phdrBytesA .discarded tdataBytesA
    stackSzBs libcBs .full sysinfoBs
    hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
    hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    (by unfold initLibcRustCtx; sep_cancel)
    hmemcpy

private theorem largeTls96_592_init_libc_mmap_bounded_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (sp0 entryAddr oldTp : BitVec 64) (inputs : ProcessInputs) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcMmapBoundedSpec vg pl sp0 inputs testPhdrAddr 2 entryAddr tdataVaddrA 1 96 592 8
        phdrBytesA tdataBytesA oldTp) :=
  init_libc_mmap_bounded_sym_ok vg sp0 inputs testPhdrAddr 2 entryAddr tdataVaddrA 1 96 592 8
    phdrBytesA tdataBytesA oldTp hpl hmemset hmemcpy

private theorem largeTls96_592_init_libc_mmap_oom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (sp0 entryAddr oldTp : BitVec 64) (inputs : ProcessInputs) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcMmapOomSpec pl sp0 inputs testPhdrAddr 2 entryAddr tdataVaddrA 1 96 592 8
        phdrBytesA tdataBytesA oldTp) :=
  init_libc_mmap_oom_sym_ok sp0 inputs testPhdrAddr 2 entryAddr tdataVaddrA 1 96 592 8
    phdrBytesA tdataBytesA oldTp hpl hmemset hmemcpy

/-! ### 3. End-to-End `ExecveBridge` & `tls_tid_off` Extraction Regression Tests -/

/-- Bounded `.gib2` `ExecveBridge` test for `p_filesz = 96, p_memsz = 592, align = 8`,
    extracting `ptsToU64 (tp + 0x258#64) .full 0#64` directly into `hk.P0`. -/
private theorem largeTls96_592_execve_bridge_mmap_bounded_ok
    {onExit : ProcessOutcome → Prop} {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat} {inputs : ProcessInputs}
    {entryAddr oldTp : BitVec 64} {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (hinit_tid :
      ((∃ₛ tp : BitVec 64,
        ⌜tp.toNat % 8 = 0 ∧ tp.toNat % 8 = 0 ∧ (tp + 0x258#64).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded tp ∗
        ErrnoOwn ∗
        ptsToU64 (tp + 0x258#64) .full 0#64) ∗
        ptsTo testPhdrAddr .discarded phdrBytesA ∗
        ptsTo tdataVaddrA .discarded tdataBytesA ∗
        initLibcRustGlobalsPost pl rb.sp inputs) ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗ hk.P3 ∗ R) ⊢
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
        ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo testPhdrAddr .discarded phdrBytesA ∗
        ptsTo tdataVaddrA .discarded tdataBytesA ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        physMem 4096 ∗
        vaSlotsAt .gib2 2 ∗
        R)
      post :=
  muslRust_execve_start_reaches_mmap_bounded .gib2 hpl layoutA (by decide) (by decide)
    hk hctx hcap hmemset hmemcpy
    (Entails.trans
      (MuslRustPostInitStateMmap.extract_tls_tid
        layoutA.align_ok layoutA.filesz_le_memsz layoutA.size_noWrap layoutA.tdata_len tidLayoutA)
      hinit_tid)
    hmain hmain_x30 hmain_pre hmain_post

/-- `.oomAllowed` `ExecveBridge` test for `p_filesz = 96, p_memsz = 592, align = 8`,
    preserving `oomAllowed ∗ vaSlots 1` untouched and extracting `tp + 0x258#64`. -/
private theorem largeTls96_592_execve_bridge_mmap_oom_ok
    {onExit : ProcessOutcome → Prop} {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat} {inputs : ProcessInputs}
    {entryAddr oldTp : BitVec 64} {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (hinit_tid :
      (oomAllowed ∗ vaSlots 1 ∗
        (∃ₛ tp : BitVec 64,
          ⌜tp.toNat % 8 = 0 ∧ tp.toNat % 8 = 0 ∧ (tp + 0x258#64).toNat % 8 = 0⌝ ∗
          tpidrOwn .discarded tp ∗
          ErrnoOwn ∗
          ptsToU64 (tp + 0x258#64) .full 0#64) ∗
        ptsTo testPhdrAddr .discarded phdrBytesA ∗
        ptsTo tdataVaddrA .discarded tdataBytesA ∗
        initLibcRustGlobalsPost pl rb.sp inputs) ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗ hk.P3 ∗ R) ⊢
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
        ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo testPhdrAddr .discarded phdrBytesA ∗
        ptsTo tdataVaddrA .discarded tdataBytesA ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        oomAllowed ∗
        vaSlots 1 ∗
        R)
      post :=
  muslRust_execve_start_reaches_mmap_oom hpl layoutA (by decide) (by decide)
    hk hctx hcap hmemset hmemcpy
    (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _
        (MuslRustPostInitStateMmap.extract_tls_tid
          layoutA.align_ok layoutA.filesz_le_memsz layoutA.size_noWrap layoutA.tdata_len tidLayoutA)))
      (Entails.trans (by sep_perm) hinit_tid))
    hmain hmain_x30 hmain_pre hmain_post

/-- `.oomAllowed` `ExecveBridge` test for `align = 16` with non-`16`-aligned `p_vaddr = 0x420008`. -/
private theorem largeTls96_592_align16_execve_bridge_mmap_oom_ok
    {onExit : ProcessOutcome → Prop} {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat} {inputs : ProcessInputs}
    {entryAddr oldTp : BitVec 64} {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 96 0#8) tdataBytesA))
    (hinit_tid :
      (oomAllowed ∗ vaSlots 1 ∗
        (∃ₛ tp : BitVec 64,
          ⌜tp.toNat % 16 = 0 ∧ tp.toNat % 8 = 0 ∧ (tp + 0x258#64).toNat % 8 = 0⌝ ∗
          tpidrOwn .discarded tp ∗
          ErrnoOwn ∗
          ptsToU64 (tp + 0x258#64) .full 0#64) ∗
        ptsTo testPhdrAddr .discarded phdrBytesB ∗
        ptsTo tdataVaddrB .discarded tdataBytesA ∗
        initLibcRustGlobalsPost pl rb.sp inputs) ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗ hk.P3 ∗ R) ⊢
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
        ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo testPhdrAddr .discarded phdrBytesB ∗
        ptsTo tdataVaddrB .discarded tdataBytesA ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        oomAllowed ∗
        vaSlots 1 ∗
        R)
      post :=
  muslRust_execve_start_reaches_mmap_oom hpl layoutB (by decide) (by decide)
    hk hctx hcap hmemset hmemcpy
    (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _
        (MuslRustPostInitStateMmap.extract_tls_tid
          layoutB.align_ok layoutB.filesz_le_memsz layoutB.size_noWrap layoutB.tdata_len tidLayoutB)))
      (Entails.trans (by sep_perm) hinit_tid))
    hmain hmain_x30 hmain_pre hmain_post

/-- Small parameterized `PT_TLS` (`16/64`, `tls_tid_off = 0x48`) `builtin_tls` fast-path test. -/
private theorem smallParam16_64_execve_bridge_ok
    {onExit : ProcessOutcome → Prop} {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat} {inputs : ProcessInputs}
    {entryAddr oldTp : BitVec 64} {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 16 0#8) tdataBytesC))
    (hinit_tid :
      let tp := Pure.copyTlsTp 8 (pl.atomAddr builtin_tlsAtom.id)
      (⌜tp.toNat % 8 = 0 ∧ tp.toNat % 8 = 0 ∧ (tp + 0x48#64).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded tp ∗
        ErrnoOwn ∗
        ptsToU64 (tp + 0x48#64) .full 0#64 ∗
        ptsTo testPhdrAddr .discarded phdrBytesC ∗
        ptsTo tdataVaddrC .discarded tdataBytesC ∗
        initLibcRustGlobalsPost pl rb.sp inputs) ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗ hk.P3 ∗ R) ⊢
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
        ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo testPhdrAddr .discarded phdrBytesC ∗
        ptsTo tdataVaddrC .discarded tdataBytesC ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post :=
  muslRust_execve_start_reaches_small_param hpl layoutC (by decide)
    hk hctx hcap hmemset hmemcpy
    (Entails.trans
      (MuslRustPostInitStateSmallParam.extract_tls_tid
        layoutC.align_ok layoutC.filesz_le_memsz layoutC.size_noWrap layoutC.tdata_len tidLayoutC)
      hinit_tid)
    hmain hmain_x30 hmain_pre hmain_post

/-- Backwards-compatibility check for the legacy `48/80` `MuslRustTlsPhdrLayout` +
    `muslRust_execve_start_reaches` API. -/
private theorem backwardsCompat_48_80_execve_bridge_ok
    {onExit : ProcessOutcome → Prop} {ctx R R_main R_exit : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat} {inputs : ProcessInputs}
    {entryAddr oldTp : BitVec 64} {mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartupPlacement pl)
    (hk : MuslRustExecveHooks onExit pl
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)))
    (hctx : ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytesD))
    (hinit_post :
      MuslRustPostInitState pl rb.sp inputs testPhdrAddr tdataVaddrA phdrBytesD tdataBytesD ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr rb.sp inputs)) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗ hk.P3 ∗ R) ⊢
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
        ExecveStackLayout rb.sp inputs testPhdrAddr 56 2 entryAddr ∗
        StackBelow rb.sp cap ∗
        ptsTo testPhdrAddr .discarded phdrBytesD ∗
        ptsTo tdataVaddrA .discarded tdataBytesD ∗
        MuslRustStartupGlobalsInit pl ∗
        tpidrOwn .full oldTp ∗
        R)
      post :=
  muslRust_execve_start_reaches hpl layoutD hk hctx hcap hmemset hmemcpy
    hinit_post hmain hmain_x30 hmain_pre hmain_post

end VerifiedLibraries.MuslRust.Tests.LargeTls
