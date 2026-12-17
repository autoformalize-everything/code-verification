/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs

/-!
# Transparent `execve(2)` Stack Layout & `td->tid` Startup Contracts (`StartupCli.Defs`)

Shared `@[expose]` definitions and `AbiSpec` contracts for
[LibsignalBinary](../../../../README.md):
1. `TransparentExecveStackLayout`: transparent (`@[expose]`) `execve(2)` initial stack layout
   matching `Arm64.Process.buildInitialStack` byte-for-byte, exposing the 8-byte top-of-stack
   zero sentinel (`List.replicate 8 0#8`) and packed `argv` C-string addresses without engine edits.
2. `initTpTidSpec`, `staticInitTlsTidSpec`, `initLibcTidSpec`, `startCTidSpec`, and `startTidSpec`:
   `MuslRust` CRT startup contracts persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid`)
   alongside `tpidrOwn .discarded tp`, `ErrnoOwn`, and `LibcPostInitCtx`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.Defs

open Arm64
open Arm64.Process (ProcessInputs)
open AtomSep (Dfrac SepProp SepPersistent AbiSpec emp ptsTo ptsToU64 ptsToU32 tpidrOwn)
open AtomSep.ObjLink (LinkPlacement BssDataAtomInit)
open AtomSep.Process (execveEnvpPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (ErrnoOwn LibcPostInitCtx libcAtom sysinfoAtom
  default_stacksizeAtom main_tlsAtom builtin_tlsAtom
  initLibcRustGlobalsInit initLibcRustGlobalsPost stage2StackNeed)
open VerifiedLibraries.MuslRust.Pure (pthreadPrefixBytes builtinTlsBytes copyTlsTp8)
open LibsignalBinary.Proofs.Runtime.Defs (cstrPaddedPtsTo)

/-! ## 1. Transparent `execve(2)` Stack Geometry & `TransparentExecveStackLayout` -/

/-- Total byte length of NUL-terminated byte strings in `strs`. -/
abbrev cstrTotalBytes : List (List (BitVec 8)) → Nat :=
  AtomSep.Process.cstrTotalBytes

/-- Concatenated NUL-terminated byte strings for `strs`. -/
abbrev cstrFlatBytes : List (List (BitVec 8)) → List (BitVec 8) :=
  AtomSep.Process.cstrFlatBytes

/-- Virtual addresses of each NUL-terminated string when packed sequentially from `baseAddr + off`. -/
abbrev cstrAddrsFrom : BitVec 64 → Nat → List (List (BitVec 8)) → List (BitVec 64) :=
  AtomSep.Process.cstrAddrsFrom

/-- Total byte length of `[infoBase, stackTop)`. -/
abbrev transparentInfoLen (inputs : ProcessInputs) : Nat :=
  AtomSep.Process.execveInfoLen inputs

/-- Natural-number start `stackTop - transparentInfoLen inputs` of the upper info block. -/
abbrev transparentInfoBaseNat (inputs : ProcessInputs) : Nat :=
  AtomSep.Process.execveInfoBaseNat inputs

/-- Base address of the upper info block (also the `AT_RANDOM` 16-byte buffer address). -/
abbrev transparentRandomAddr (inputs : ProcessInputs) : BitVec 64 :=
  AtomSep.Process.execveRandomAddr inputs

/-- Address of the `"aarch64\0"` `AT_PLATFORM` string in the initial stack frame. -/
abbrev transparentPlatformAddr (inputs : ProcessInputs) : BitVec 64 :=
  AtomSep.Process.execvePlatformAddr inputs

/-- Base address of the packed `argv` C-strings in the initial stack frame. -/
abbrev transparentArgvStrBase (inputs : ProcessInputs) : BitVec 64 :=
  AtomSep.Process.execveArgvStrBase inputs

/-- Deterministic `argv[0..argc-1]` C-string pointers placed on the initial stack. -/
abbrev transparentArgvAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  AtomSep.Process.execveArgvAddrs inputs

/-- Base address of the packed `envp` C-strings in the initial stack frame. -/
abbrev transparentEnvpStrBase (inputs : ProcessInputs) : BitVec 64 :=
  AtomSep.Process.execveEnvpStrBase inputs

/-- Deterministic `envp[0..envc-1]` C-string pointers placed on the initial stack. -/
abbrev transparentEnvpAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  AtomSep.Process.execveEnvpAddrs inputs

/-- Deterministic `AT_EXECFN` C-string pointer placed on the initial stack. -/
abbrev transparentExecfnAddr (inputs : ProcessInputs) : BitVec 64 :=
  AtomSep.Process.execveExecfnAddr inputs

/-- Fixed 18 non-null Linux AArch64 auxiliary-vector `(tag, val)` entries emitted by `Loader`. -/
abbrev transparentFixedAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  AtomSep.Process.execveFixedAuxvEntries inputs phdrAddr phent phnum entryAddr

/-- All non-null `(tag, val)` auxiliary-vector entries preceding the terminal `(AT_NULL, 0)` pair. -/
abbrev transparentAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  AtomSep.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr

/-- Number of unpadded 64-bit words in the `[sp, infoBase)` descriptor table. -/
abbrev transparentTableWordCount (inputs : ProcessInputs) : Nat :=
  AtomSep.Process.execveTableWordCount inputs

/-- Natural-number initial stack pointer `sp` built by `buildInitialStack`. -/
abbrev transparentInitialSpNat (inputs : ProcessInputs) : Nat :=
  AtomSep.Process.execveInitialSpNat inputs

/-- Initial 16-byte-aligned user stack pointer `sp` built by `buildInitialStack`. -/
abbrev transparentInitialSp (inputs : ProcessInputs) : BitVec 64 :=
  AtomSep.Process.execveInitialSp inputs

/-- Sequence of 64-bit table words at `[sp, infoBase)`. -/
abbrev transparentTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  AtomSep.Process.execveTableWords inputs phdrAddr phent phnum entryAddr

/-- Upper info-block byte payload at `[infoBase, stackTop)`. -/
abbrev transparentInfoBytes (inputs : ProcessInputs) : List (BitVec 8) :=
  AtomSep.Process.execveInfoBytes inputs

/-- Complete initialized byte payload at `[sp, stackTop)` built by `buildInitialStack`. -/
abbrev transparentFrameBytes (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 8) :=
  AtomSep.Process.execveFrameBytes inputs phdrAddr phent phnum entryAddr

/-- User `argv[1..argc-1]` `(argPtr, argBytes)` pairs placed on the initial stack. -/
@[expose] def transparentArgvPairs (inputs : ProcessInputs) : List (BitVec 64 × List (BitVec 8)) :=
  ((transparentArgvAddrs inputs).zip inputs.argv).drop 1

/-- Persistent `.discarded` ownership of an `argv` pointer slice paired with `(argPtr, arg)`
    7-byte-padded C-string descriptors (`cstrPaddedPtsTo`). -/
@[expose] def ArgvCstrsOwn (argvPtr : BitVec 64) :
    List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (argPtr, arg) :: rest =>
    (∃ₛ pad : List (BitVec 8),
      ptsToU64 argvPtr .discarded argPtr ∗
      cstrPaddedPtsTo argPtr .discarded arg pad) ∗
    ArgvCstrsOwn (argvPtr + 8#64) rest

instance instSepPersistentArgvCstrsOwn (argvPtr : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8))) :
    SepPersistent (ArgvCstrsOwn argvPtr pairs) := by
  induction pairs generalizing argvPtr with
  | nil => unfold ArgvCstrsOwn; infer_instance
  | cons p rest ih =>
    rcases p with ⟨argPtr, arg⟩
    have _ := ih (argvPtr + 8#64)
    unfold ArgvCstrsOwn
    infer_instance

/-- Transparent persistent separation-logic layout of the initial Linux AArch64 `execve(2)`
    user stack frame `[sp, stackTop)` populated by `ElfImage.loadState`. -/
abbrev TransparentExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : SepProp :=
  AtomSep.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr

/-! ## 2. `td->tid`-Persisting `MuslRust` Startup Contracts -/

/-- AAPCS64 contract for `__init_tp(td)` (`stackNeed := 32`) persisting
    `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = SIM_TID`) alongside
    `tpidrOwn .discarded tp` and `ErrnoOwn`. -/
@[expose] def initTpTidSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 .full tdBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun rb rb' =>
    let tp := rb.x0 + 0xc8#64
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
    ErrnoOwn ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

/-- `struct __libc` byte image after `static_init_tls` writes `tls_head = mainTlsAddr` (`+0x10`),
    `tls_cnt = 1` (`+0x28`), and `(tls_size = 0x140, tls_align = 8)` (`+0x18..0x28`). -/
@[expose] def tlsLibcSetup (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr))
      0x28 (leBytes64 1#64))
    0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)

/-- `struct __libc` byte image after `static_init_tls` + `__init_tp` (`can_do_threads = 1` at `+0x0`). -/
@[expose] def tlsLibcOut (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (tlsLibcSetup mainTlsAddr libcBs) 0 [1#8]

/-- AAPCS64 contract for `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`) persisting
    `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = 1#32`). -/
@[expose] def staticInitTlsTidSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl ∗
    tpidrOwn .full oldTp
  post := fun rb _ =>
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (tlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

/-- AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed = 496`) over
    `TransparentExecveStackLayout`, persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32`. -/
@[expose] def initLibcTidSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 496
  pre := fun rb =>
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧
      rb.x1 = transparentArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48⌝ ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsInit pl ∗
    tpidrOwn .full oldTp
  post := fun _ _ =>
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl sp0 inputs

/-- Non-returning contract for `_start_c` (`rb.x0 = sp0`, `rb.sp = sp0`) over
    `TransparentExecveStackLayout`. -/
@[expose] def startCTidSpec (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

/-- Non-returning contract for `_start` (`rb.sp = sp0`) over `TransparentExecveStackLayout`. -/
@[expose] def startTidSpec (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.sp = sp0⌝ ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

end LibsignalBinary.Proofs.Runtime.StartupCli.Defs
