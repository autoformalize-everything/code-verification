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
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcTail
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibc
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParamTail
import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParam

/-!
# Parameterized MuslRust `__init_libc` Contracts (`VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcParam`)

Instantiates `init_libc_atom_ok_of_tlsSpec` for arbitrary single-module `PT_TLS` segments
(`filesz`, `memsz`, power-of-2 `align ≥ 8`), providing:
1. `initLibcSmallParamSpec` / `init_libc_small_param_sym_ok` (`totSize ≤ 336`, `builtin_tls`).
2. `initLibcMmapBoundedSpec vg` / `init_libc_mmap_bounded_sym_ok` (`totSize > 336`, bounded
   `physMem (Arm64.pageAlignUp totSize) ∗ vaSlotsAt vg 2`).
3. `initLibcMmapOomSpec` / `init_libc_mmap_oom_sym_ok` (`totSize > 336`, `.oomAllowed`,
   preserving `oomAllowed ∗ vaSlots 1` untouched).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

public section

/-- Parameterized small-`PT_TLS` AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed := 496`)
    for any single `PT_TLS` segment with `totSize ≤ 336` (`builtin_tls` fast path). -/
@[expose] def initLibcSmallParamSpec (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 496
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧
      rb.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      totSize ≤ Pure.builtinTlsBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsInit pl ∗
    tpidrOwn .full oldTp
  post := fun _ _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let tp := Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % align = 0 ∧
      tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl sp0 inputs

#derive_abi_frames initLibcSmallParamSpec

/-- Bounded large-`PT_TLS` AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed := 496`)
    for any single `PT_TLS` segment with `totSize > 336`, consuming
    `physMem (Arm64.pageAlignUp totSize) ∗ vaSlotsAt vg 2`. -/
@[expose] def initLibcMmapBoundedSpec (vg : VaGranularity) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 496
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧
      rb.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧
      pgLen ≤ vg.slotBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsInit pl ∗
    tpidrOwn .full oldTp ∗
    physMem pgLen ∗
    vaSlotsAt vg 2
  post := fun _ _ =>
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
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl sp0 inputs

#derive_abi_frames initLibcMmapBoundedSpec

/-- `.oomAllowed` large-`PT_TLS` AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed := 496`)
    for any single `PT_TLS` segment with `totSize > 336`, threading `oomAllowed ∗ vaSlots 1`
    untouched. -/
@[expose] def initLibcMmapOomSpec (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 496
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧
      rb.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧
      pgLen ≤ 2 ^ 36 ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsInit pl ∗
    tpidrOwn .full oldTp ∗
    oomAllowed ∗
    vaSlots 1
  post := fun _ _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    oomAllowed ∗
    vaSlots 1 ∗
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
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl sp0 inputs

#derive_abi_frames initLibcMmapOomSpec

end -- public section

private theorem abiCallOk_pure_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {P : Prop}
    (h : P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { spec with pre := fun rb => ⌜P⌝ ∗ spec.pre rb } :=
  AbiCallOk.def_iff.mpr fun rb cap hsp hle =>
    Reaches.mono_pre (by dsimp only; sep_perm) (Reaches.pure_left fun hp =>
      AbiCallOk.def_iff.mp (h hp) rb cap hsp hle)

public section

/-- Symbol-level parameterized small-`PT_TLS` `__init_libc` proof (`totSize ≤ 336`). -/
theorem init_libc_small_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcSmallParamSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        filesz memsz align phdrBytes tdataBytes oldTp) := by
  rw [hpl.init_libc_sym]
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  let tp := Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id)
  let tlsPostRes : SepProp :=
    ⌜tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧ tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes
  let φ : Prop :=
    phnum < 2 ^ 64 ∧ 0 < phdrAddr.toNat ∧ phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧ tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧ filesz ≤ memsz ∧ memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      totSize ≤ Pure.builtinTlsBytes ∧ tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz
  have hBase : φ →
      AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcRustCtx pl)
        { stackNeed := 496
          pre := fun rb =>
            ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧ rb.x1 = execveArgvStrBase inputs⌝ ∗
            ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
            ptsTo phdrAddr .discarded phdrBytes ∗
            ptsTo tdataVaddr .discarded tdataBytes ∗
            initLibcRustGlobalsInit pl ∗
            tpidrOwn .full oldTp ∗
            emp
          post := fun _ _ =>
            tlsPostRes ∗
            LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
            ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
            initLibcRustGlobalsPost pl sp0 inputs } := fun ⟨hphnum_lt, hphdr_pos, hphdr_len,
      hphdr_bound, htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
      halign, hfilesz_le, hnoWrap, htot_le, htdata_bound, htdata_len⟩ => by
    have hphnum_toNat : (BitVec.ofNat 64 phnum).toNat = phnum := Nat.mod_eq_of_lt hphnum_lt
    refine init_libc_atom_ok_of_tlsSpec onExit pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr
      phdrBytes tdataBytes oldTp emp tlsPostRes
      (fun stackSzBs auxBytes libcBs sysinfoBs =>
        staticInitTlsSmallParamSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          filesz memsz align .full auxBytes .discarded phdrBytes .discarded tdataBytes
          stackSzBs libcBs .full sysinfoBs)
      (fun libcBs => staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)
      hpl hmemset (fun _ _ _ _ => rfl)
      (fun stackSzBs auxBytes libcBs sysinfoBs =>
        static_init_tls_small_param_sym_ok oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          filesz memsz align .full auxBytes .discarded phdrBytes .discarded tdataBytes
          stackSzBs libcBs .full sysinfoBs
          hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
          hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          hmemcpy)
      (fun libcBs hlen =>
        let ⟨h2, h8, h30⟩ := staticInitTlsLibcOutParam_disjoint_slices (pl.atomAddr main_tlsAtom.id) totSize align hlen
        ⟨staticInitTlsLibcOutParam_length _ _ _ hlen, h2, h8, h30⟩)
      (fun rb0 rb1 stackSzBs sysinfoBs libcBs _ hrb1x0 haux_len haux_bnd hw24 hw32 hw40 hst hsy hli => by
        dsimp only [staticInitTlsSmallParamSpec]
        rw [hrb1x0]
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        rw [hphnum_toNat]
        exact ⟨by omega, haux_bnd, hw24, hw32, hw40, hphdr_pos, hphdr_len, hphdr_bound,
          htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
          halign, hfilesz_le, hnoWrap, htot_le, htdata_bound, htdata_len,
          hpl.dynamic_sym, hpl.main_tls_ne_zero, hpl.builtin_tls_bound, hst, hli, hsy⟩)
      (fun rb0 rb1 rv stackSzBs sysinfoBs libcBs hrb1x0 => by
        dsimp only [staticInitTlsSmallParamSpec, tlsPostRes]
        rw [hrb1x0]
        refine Entails.trans ?_ (sepExists_intro _ tp)
        have hDupTp : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
          Entails.of_eq (pers_dup _)
        refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hDupTp) ?_
        dsimp only [tp, modSize, modOff, totSize]
        sep_perm)
  refine AbiCallOk.conseq (Nat.le_refl 496) (fun rb => ?_) (fun _ _ => ?_) (abiCallOk_pure_pre hBase)
  · dsimp only [initLibcSmallParamSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hrest⟩ => ?_
    refine pure_sepConj_intro_left hrest (pure_sepConj_intro_left ⟨hx0, hx1⟩ ?_)
    sep_perm
  · dsimp only [initLibcSmallParamSpec, tlsPostRes, tp, modSize, modOff]
    sep_perm

/-- Symbol-level bounded large-`PT_TLS` `__init_libc` proof (`totSize > 336`, consuming
    `physMem (Arm64.pageAlignUp totSize) ∗ vaSlotsAt vg 2`). -/
theorem init_libc_mmap_bounded_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcMmapBoundedSpec vg pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        filesz memsz align phdrBytes tdataBytes oldTp) := by
  rw [hpl.init_libc_sym]
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  let pgLen := Arm64.pageAlignUp totSize
  let tlsPreRes : SepProp := physMem pgLen ∗ vaSlotsAt vg 2
  let tlsPostRes : SepProp :=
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
    ptsTo tdataVaddr .discarded tdataBytes
  let φ : Prop :=
    phnum < 2 ^ 64 ∧ 0 < phdrAddr.toNat ∧ phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧ tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧ filesz ≤ memsz ∧ memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧ pgLen ≤ vg.slotBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧ tdataBytes.length = filesz
  have hBase : φ →
      AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcRustCtx pl)
        { stackNeed := 496
          pre := fun rb =>
            ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧ rb.x1 = execveArgvStrBase inputs⌝ ∗
            ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
            ptsTo phdrAddr .discarded phdrBytes ∗
            ptsTo tdataVaddr .discarded tdataBytes ∗
            initLibcRustGlobalsInit pl ∗
            tpidrOwn .full oldTp ∗
            tlsPreRes
          post := fun _ _ =>
            tlsPostRes ∗
            LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
            ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
            initLibcRustGlobalsPost pl sp0 inputs } := fun ⟨hphnum_lt, hphdr_pos, hphdr_len,
      hphdr_bound, htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
      halign, hfilesz_le, hnoWrap, htot_gt, hpg_slot, htdata_bound, htdata_len⟩ => by
    have hphnum_toNat : (BitVec.ofNat 64 phnum).toNat = phnum := Nat.mod_eq_of_lt hphnum_lt
    refine init_libc_atom_ok_of_tlsSpec onExit pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr
      phdrBytes tdataBytes oldTp tlsPreRes tlsPostRes
      (fun stackSzBs auxBytes libcBs sysinfoBs =>
        staticInitTlsMmapBoundedSpec vg pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          filesz memsz align .full auxBytes .discarded phdrBytes .discarded tdataBytes
          stackSzBs libcBs .full sysinfoBs)
      (fun libcBs => staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)
      hpl hmemset (fun _ _ _ _ => rfl)
      (fun stackSzBs auxBytes libcBs sysinfoBs =>
        static_init_tls_mmap_bounded_sym_ok vg oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          filesz memsz align .full auxBytes .discarded phdrBytes .discarded tdataBytes
          stackSzBs libcBs .full sysinfoBs
          hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
          hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          (by unfold initLibcRustCtx; sep_cancel)
          hmemcpy)
      (fun libcBs hlen =>
        let ⟨h2, h8, h30⟩ := staticInitTlsLibcOutParam_disjoint_slices (pl.atomAddr main_tlsAtom.id) totSize align hlen
        ⟨staticInitTlsLibcOutParam_length _ _ _ hlen, h2, h8, h30⟩)
      (fun rb0 rb1 stackSzBs sysinfoBs libcBs _ hrb1x0 haux_len haux_bnd hw24 hw32 hw40 hst hsy hli => by
        dsimp only [staticInitTlsMmapBoundedSpec, tlsPreRes]
        rw [hrb1x0]
        refine Entails.trans (by sep_perm : _ ⊢ BssDataAtomInit builtin_tlsAtom pl ∗ _) ?_
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_intro_left ?_ (by dsimp only [pgLen, totSize]; sep_perm)
        rw [hphnum_toNat]
        exact ⟨by omega, haux_bnd, hw24, hw32, hw40, hphdr_pos, hphdr_len, hphdr_bound,
          htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
          halign, hfilesz_le, hnoWrap, htot_gt, hpg_slot, htdata_bound, htdata_len,
          hpl.dynamic_sym, hpl.main_tls_ne_zero, hst, hli, hsy⟩)
      (fun rb0 rb1 rv stackSzBs sysinfoBs libcBs hrb1x0 => by
        dsimp only [staticInitTlsMmapBoundedSpec, tlsPostRes]
        rw [hrb1x0]
        refine sepExists_elim fun mem => ?_
        let tp := Pure.copyTlsTp align mem
        refine Entails.trans ?_ (sepExists_intro _ tp)
        have hDupTp : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
          Entails.of_eq (pers_dup _)
        refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hDupTp) ?_
        refine Entails.trans
          (Q := (tpidrOwn .discarded tp ∗
              ptsTo (rb0.sp - 0x190#64 + 0x60#64) .full
                ((Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable).flatMap leBytes64) ∗
              ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
              (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
                ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
              ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
              ptsTo phdrAddr .discarded phdrBytes ∗
              ptsTo tdataVaddr .discarded tdataBytes) ∗
            (⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
                tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧ tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
              tpidrOwn .discarded tp ∗ ErrnoOwn ∗
              ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
              anonRange mem pgLen))
          (by dsimp only [tp, pgLen, totSize, modSize, modOff]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (sepExists_intro (fun m : BitVec 64 =>
          let tp' := Pure.copyTlsTp align m
          ⌜MMAP_MIN_ADDR ≤ m.toNat ∧ m.toNat % PAGE_SIZE = 0 ∧ m.toNat + pgLen ≤ USER_VA_LIMIT ∧
            tp'.toNat % align = 0 ∧ tp'.toNat % 8 = 0 ∧ tp'.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          tpidrOwn .discarded tp' ∗ ErrnoOwn ∗
          ptsTo (tp' + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
          anonRange m pgLen) mem)) ?_
        sep_perm)
  refine AbiCallOk.conseq (Nat.le_refl 496) (fun rb => ?_) (fun _ _ => ?_) (abiCallOk_pure_pre hBase)
  · dsimp only [initLibcMmapBoundedSpec, tlsPreRes]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hrest⟩ => ?_
    refine pure_sepConj_intro_left hrest (pure_sepConj_intro_left ⟨hx0, hx1⟩ ?_)
    sep_perm
  · dsimp only [initLibcMmapBoundedSpec, tlsPostRes, pgLen, totSize, modSize, modOff]
    sep_perm

/-- Symbol-level `.oomAllowed` large-`PT_TLS` `__init_libc` proof (`totSize > 336`, preserving
    `oomAllowed ∗ vaSlots 1` untouched). -/
theorem init_libc_mmap_oom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcMmapOomSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        filesz memsz align phdrBytes tdataBytes oldTp) := by
  have hBnd := init_libc_mmap_bounded_sym_ok .gib64 sp0 inputs phdrAddr phnum entryAddr tdataVaddr
    tlsIdx filesz memsz align phdrBytes tdataBytes oldTp hpl hmemset hmemcpy
  have hFrm := AbiCallOk.frame (oomAllowed ∗ vaSlots 1) hBnd
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  let pgLen := Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  have hMint : (oomAllowed ∗ vaSlots 1) ⊢
      |==> (oomAllowed ∗ vaSlots 1 ∗ physMem pgLen ∗ vaSlotsAt .gib64 2) := by
    refine Entails.trans (oomAllowed_mint_vaSlots (k := 1) (by decide) 2) ?_
    refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
    rw [vaSlots_add 1 2, ← vaSlotsAt_gib64 2]
    refine Entails.trans (sepConj_mono_left _ (oomAllowed_mint_physMem pgLen)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  have hCall := AbiCallOk.def_iff.mp hFrm rb cap hsp hle
  have hPre :
      (initLibcRustCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (initLibcMmapOomSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          filesz memsz align phdrBytes tdataBytes oldTp).pre rb) ⊢
      |==> (initLibcRustCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ((initLibcMmapBoundedSpec .gib64 pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          filesz memsz align phdrBytes tdataBytes oldTp).pre rb ∗ (oomAllowed ∗ vaSlots 1))) := by
    dsimp only [initLibcMmapOomSpec, initLibcMmapBoundedSpec]
    have hSlotEq : VaGranularity.gib64.slotBytes = 2 ^ 36 := rfl
    rw [hSlotEq]
    refine Entails.trans (Q := (oomAllowed ∗ vaSlots 1) ∗ _) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hMint) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  refine Reaches.bupd_left hPre ?_
  refine Reaches.mono_post (fun pc' => ?_) hCall
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  dsimp only [AbiSpec.frame, initLibcMmapOomSpec, initLibcMmapBoundedSpec]
  sep_perm

end -- public section

end VerifiedLibraries.MuslRust
