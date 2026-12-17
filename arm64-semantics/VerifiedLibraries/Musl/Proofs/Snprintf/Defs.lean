/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Snprintf
public import VerifiedLibraries.Musl.Proofs.Snprintf.Atoms

import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.Pure.Bytes
import ProofLib.ABI.RodataReloc

/-!
# Musl 1.2.5 `snprintf` / `vsnprintf` / `vfprintf` / `printf_core` Contracts & Invariants
(`VerifiedLibraries.Musl.Proofs.Snprintf.Defs`)

- **Role:** Untrusted library proof definitions (`Role::Proof`, `0` TCB).
- **Scope:** Placement predicates (`SnprintfPlacement`, `SnprintfBundlePlacement`), zero-stack
  callee contracts (`snprintfMemsetUninitSpec`, `snprintfMemcpyUninitSpec`), spatial `FILE`/
  `va_list` invariants (`SnBufFileOwn`, `VaListOwn`), `.rodata` extraction lemmas, and public
  `AbiSpec` / `CallSpec` contracts for musl `snprintf(buf, 9, "<U+%.4X>", c)` (`c.toNat ≤ 0x1F`),
  structured cleanly for downstream `printf_core` format-specifier extensions.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open AtomSep.Pure (leBytes64_length leBytes32_length)
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Zero-Stack `memset` / `memcpy` Callee Contracts -/

/-- Zero-stack contract for `memset(dst, c, n)` initializing `ptsToUninit dst n`
    (definitionally identical to `VerifiedLibraries.MuslRust.memsetUninitSpec`). -/
@[expose] def snprintfMemsetUninitSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat
  post := fun rb rb' =>
    ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
    ⌜rb'.x0 = rb.x0⌝

/-- Zero-stack contract for `memcpy(dst, src, n)` initializing `ptsToUninit dst n`
    (definitionally identical to `VerifiedLibraries.MuslRust.memcpyUninitSpec`). -/
@[expose] def snprintfMemcpyUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0⌝

/-! ## 2. Placement & Stack Budget -/

/-- Total stack headroom for `snprintf(buf, 9, "<U+%.4X>", c)` (`256 + 352 + 416 + 224 + 368 = 1616` B). -/
@[expose] def snprintfU04XStackNeed : Nat := 1616

/-- Linker placement side conditions for canonical musl `snprintf` and its callees. -/
structure SnprintfPlacement (pl : LinkPlacement) : Prop where
  sym_snprintf  : pl.symAddr "snprintf"  = pl.atomAddr snprintfAtom.id
  sym_vsnprintf : pl.symAddr "vsnprintf" = pl.atomAddr vsnprintfAtom.id
  sym_vfprintf  : pl.symAddr "vfprintf"  = pl.atomAddr vfprintfAtom.id
  sym_fwritex   : pl.symAddr "__fwritex" = pl.atomAddr fwritexAtom.id
  sym_towrite   : pl.symAddr "__towrite" = pl.atomAddr towriteAtom.id
  veneer_none   : ∀ id off, pl.veneerAt id off = none

/-- Linker placement side conditions for an arbitrary caller `SnprintfAtomBundle`. -/
structure SnprintfBundlePlacement (b : SnprintfAtomBundle) (pl : LinkPlacement) : Prop where
  sym_snprintf  : pl.symAddr "snprintf"  = pl.atomAddr b.snprintf.id
  sym_vsnprintf : pl.symAddr "vsnprintf" = pl.atomAddr b.vsnprintf.id
  sym_vfprintf  : pl.symAddr "vfprintf"  = pl.atomAddr b.vfprintf.id
  sym_fwritex   : pl.symAddr "__fwritex" = pl.atomAddr b.fwritex.id
  sym_towrite   : pl.symAddr "__towrite" = pl.atomAddr b.towrite.id
  veneer_none   : ∀ id off, pl.veneerAt id off = none

/-- Transport a caller `SnprintfBundlePlacement b pl` to canonical `SnprintfPlacement` under
    `remapAtomPlacement b.idMap pl`. -/
theorem SnprintfBundlePlacement.toCanonical {b : SnprintfAtomBundle} {pl : LinkPlacement}
    (hpl : SnprintfBundlePlacement b pl) :
    SnprintfPlacement (remapAtomPlacement b.idMap pl) where
  sym_snprintf := by
    have h : b.idMap snprintfAtom.id = b.snprintf.id := by
      unfold SnprintfAtomBundle.idMap snprintfAtom snprintfAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_snprintf
  sym_vsnprintf := by
    have h : b.idMap vsnprintfAtom.id = b.vsnprintf.id := by
      unfold SnprintfAtomBundle.idMap vsnprintfAtom snprintfAtomId vsnprintfAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_vsnprintf
  sym_vfprintf := by
    have h : b.idMap vfprintfAtom.id = b.vfprintf.id := by
      unfold SnprintfAtomBundle.idMap vfprintfAtom snprintfAtomId vsnprintfAtomId sn_writeAtomId
        vfprintfAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_vfprintf
  sym_fwritex := by
    have h : b.idMap fwritexAtom.id = b.fwritex.id := by
      unfold SnprintfAtomBundle.idMap fwritexAtom snprintfAtomId vsnprintfAtomId sn_writeAtomId
        vfprintfAtomId printf_coreAtomId pop_argAtomId pad_part_0AtomId fwritexAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_fwritex
  sym_towrite := by
    have h : b.idMap towriteAtom.id = b.towrite.id := by
      unfold SnprintfAtomBundle.idMap towriteAtom snprintfAtomId vsnprintfAtomId sn_writeAtomId
        vfprintfAtomId printf_coreAtomId pop_argAtomId pad_part_0AtomId fwritexAtomId
        towriteAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_towrite
  veneer_none id off := hpl.veneer_none (b.idMap id) off

/-! ## 3. Spatial Invariants for Active Buffered `FILE` & `va_list` -/

/-- Active 80-byte buffered `FILE` state touched by `__fwritex`, `pad_part_0`, and `printf_core`
    (`flags = 0`, `wend = bufPtr + 80`, `wpos = bufPtr + written.length`, `lbf = -1`). -/
@[expose] def SnBufFileOwn (fPtr bufPtr : BitVec 64) (written : List (BitVec 8)) : SepProp :=
  ⌜written.length ≤ 80 ∧ bufPtr.toNat + 80 < 2 ^ 64⌝ ∗
  ptsToU32 fPtr .full 0#32 ∗
  ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
  ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
  ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
  ptsTo bufPtr .full written ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (80 - written.length)

instance sepNoTpidr_snBufFileOwn (fPtr bufPtr : BitVec 64) (written : List (BitVec 8)) :
    SepNoTpidr (SnBufFileOwn fPtr bufPtr written) := by
  unfold SnBufFileOwn ptsToU32 ptsToU64; infer_instance

/-- Non-vacuity witness for `SnBufFileOwn` on an empty 80-byte buffer. -/
theorem SnBufFileOwn_nonvacuous (fPtr bufPtr : BitVec 64)
    (hva : bufPtr.toNat + 80 < 2 ^ 64) :
    (ptsToU32 fPtr .full 0#32 ∗
     ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
     ptsToU64 (fPtr + 40#64) .full bufPtr ∗
     ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
     ptsToUninit bufPtr 80) ⊢
    SnBufFileOwn fPtr bufPtr [] := by
  unfold SnBufFileOwn
  refine pure_sepConj_intro_left ⟨by decide, hva⟩ ?_
  simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil, emp_sepConj]
  exact Entails.rfl

/-- 32-byte AArch64 `va_list` (`__stack`, `__gr_top`, `__vr_top`, `__gr_offs`, `__vr_offs`). -/
@[expose] def VaListOwn (apPtr stackPtr grTop vrTop : BitVec 64)
    (grOffs vrOffs : BitVec 32) : SepProp :=
  ptsToU64 apPtr .full stackPtr ∗
  ptsToU64 (apPtr + 8#64) .full grTop ∗
  ptsToU64 (apPtr + 16#64) .full vrTop ∗
  ptsToU32 (apPtr + 24#64) .full grOffs ∗
  ptsToU32 (apPtr + 28#64) .full vrOffs

instance sepNoTpidr_vaListOwn (apPtr stackPtr grTop vrTop : BitVec 64)
    (grOffs vrOffs : BitVec 32) :
    SepNoTpidr (VaListOwn apPtr stackPtr grTop vrTop grOffs vrOffs) := by
  unfold VaListOwn ptsToU32 ptsToU64; infer_instance

/-- Non-vacuity witness for `VaListOwn`. -/
theorem VaListOwn_nonvacuous (apPtr stackPtr grTop vrTop : BitVec 64)
    (grOffs vrOffs : BitVec 32) :
    (ptsToU64 apPtr .full stackPtr ∗
     ptsToU64 (apPtr + 8#64) .full grTop ∗
     ptsToU64 (apPtr + 16#64) .full vrTop ∗
     ptsToU32 (apPtr + 24#64) .full grOffs ∗
     ptsToU32 (apPtr + 28#64) .full vrOffs) ⊢
    VaListOwn apPtr stackPtr grTop vrTop grOffs vrOffs :=
  Entails.rfl

/-! ## 4. Public Musl `snprintf` Subroutine Contracts -/

/-- AAPCS64 contract for musl `__towrite(f)` (`towriteAtom`, `stackNeed := 0`). -/
@[expose] def towriteSpec (fPtr bufPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = fPtr⌝ ∗
    ptsToU32 fPtr .full 0#32 ∗
    ptsTo (fPtr + 8#64) .full (List.replicate 16 0#8) ∗
    ptsTo (fPtr + 32#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
    ptsToU64 (fPtr + 56#64) .full 0#64 ∗
    ptsToU64 (fPtr + 88#64) .full bufPtr ∗
    ptsToU64 (fPtr + 96#64) .full 80#64 ∗
    ptsToU32 (fPtr + 136#64) .full 0#32
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU32 fPtr .full 0#32 ∗
    ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
    ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
    ptsToU64 (fPtr + 40#64) .full bufPtr ∗
    ptsToU64 (fPtr + 56#64) .full bufPtr ∗
    ptsToU64 (fPtr + 88#64) .full bufPtr ∗
    ptsToU64 (fPtr + 96#64) .full 80#64 ∗
    ptsToU32 (fPtr + 136#64) .full 0xffffffff#32

/-- AAPCS64 contract for musl `sn_write(f, 0, 0)` flushing `1 ≤ written.length ≤ remCap` bytes
    from `f->wbase = bufPtr` into `cookie->s = dstPtr` (`sn_writeAtom`, `stackNeed := 64`). -/
@[expose] def snWriteFlushSpec (fPtr cPtr bufPtr dstPtr : BitVec 64)
    (written : List (BitVec 8)) (remCap : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = fPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64 ∧
      1 ≤ written.length ∧ written.length ≤ remCap ∧
      remCap < 2 ^ 64 ∧
      bufPtr.toNat + written.length ≤ 2 ^ 64 ∧
      dstPtr.toNat + (written.length + 1) ≤ 2 ^ 64⌝ ∗
    ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
    ptsToU64 (fPtr + 56#64) .full bufPtr ∗
    ptsToU64 (fPtr + 88#64) .full bufPtr ∗
    ptsToU64 (fPtr + 152#64) .full cPtr ∗
    ptsToU64 cPtr .full dstPtr ∗
    ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 remCap) ∗
    ptsTo bufPtr .full written ∗
    ptsToUninit dstPtr (written.length + 1)
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (fPtr + 40#64) .full bufPtr ∗
    ptsToU64 (fPtr + 56#64) .full bufPtr ∗
    ptsToU64 (fPtr + 88#64) .full bufPtr ∗
    ptsToU64 (fPtr + 152#64) .full cPtr ∗
    ptsToU64 cPtr .full (dstPtr + BitVec.ofNat 64 written.length) ∗
    ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 (remCap - written.length)) ∗
    ptsTo bufPtr .full written ∗
    ptsTo dstPtr .full (written ++ [0#8])

/-- AAPCS64 contract for musl `__fwritex(srcPtr, addBs.length, fPtr)` on the buffered `lbf = -1`
    fast path (`fwritexAtom`, `stackNeed := 48`). Works uniformly for `addBs = []` and `addBs ≠ []`. -/
@[expose] def fwritexBufSpec (fPtr bufPtr srcPtr : BitVec 64) (dq : Dfrac)
    (written addBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧
      rb.x1 = BitVec.ofNat 64 addBs.length ∧
      rb.x2 = fPtr ∧
      written.length + addBs.length ≤ 80 ∧
      srcPtr.toNat + addBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo srcPtr dq addBs ∗
    SnBufFileOwn fPtr bufPtr written
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 addBs.length⌝ ∗
    ptsTo srcPtr dq addBs ∗
    SnBufFileOwn fPtr bufPtr (written ++ addBs)

/-- AAPCS64 contract for musl `pop_arg(argPtr, 11, apPtr)` (`pop_argAtom`, `stackNeed := 0`)
    popping a 32-bit unsigned integer (`UINT`, `cp < 2^32`) from `__gr_offs = -40` → `-32`. -/
@[expose] def popArgUintSpec (argPtr apPtr stackPtr grTop : BitVec 64) (dq : Dfrac) (cp : Nat) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = argPtr ∧
      rb.x1.truncate 32 = 11#32 ∧
      rb.x2 = apPtr ∧
      cp < 2 ^ 32⌝ ∗
    ptsToUninit argPtr 8 ∗
    ptsToU64 apPtr .full stackPtr ∗
    ptsToU64 (apPtr + 8#64) .full grTop ∗
    ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
    ptsToU32 (grTop - 40#64) dq (BitVec.ofNat 32 cp)
  post := fun _ _ =>
    ptsToU64 argPtr .full (BitVec.ofNat 64 cp) ∗
    ptsToU64 apPtr .full stackPtr ∗
    ptsToU64 (apPtr + 8#64) .full grTop ∗
    ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
    ptsToU32 (grTop - 40#64) dq (BitVec.ofNat 32 cp)

/-- AAPCS64 contract for GCC-outlined musl `pad.part.0(fPtr, ch, w, l)` (`pad_part_0Atom`,
    `stackNeed := 368`) appending `w - l` copies of `ch` (`0 < w - l < 256`) into an active
    80-byte buffered `FILE` (`SnBufFileOwn`). -/
@[expose] def padPart0BufSpec (fPtr bufPtr : BitVec 64) (ch : BitVec 8)
    (written : List (BitVec 8)) (w l : Nat) : AbiSpec where
  stackNeed := 368
  pre := fun rb =>
    ⌜rb.x0 = fPtr ∧
      rb.x1.truncate 8 = ch ∧
      rb.x2.truncate 32 = BitVec.ofNat 32 w ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 l ∧
      l < w ∧ w < 2 ^ 31 ∧ w - l < 256 ∧
      written.length + (w - l) ≤ 80⌝ ∗
    SnBufFileOwn fPtr bufPtr written
  post := fun _ _ =>
    SnBufFileOwn fPtr bufPtr (written ++ List.replicate (w - l) ch)

/-- AAPCS64 contract for the `f = 0` dry-run pass `printf_core(0, fmtPtr, apPtr, nlArg, nlType)`
    on `"<U+%.4X>\0"` (`printf_coreAtom`, `stackNeed := 224`). Returns `w0 = 0`. -/
@[expose] def printfCoreU04XDrySpec (fmtPtr : BitVec 64) (dqFmt : Dfrac) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ rb.x1 = fmtPtr⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes

/-- AAPCS64 contract for the emitting pass `printf_core(fPtr, fmtPtr, apPtr, nlArg, nlType)`
    on `"<U+%.4X>\0"` with `c : BitVec 32`, `c.toNat ≤ 0x1F` (`printf_coreAtom`, `stackNeed := 592`).
    Appends `u04XBodyBytes c` (8 bytes) into `fPtr`'s 80-byte buffer and returns `w0 = 8`. -/
@[expose] def printfCoreU04XEmitSpec (fPtr bufPtr fmtPtr apPtr stackPtr grTop : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) : AbiSpec where
  stackNeed := 592
  pre := fun rb =>
    ⌜rb.x0 = fPtr ∧
      rb.x1 = fmtPtr ∧
      rb.x2 = apPtr ∧
      fPtr ≠ 0#64 ∧
      c.toNat ≤ 0x1F ∧
      fmtPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes ∗
    SnBufFileOwn fPtr bufPtr [] ∗
    ptsToU64 apPtr .full stackPtr ∗
    ptsToU64 (apPtr + 8#64) .full grTop ∗
    ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
    ptsToU32 (grTop - 40#64) dqArg c
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 8#32⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes ∗
    SnBufFileOwn fPtr bufPtr (u04XBodyBytes c) ∗
    ptsToU64 apPtr .full stackPtr ∗
    ptsToU64 (apPtr + 8#64) .full grTop ∗
    ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
    ptsToU32 (grTop - 40#64) dqArg c

/-- AAPCS64 contract for musl `vfprintf(fPtr, fmtPtr, apPtr)` on `"<U+%.4X>\0"` (`vfprintfAtom`,
    `stackNeed := 1008`). -/
@[expose] def vfprintfU04XSpec (pl : LinkPlacement)
    (fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) : AbiSpec where
  stackNeed := 1008
  pre := fun rb =>
    ⌜rb.x0 = fPtr ∧
      rb.x1 = fmtPtr ∧
      rb.x2 = apPtr ∧
      fPtr ≠ 0#64 ∧
      savedBuf ≠ 0#64 ∧
      c.toNat ≤ 0x1F ∧
      fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧
      dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes ∗
    ptsToU32 fPtr .full 0#32 ∗
    ptsTo (fPtr + 8#64) .full (List.replicate 16 0#8) ∗
    ptsTo (fPtr + 32#64) .full (List.replicate 16 0#8) ∗
    ptsToU64 (fPtr + 56#64) .full 0#64 ∗
    ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
    ptsToU64 (fPtr + 88#64) .full savedBuf ∗
    ptsToU64 (fPtr + 96#64) .full 0#64 ∗
    ptsToU32 (fPtr + 136#64) .full 0#32 ∗
    ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
    ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
    ptsToU64 (fPtr + 152#64) .full cPtr ∗
    ptsToU64 cPtr .full dstPtr ∗
    ptsToU64 (cPtr + 8#64) .full 8#64 ∗
    VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
    ptsToU32 (grTop - 40#64) dqArg c ∗
    ptsToUninit dstPtr 9
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 8#32⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes ∗
    ptsToU32 fPtr .full 0#32 ∗
    ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
    ptsTo (fPtr + 32#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
    ptsToU64 (fPtr + 56#64) .full 0#64 ∗
    ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
    ptsTo (fPtr + 88#64) .full (Arm64.leBytes64 savedBuf ++ Arm64.leBytes64 0#64) ∗
    ptsToU32 (fPtr + 136#64) .full 0xffffffff#32 ∗
    ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
    ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
    ptsToU64 (fPtr + 152#64) .full cPtr ∗
    ptsToU64 cPtr .full (dstPtr + 8#64) ∗
    ptsToU64 (cPtr + 8#64) .full 0#64 ∗
    VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
    ptsToU32 (grTop - 40#64) dqArg c ∗
    ptsTo dstPtr .full (u04XBytes c)

/-- AAPCS64 contract for musl `vsnprintf(dstPtr, 9, fmtPtr, apPtr)` on `"<U+%.4X>\0"`
    (`vsnprintfAtom`, `stackNeed := 1360`). -/
@[expose] def vsnprintfU04XSpec (dstPtr fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) : AbiSpec where
  stackNeed := 1360
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧
      rb.x1 = 9#64 ∧
      rb.x2 = fmtPtr ∧
      rb.x3 = apPtr ∧
      c.toNat ≤ 0x1F ∧
      fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧
      dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes ∗
    VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
    ptsToU32 (grTop - 40#64) dqArg c ∗
    ptsToUninit dstPtr 9
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 8#32⌝ ∗
    ptsTo fmtPtr dqFmt u04XFmtBytes ∗
    VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
    ptsToU32 (grTop - 40#64) dqArg c ∗
    ptsTo dstPtr .full (u04XBytes c)

/-- V2 `CallSpec` for `snprintf(buf, 9, "<U+%.4X>", c)` (`snprintfAtom`,
    `stackNeed := snprintfU04XStackNeed = 1616`, `c.toNat ≤ 0x1F`).
    Writes the 9 bytes `"<U+00XX>\0"` (`u04XBytes c`) into `buf` and returns `w0 = 8` without
    allocating heap memory or mutating globals. -/
@[expose] def snprintfU04XSpec (dqFmt : Dfrac) (c : BitVec 32) : CallSpec :=
  .fn4 (stackNeed := snprintfU04XStackNeed)
    (pre := fun bufPtr size fmtPtr arg =>
      ⌜size = 9#64 ∧
        arg.truncate 32 = c ∧
        c.toNat ≤ 0x1F ∧
        fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧
        bufPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
      ptsTo fmtPtr dqFmt u04XFmtBytes ∗
      ptsToUninit bufPtr 9)
    (post := fun bufPtr _ fmtPtr _ ret =>
      ⌜ret.truncate 32 = 8#32⌝ ∗
      ptsTo fmtPtr dqFmt u04XFmtBytes ∗
      ptsTo bufPtr .full (u04XBytes c))

/-! ## 5. Shared `.rodata` & Spatial Splitting Helpers -/

theorem sn_abiCallOk_sym {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {sym : String} {id : AtomId} {spec : AbiSpec}
    (hsym : pl.symAddr sym = pl.atomAddr id)
    (hok : AbiCallOk onExit (pl.atomAddr id) ctx spec) :
    AbiCallOk onExit (pl.symAddr sym) ctx spec :=
  hsym ▸ hok

set_option maxRecDepth 200000 in
theorem states_X_pts {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded statesAtom pl) :
    ctx ⊢ ptsTo (pl.atomAddr statesAtom.id + 23#64) .discarded [0x0b#8] := by
  have heq : AtomSep.Pure.readSlice statesAtom.bytes 23 1 = [0x0b#8] := by decide +kernel
  have h := roDataAtomLoaded_extract_subslice statesAtom pl 23 1 (by decide) (by decide +kernel)
  have hrel : realizeRODataBytes statesAtom pl = statesAtom.bytes := rfl
  rw [hrel, heq] at h
  exact Entails.trans hro h

theorem xdigits_byte_pts {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded xdigitsAtom pl) (i : Nat) (hi : i < 16) :
    ctx ⊢ ptsTo (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 i) .discarded [hexUpperByte i] := by
  have hall : ∀ k : Fin 16,
      AtomSep.Pure.readSlice xdigitsAtom.bytes k.val 1 = [hexUpperByte k.val] := by decide
  have h := roDataAtomLoaded_extract_subslice xdigitsAtom pl i 1 (by decide) (by
    have hsz : xdigitsAtom.size = 16 := by decide
    omega)
  have hrel : realizeRODataBytes xdigitsAtom pl = xdigitsAtom.bytes := rfl
  rw [hrel, hall ⟨i, hi⟩] at h
  exact Entails.trans hro h

theorem sn_bufFile_eq {fPtr bufPtr : BitVec 64} {written : List (BitVec 8)}
    (hw : written.length ≤ 80) (hva : bufPtr.toNat + 80 < 2 ^ 64) :
    SnBufFileOwn fPtr bufPtr written =
      (ptsToU32 fPtr .full 0#32 ∗
       ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
       ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
       ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
       ptsTo bufPtr .full written ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (80 - written.length)) := by
  unfold SnBufFileOwn
  rw [show (written.length ≤ 80 ∧ bufPtr.toNat + 80 < 2 ^ 64) = True from
        propext ⟨fun _ => trivial, fun _ => ⟨hw, hva⟩⟩,
      pure_true, emp_sepConj]

theorem sn_bufFile_nil_eq {fPtr bufPtr : BitVec 64} (hva : bufPtr.toNat + 80 < 2 ^ 64) :
    SnBufFileOwn fPtr bufPtr [] =
      (ptsToU32 fPtr .full 0#32 ∗
       ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
       ptsToU64 (fPtr + 40#64) .full bufPtr ∗
       ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
       ptsToUninit bufPtr 80) := by
  unfold SnBufFileOwn
  rw [show (([] : List (BitVec 8)).length ≤ 80 ∧ bufPtr.toNat + 80 < 2 ^ 64) = True from
        propext ⟨fun _ => trivial, fun _ => ⟨by decide, hva⟩⟩,
      pure_true, emp_sepConj, ptsTo_nil, emp_sepConj]
  simp only [List.length_nil, Nat.sub_zero]
  rw [BitVec.add_zero]

theorem vaList_as_words {apPtr stackPtr grTop vrTop : BitVec 64} {grOffs vrOffs : BitVec 32} :
    VaListOwn apPtr stackPtr grTop vrTop grOffs vrOffs =
      (ptsToU64 apPtr .full stackPtr ∗
       ptsToU64 (apPtr + 8#64) .full grTop ∗
       ptsToU64 (apPtr + 16#64) .full vrTop ∗
       ptsToU64 (apPtr + 24#64) .full (vrOffs ++ grOffs)) := by
  unfold VaListOwn ptsToU64 ptsToU32
  have hl32 : ∀ v : BitVec 32, (Arm64.leBytes32 v).length = 4 := leBytes32_length
  rw [leBytes64_eq_append32 (vrOffs ++ grOffs)]
  have hlo : (vrOffs ++ grOffs).extractLsb' 0 32 = grOffs := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [Nat.zero_add, hi, decide_true, ↓reduceIte, Bool.true_and]
  have hhi : (vrOffs ++ grOffs).extractLsb' 32 32 = vrOffs := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hnot : ¬ (32 + i < 32) := by omega
    simp only [hi, decide_true, Bool.true_and, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hlo, hhi, ptsTo_append (by simp [hl32]), hl32]
  have h28 : apPtr + 24#64 + 4#64 = apPtr + 28#64 := by bv_omega
  rw [h28]

theorem replicate_add_u8 (a b : Nat) (x : BitVec 8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Split a 232-byte zeroed musl `FILE` struct into field-level atoms for `vsnprintf`/`vfprintf`. -/
theorem fileZero232_split {f : BitVec 64} :
    ptsTo f .full (List.replicate 232 0#8) =
      (ptsToU32 f .full 0#32 ∗
       ptsTo (f + 4#64) .full (List.replicate 4 0#8) ∗
       ptsTo (f + 8#64) .full (List.replicate 16 0#8) ∗
       ptsTo (f + 24#64) .full (List.replicate 8 0#8) ∗
       ptsTo (f + 32#64) .full (List.replicate 16 0#8) ∗
       ptsTo (f + 48#64) .full (List.replicate 8 0#8) ∗
       ptsToU64 (f + 56#64) .full 0#64 ∗
       ptsTo (f + 64#64) .full (List.replicate 8 0#8) ∗
       ptsToU64 (f + 72#64) .full 0#64 ∗
       ptsTo (f + 80#64) .full (List.replicate 8 0#8) ∗
       ptsToU64 (f + 88#64) .full 0#64 ∗
       ptsToU64 (f + 96#64) .full 0#64 ∗
       ptsTo (f + 104#64) .full (List.replicate 32 0#8) ∗
       ptsToU32 (f + 136#64) .full 0#32 ∗
       ptsToU32 (f + 140#64) .full 0#32 ∗
       ptsToU32 (f + 144#64) .full 0#32 ∗
       ptsTo (f + 148#64) .full (List.replicate 4 0#8) ∗
       ptsToU64 (f + 152#64) .full 0#64 ∗
       ptsTo (f + 160#64) .full (List.replicate 72 0#8)) := by
  have hz4 : List.replicate 4 0#8 = Arm64.leBytes32 0#32 := by simp [Arm64.leBytes32]
  have hz8 : List.replicate 8 0#8 = Arm64.leBytes64 0#64 := by simp [Arm64.leBytes64]
  have split_step : ∀ (p : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsTo p .full (List.replicate (a + b) 0#8) =
        (ptsTo p .full (List.replicate a 0#8) ∗
         ptsTo (p + BitVec.ofNat 64 a) .full (List.replicate b 0#8)) := fun p a b h => by
    rw [replicate_add_u8, ptsTo_append (by simp; omega), List.length_replicate]
  unfold ptsToU32 ptsToU64
  rw [show (232 : Nat) = 4 + 228 from rfl, split_step _ 4 228 (by decide)]
  rw [show (228 : Nat) = 4 + 224 from rfl, split_step _ 4 224 (by decide)]
  rw [show (224 : Nat) = 16 + 208 from rfl, split_step _ 16 208 (by decide)]
  rw [show (208 : Nat) = 8 + 200 from rfl, split_step _ 8 200 (by decide)]
  rw [show (200 : Nat) = 16 + 184 from rfl, split_step _ 16 184 (by decide)]
  rw [show (184 : Nat) = 8 + 176 from rfl, split_step _ 8 176 (by decide)]
  rw [show (176 : Nat) = 8 + 168 from rfl, split_step _ 8 168 (by decide)]
  rw [show (168 : Nat) = 8 + 160 from rfl, split_step _ 8 160 (by decide)]
  rw [show (160 : Nat) = 8 + 152 from rfl, split_step _ 8 152 (by decide)]
  rw [show (152 : Nat) = 8 + 144 from rfl, split_step _ 8 144 (by decide)]
  rw [show (144 : Nat) = 8 + 136 from rfl, split_step _ 8 136 (by decide)]
  rw [show (136 : Nat) = 8 + 128 from rfl, split_step _ 8 128 (by decide)]
  rw [show (128 : Nat) = 32 + 96 from rfl, split_step _ 32 96 (by decide)]
  rw [show (96 : Nat) = 4 + 92 from rfl, split_step _ 4 92 (by decide)]
  rw [show (92 : Nat) = 4 + 88 from rfl, split_step _ 4 88 (by decide)]
  rw [show (88 : Nat) = 4 + 84 from rfl, split_step _ 4 84 (by decide)]
  rw [show (84 : Nat) = 4 + 80 from rfl, split_step _ 4 80 (by decide)]
  rw [show (80 : Nat) = 8 + 72 from rfl, split_step _ 8 72 (by decide)]
  have ha : ∀ a b : Nat, (f + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = f + BitVec.ofNat 64 (a + b) :=
    fun a b => by bv_omega
  simp only [ha, hz4, hz8]

theorem u04XFmt_split_3_4_1_1 (fmtPtr : BitVec 64) (dq : Dfrac) :
    ptsTo fmtPtr dq u04XFmtBytes =
      (ptsTo fmtPtr dq [0x3c#8, 0x55#8, 0x2b#8] ∗
       ptsTo (fmtPtr + 3#64) dq [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
       ptsTo (fmtPtr + 7#64) dq [0x3e#8] ∗
       ptsTo (fmtPtr + 8#64) dq [0x00#8]) := by
  unfold u04XFmtBytes
  have h1 := ptsTo_append (addr := fmtPtr) (dq := dq)
    (bs1 := [0x3c#8, 0x55#8, 0x2b#8])
    (bs2 := [0x25#8, 0x2e#8, 0x34#8, 0x58#8, 0x3e#8, 0x00#8]) (by decide)
  have h2 := ptsTo_append (addr := fmtPtr + 3#64) (dq := dq)
    (bs1 := [0x25#8, 0x2e#8, 0x34#8, 0x58#8])
    (bs2 := [0x3e#8, 0x00#8]) (by decide)
  have h3 := ptsTo_append (addr := fmtPtr + 7#64) (dq := dq)
    (bs1 := [0x3e#8]) (bs2 := [0x00#8]) (by decide)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at h1 h2 h3
  rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1) = 3#64 by decide] at h1
  rw [show fmtPtr + 3#64 + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = fmtPtr + 7#64 by bv_omega] at h2
  rw [show fmtPtr + 7#64 + BitVec.ofNat 64 (0 + 1) = fmtPtr + 8#64 by bv_omega] at h3
  exact h1.trans (by rw [h2, h3])

end

end VerifiedLibraries.Musl.Snprintf
