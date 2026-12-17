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
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.CopyTlsDecomp

/-!
# MuslRust `__copy_tls` Non-Empty `PT_TLS` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls`)

Verifies GCC-compiled `copy_tlsAtom` (`__copy_tls(mem)`, `stackNeed := 80`) via ProofLib V4
(`NoTpidr` + `Shallow` 4-origin `MemState`) for AArch64 Variant I TLS with `PT_TLS`
(`filesz = 48`, `memsz = 80`, `align = 8`) fitting in `builtin_tls` (`336` B):
- `__libc` holds `tls_head = mainTlsAddr ≠ 0`, `tls_size = 0x140#64`, `tls_align = 8#64`,
  `tls_cnt = 1#64`.
- `main_tls` (`48` B at `mainTlsAddr`) holds `{ next = 0, image = tdataVaddr, len = 48,
  size = 80, align = 8, offset = 16 }`.
- Executes 1 loop iteration: stores `tp + 0x10#64` into `dtv[1]` (`mem + 0x138#64`), invokes
  `memcpy(tp + 0x10#64, tdataVaddr, 48)` (parameterized over `memcpySpec` from `Contracts.lean`
  with zero dependency on `Proofs/Leaves/*`), loads `main_tls.next = 0`, exits the loop, stores
  `1#64` at `dtv[0]` (`mem + 0x130#64`) and `dtv` at `td + 0xc0`, and returns `x0 = td` exposing:
  1. `ptsTo td .full (copyTlsRustTdBs mem)` (`200`-byte `struct __pthread` for `__init_tp`), and
  2. `ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8)` (`80`-byte initialized TLS).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.CopyTlsDecomp

public section

/-- `48`-byte serialized `struct tls_module` for `main_tls` with arbitrary `PT_TLS` parameters:
    `{ next = 0, image = tdataVaddr, len = filesz, size = modSize, align, offset = modOff }`. -/
def mainTlsModuleBytesParam (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 (BitVec.ofNat 64 filesz) ++
    leBytes64 (BitVec.ofNat 64 modSize) ++ leBytes64 (BitVec.ofNat 64 align) ++
    leBytes64 (BitVec.ofNat 64 modOff)

theorem mainTlsModuleBytesParam_def (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff =
      leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 (BitVec.ofNat 64 filesz) ++
        leBytes64 (BitVec.ofNat 64 modSize) ++ leBytes64 (BitVec.ofNat 64 align) ++
        leBytes64 (BitVec.ofNat 64 modOff) := by
  unfold mainTlsModuleBytesParam
  rfl

@[simp] theorem mainTlsModuleBytesParam_length (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff).length = 48 := by
  simp [mainTlsModuleBytesParam]

/-- `48`-byte serialized `struct tls_module` for `main_tls` (`next = 0`, `image = tdataVaddr`,
    `len = 0x30`, `size = 0x50`, `align = 8`, `offset = 0x10`). -/
def mainTlsModuleBytes (tdataVaddr : BitVec 64) : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 0x30#64 ++
    leBytes64 0x50#64 ++ leBytes64 8#64 ++ leBytes64 0x10#64

theorem mainTlsModuleBytes_def (tdataVaddr : BitVec 64) :
    mainTlsModuleBytes tdataVaddr =
      leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 0x30#64 ++
        leBytes64 0x50#64 ++ leBytes64 8#64 ++ leBytes64 0x10#64 := by
  unfold mainTlsModuleBytes
  rfl

@[simp] theorem mainTlsModuleBytes_length (tdataVaddr : BitVec 64) :
    (mainTlsModuleBytes tdataVaddr).length = 48 := by
  simp [mainTlsModuleBytes]

theorem mainTlsModuleBytesParam_rust_eq (tdataVaddr : BitVec 64) :
    mainTlsModuleBytesParam tdataVaddr 48 80 8 16 = mainTlsModuleBytes tdataVaddr := by
  unfold mainTlsModuleBytesParam mainTlsModuleBytes
  rfl

/-- `200`-byte `struct __pthread` slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` from
    a zeroed buffer of total TLS size `totSize` (`td->dtv = mem + (totSize - 16)` stored at `+0xc0`,
    all other bytes `0#8`). -/
def copyTlsTdBsParam (totSize : Nat) (mem : BitVec 64) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (List.replicate 200 0#8) 192 (leBytes64 (Pure.copyTlsDtv totSize mem))

@[simp] theorem copyTlsTdBsParam_length (totSize : Nat) (mem : BitVec 64) :
    (copyTlsTdBsParam totSize mem).length = Pure.pthreadPrefixBytes := by
  unfold copyTlsTdBsParam Pure.pthreadPrefixBytes
  rw [AtomSep.Pure.writeSlice_length
    (by rw [List.length_replicate, AtomSep.Pure.leBytes64_length]; decide)]
  exact List.length_replicate

/-- `200`-byte `struct __pthread` slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` from
    zeroed `builtin_tls` (`td->dtv = mem + 0x130#64` stored at `+0xc0`, all other bytes `0#8`). -/
def copyTlsRustTdBs (mem : BitVec 64) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (List.replicate 200 0#8) 192 (leBytes64 (Pure.copyTlsDtv1 mem))

@[simp] theorem copyTlsRustTdBs_length (mem : BitVec 64) :
    (copyTlsRustTdBs mem).length = Pure.pthreadPrefixBytes := by
  unfold copyTlsRustTdBs Pure.pthreadPrefixBytes
  rw [AtomSep.Pure.writeSlice_length
    (by rw [List.length_replicate, AtomSep.Pure.leBytes64_length]; decide)]
  exact List.length_replicate

theorem copyTlsTdBsParam_rust_eq (mem : BitVec 64) :
    copyTlsTdBsParam 0x140 mem = copyTlsRustTdBs mem := by
  unfold copyTlsTdBsParam copyTlsRustTdBs
  rw [Pure.copyTlsDtv_0x140_eq]

/-- Parameterized AAPCS64 contract for `__copy_tls(mem)` (`stackNeed := 80`) on any zeroed buffer
    of length `bufLen ≥ totSize` (`builtin_tls` or an `mmap`'d page-aligned region) with 1 `PT_TLS`
    module (`filesz`, `modSize`, power-of-2 `align ≥ 8`, `modOff`, `totSize`). -/
@[expose] def copyTlsParamSpec (pl : LinkPlacement)
    (mainTlsAddr tdataVaddr : BitVec 64)
    (filesz modSize align modOff totSize bufLen : Nat)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0.toNat + bufLen ≤ 2 ^ 64 ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ modSize ∧
      200 + align + modOff + modSize + 16 ≤ totSize ∧
      totSize ≤ bufLen ∧
      totSize < 2 ^ 64 ∧
      mainTlsAddr ≠ 0#64 ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 16 =
        leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) ∧
      AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 (BitVec.ofNat 64 align) ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64⌝ ∗
    ptsTo rb.x0 .full (List.replicate bufLen 0#8) ∗
    ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let td := Pure.copyTlsTd align mem
    let tp := Pure.copyTlsTp align mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tp = td + 0xc8#64 ∧
      tp.toNat % align = 0 ∧
      tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

#derive_abi_frames copyTlsParamSpec

/-- AAPCS64 contract for `__copy_tls(mem)` (`stackNeed := 80`) on zeroed `builtin_tls` (`336` B)
    with 1 `PT_TLS` module (`filesz = 48`, `memsz = 80`, `align = 8`). -/
@[expose] def copyTlsRustSpec (pl : LinkPlacement) (mainTlsAddr tdataVaddr : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      mainTlsAddr ≠ 0#64 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 16 = leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
      AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64⌝ ∗
    ptsTo rb.x0 .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
    ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let td := Pure.copyTlsTd8 mem
    let tp := Pure.copyTlsTp8 mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tp = td + 0xc8#64 ∧
      tp.toNat % 8 = 0⌝ ∗
    ptsTo td .full (copyTlsRustTdBs mem) ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

#derive_abi_frames copyTlsRustSpec

end -- public section

private theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem replicate_add_eq (a b : Nat) (x : BitVec 8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ptsTo_replicate_split {base : BitVec 64} (a b : Nat) (b0 : BitVec 8)
    (h64 : a + b ≤ 2 ^ 64) :
    ptsTo base .full (List.replicate (a + b) b0) =
      (ptsTo base .full (List.replicate a b0) ∗
        ptsTo (base + BitVec.ofNat 64 a) .full (List.replicate b b0)) := by
  rw [replicate_add_eq, ptsTo_append (by rw [List.length_replicate, List.length_replicate]; exact h64),
    List.length_replicate]

private theorem split_zero_buf_for_copyTls_param (mem : BitVec 64)
    {filesz modSize align modOff totSize bufLen : Nat}
    (halign : Pure.IsTlsAlign align)
    (hfilesz_le : filesz ≤ modSize)
    (htot_ge : 200 + align + modOff + modSize + 16 ≤ totSize)
    (htot_le_buf : totSize ≤ bufLen)
    (htot_lt : totSize < 2 ^ 64)
    (hbuf64 : bufLen ≤ 2 ^ 64) :
    let pad := (Pure.copyTlsPad align mem).toNat
    let td := Pure.copyTlsTd align mem
    let tp := Pure.copyTlsTp align mem
    let dtv := Pure.copyTlsDtv totSize mem
    ptsTo mem .full (List.replicate bufLen 0#8) =
      (ptsTo mem .full (List.replicate pad 0#8) ∗
        ptsTo td .full (List.replicate 200 0#8) ∗
        ptsTo tp .full (List.replicate modOff 0#8) ∗
        ptsTo (tp + BitVec.ofNat 64 modOff) .full (List.replicate filesz 0#8) ∗
        ptsTo (tp + BitVec.ofNat 64 (modOff + filesz)) .full (List.replicate (modSize - filesz) 0#8) ∗
        ptsTo (tp + BitVec.ofNat 64 (modOff + modSize)) .full
          (List.replicate ((totSize - 16) - (pad + 200 + modOff + modSize)) 0#8) ∗
        ptsTo dtv .full (List.replicate 16 0#8) ∗
        ptsTo (dtv + 16#64) .full (List.replicate (bufLen - totSize) 0#8)) := by
  have hpad_lt : (Pure.copyTlsPad align mem).toNat < align := Pure.copyTlsPad_toNat_lt halign mem
  let pad := (Pure.copyTlsPad align mem).toNat
  let gap := (totSize - 16) - (pad + 200 + modOff + modSize)
  have hbuf : bufLen =
      pad + (200 + (modOff + (filesz + ((modSize - filesz) + (gap + (16 + (bufLen - totSize))))))) := by
    omega
  have htd : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd align mem := by
    unfold Pure.copyTlsTd
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htp : Pure.copyTlsTd align mem + BitVec.ofNat 64 200 = Pure.copyTlsTp align mem := rfl
  have htpFilesz : (Pure.copyTlsTp align mem + BitVec.ofNat 64 modOff) + BitVec.ofNat 64 filesz =
      Pure.copyTlsTp align mem + BitVec.ofNat 64 (modOff + filesz) := by
    rw [BitVec.add_assoc, ofNat64_add]
  have htpModSize : (Pure.copyTlsTp align mem + BitVec.ofNat 64 (modOff + filesz)) +
      BitVec.ofNat 64 (modSize - filesz) =
      Pure.copyTlsTp align mem + BitVec.ofNat 64 (modOff + modSize) := by
    rw [BitVec.add_assoc, ofNat64_add, show modOff + filesz + (modSize - filesz) = modOff + modSize by omega]
  have hdtv : (Pure.copyTlsTp align mem + BitVec.ofNat 64 (modOff + modSize)) + BitVec.ofNat 64 gap =
      Pure.copyTlsDtv totSize mem := by
    unfold Pure.copyTlsTp Pure.copyTlsDtv
    rw [← htd]
    have hc8 : (0xc8#64 : BitVec 64) = BitVec.ofNat 64 200 := rfl
    have hdtvOff : BitVec.ofNat 64 totSize - 16#64 = BitVec.ofNat 64 (totSize - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : totSize < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : totSize - 16 < 2 ^ 64),
        show 2 ^ 64 - 16 + totSize = 2 ^ 64 + (totSize - 16) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hc8, hdtvOff, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
        ofNat64_add (modOff + modSize) gap,
        ofNat64_add 200 (modOff + modSize + gap),
        ofNat64_add pad (200 + (modOff + modSize + gap))]
    have hsum : pad + (200 + (modOff + modSize + gap)) = totSize - 16 := by omega
    rw [hsum]
  have hdtv16 : Pure.copyTlsDtv totSize mem + BitVec.ofNat 64 16 = Pure.copyTlsDtv totSize mem + 16#64 := rfl
  dsimp only
  conv => lhs; rw [hbuf]
  rw [ptsTo_replicate_split pad _ 0#8 (by omega), htd]
  rw [ptsTo_replicate_split 200 _ 0#8 (by omega), htp]
  rw [ptsTo_replicate_split modOff _ 0#8 (by omega)]
  rw [ptsTo_replicate_split filesz _ 0#8 (by omega), htpFilesz]
  rw [ptsTo_replicate_split (modSize - filesz) _ 0#8 (by omega), htpModSize]
  rw [ptsTo_replicate_split gap _ 0#8 (by omega), hdtv]
  rw [ptsTo_replicate_split (base := Pure.copyTlsDtv totSize mem) 16 (bufLen - totSize) 0#8 (by omega), hdtv16]

private theorem merge_tls_block_param (tp : BitVec 64)
    {filesz modSize modOff : Nat} (tdataBytes : List (BitVec 8))
    (hlen : tdataBytes.length = filesz) (hfilesz_le : filesz ≤ modSize) (hmod64 : modSize ≤ 2 ^ 64) :
    (ptsTo (tp + BitVec.ofNat 64 modOff) .full tdataBytes ∗
      ptsTo (tp + BitVec.ofNat 64 (modOff + filesz)) .full (List.replicate (modSize - filesz) 0#8)) =
      ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) := by
  have haddr : (tp + BitVec.ofNat 64 modOff) + BitVec.ofNat 64 tdataBytes.length =
      tp + BitVec.ofNat 64 (modOff + filesz) := by
    rw [hlen, BitVec.add_assoc, ofNat64_add]
  rw [← haddr, ← ptsTo_append (by rw [hlen, List.length_replicate]; omega)]

private theorem take_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private theorem drop_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), ← h, List.drop_length, List.nil_append]

private theorem readSlice_split16_lo {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 a := by
  have h1 : (AtomSep.Pure.readSlice bs off 16).take 8 = AtomSep.Pure.readSlice bs off 8 := by
    unfold AtomSep.Pure.readSlice
    rw [List.take_take]
    rfl
  rw [← h1, h]
  exact take_append_exact (AtomSep.Pure.leBytes64_length a)

private theorem readSlice_split16_hi {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    AtomSep.Pure.readSlice bs (off + 8) 8 = leBytes64 b := by
  have h1 : (AtomSep.Pure.readSlice bs off 16).drop 8 = AtomSep.Pure.readSlice bs (off + 8) 8 := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_take, List.drop_drop, Nat.add_comm]
  rw [← h1, h]
  exact drop_append_exact (AtomSep.Pure.leBytes64_length a)

private theorem readSlice_mainTlsParam_0 (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) 0 8 =
      leBytes64 0#64 := by
  unfold mainTlsModuleBytesParam AtomSep.Pure.readSlice
  simp only [List.append_assoc, List.drop_zero]
  exact take_append_exact (AtomSep.Pure.leBytes64_length 0#64)

private theorem readSlice_mainTlsParam_8 (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) 8 8 =
      leBytes64 tdataVaddr := by
  unfold mainTlsModuleBytesParam AtomSep.Pure.readSlice
  simp only [List.append_assoc]
  rw [drop_append_exact (AtomSep.Pure.leBytes64_length 0#64)]
  exact take_append_exact (AtomSep.Pure.leBytes64_length tdataVaddr)

private theorem readSlice_mainTlsParam_16 (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) 16 8 =
      leBytes64 (BitVec.ofNat 64 filesz) := by
  unfold mainTlsModuleBytesParam AtomSep.Pure.readSlice
  simp only [List.append_assoc]
  rw [← List.append_assoc (leBytes64 0#64) (leBytes64 tdataVaddr)]
  rw [drop_append_exact (by rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length])]
  exact take_append_exact (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 filesz))

private theorem readSlice_mainTlsParam_40 (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) 0x28 8 =
      leBytes64 (BitVec.ofNat 64 modOff) := by
  unfold mainTlsModuleBytesParam AtomSep.Pure.readSlice
  rw [drop_append_exact (by simp [AtomSep.Pure.leBytes64_length] :
    (leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 (BitVec.ofNat 64 filesz) ++
      leBytes64 (BitVec.ofNat 64 modSize) ++ leBytes64 (BitVec.ofNat 64 align)).length = 40)]
  exact List.take_of_length_le (by rw [AtomSep.Pure.leBytes64_length]; decide)

private theorem page_add_lo12 (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0x0000000000000fff#64) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

private def copyTlsMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == copy_tlsAtom.id && off == 0x74 then none else pl.veneerAt id off
    symAddr := fun s =>
      if s == "memcpy" then pl.callTarget copy_tlsAtom.id 0x74 (.sym "memcpy" false)
      else pl.symAddr s }

private theorem copyTls_relocs_props :
    ∀ r ∈ copy_tlsAtom.relocs,
      ((r.kind = .adrpHi21 ∨ r.kind = .addLo12) ∧ r.target = .sym "__libc" false) ∨
      (r.kind = .call26 ∧ r.offset = 0x74 ∧ r.target = .sym "memcpy" false ∧ r.addend = 0) := by
  decide

private theorem copyTls_noPairAt (off : Nat) :
    relaxableAdrpAddAt copy_tlsAtom off = none ∧
    relaxableGotPairAt copy_tlsAtom off = none ∧
    relaxableTlsIePairAt copy_tlsAtom off = none := by
  have h1 : ∀ k < 43, relaxableAdrpAddAt copy_tlsAtom (4 * k) = none ∧
      relaxableGotPairAt copy_tlsAtom (4 * k) = none ∧
      relaxableTlsIePairAt copy_tlsAtom (4 * k) = none := by decide
  have hrb : ∀ r ∈ copy_tlsAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 172 := by decide
  cases hr : relocSiteAt copy_tlsAtom.relocs off with
  | none =>
      exact ⟨by unfold relaxableAdrpAddAt; simp [hr],
        by unfold relaxableGotPairAt; simp [hr],
        by unfold relaxableTlsIePairAt; simp [hr]⟩
  | some r =>
      have ⟨hmem, hoff⟩ := relocSiteAt_some hr
      have ⟨hm, hlt⟩ := hrb r hmem
      subst hoff
      have heq : 4 * (r.offset / 4) = r.offset := by omega
      rw [← heq]; exact h1 (r.offset / 4) (by omega)

private theorem copyTls_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt copy_tlsAtom.relocs off = some r) :
    singleRelocRealizesWord copy_tlsAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord copy_tlsAtom.id (copyTlsMaskPl pl) pc off w0 wElf0 r := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  subst hoff
  rcases copyTls_relocs_props r hmem with ⟨hk, ht⟩ | ⟨hk, h74, ht, hadd⟩
  · rcases hk with hk | hk <;>
      simp [singleRelocRealizesWord, hk, ht, copyTlsMaskPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hk, h74, ht, hadd, copyTlsMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      LinkPlacement.callTarget]

private theorem copyTls_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords copy_tlsAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords copy_tlsAtom (copyTlsMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords]
      cases h : relocSiteAt copy_tlsAtom.relocs off with
      | none => rfl
      | some r => exact copyTls_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
      have ⟨ha, hg, ht⟩ := copyTls_noPairAt off
      simp only [codeAtomRealizesWords, ha, hg, ht]
      congr 1
      · cases h : relocSiteAt copy_tlsAtom.relocs off with
        | none => rfl
        | some r => exact copyTls_singleReloc_mask pl _ off _ _ h
      · exact copyTls_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem copyTls_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded copy_tlsAtom pl ⊢ CodeAtomLoaded copy_tlsAtom (copyTlsMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  simpa [copyTlsMaskPl, copyTls_realizesWords_mask pl (pl.atomAddr copy_tlsAtom.id)] using hreal

private theorem copyTls_veneers_mask (pl : LinkPlacement) :
    emp ⊢ AtomVeneersLoaded copy_tlsAtom (copyTlsMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  rcases copyTls_relocs_props r hr with ⟨hk, _⟩ | ⟨_, h74, _, _⟩
  · rcases hk with hk | hk <;> rcases hkind with h1 | h1 <;> rw [hk] at h1 <;> cases h1
  · simp [copyTlsMaskPl, h74]

/-- 4-origin shallow memory state for parameterized `__copy_tls`:
    - Origin `0`: `libc` (`libcDq`, `104` B)
    - Origin `1`: `main_tls` (`mainTlsDq`, `48` B)
    - Origin `2`: `td` (`.mut`, `200` B `struct __pthread` prefix)
    - Origin `3`: `dtv` (`.mut`, `16` B `dtv[0..1]`) -/
private def copyTlsParamMem0 (libc mainTlsAddr tdataVaddr mem : BitVec 64)
    (filesz modSize align modOff totSize : Nat)
    (mainTlsDq libcDq : Dfrac) (libcBs : List (BitVec 8)) : MemState :=
  memState4
    ⟨.immut libcDq, ⟨libc, 104⟩⟩ libcBs
    ⟨.immut mainTlsDq, ⟨mainTlsAddr, 48⟩⟩ (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff)
    ⟨.mut, ⟨Pure.copyTlsTd align mem, 200⟩⟩ (List.replicate 200 0#8)
    ⟨.mut, ⟨Pure.copyTlsDtv totSize mem, 16⟩⟩ (List.replicate 16 0#8)

private theorem copyTlsParamMem0_wellSized (libc mainTlsAddr tdataVaddr mem : BitVec 64)
    (filesz modSize align modOff totSize : Nat)
    (mainTlsDq libcDq : Dfrac) (libcBs : List (BitVec 8)) (hLibcLen : libcBs.length = 104) :
    (copyTlsParamMem0 libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
      mainTlsDq libcDq libcBs).WellSized := by
  refine memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact hLibcLen
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact mainTlsModuleBytesParam_length tdataVaddr filesz modSize align modOff
  | 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact List.length_replicate
  | 3 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact List.length_replicate
  | _ + 4 =>
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

private theorem copyTlsParamMem0_interp (libc mainTlsAddr tdataVaddr mem : BitVec 64)
    (filesz modSize align modOff totSize : Nat)
    (mainTlsDq libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    Shallow.interp (L := arm64V4Arch.logic)
      (copyTlsParamMem0 libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
        mainTlsDq libcDq libcBs) =
      (ptsTo libc libcDq libcBs ∗
        ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (Pure.copyTlsTd align mem) .full (List.replicate 200 0#8) ∗
        ptsTo (Pure.copyTlsDtv totSize mem) .full (List.replicate 16 0#8)) := by
  change (ptsTo libc libcDq libcBs ∗
    (ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
      (ptsTo (Pure.copyTlsTd align mem) .full (List.replicate 200 0#8) ∗
        (ptsTo (Pure.copyTlsDtv totSize mem) .full (List.replicate 16 0#8) ∗ emp)))) = _
  rw [sepConj_emp]

private theorem copyTlsParamMem_final_entails (libc mainTlsAddr tdataVaddr mem : BitVec 64)
    (filesz modSize align modOff totSize : Nat)
    (mainTlsDq libcDq : Dfrac) (libcBs : List (BitVec 8)) (v1 v2 : Val) :
    let st0 := copyTlsParamMem0 libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
      mainTlsDq libcDq libcBs
    let st1 := st0.storeVal .w64 ⟨3, 8, 8⟩ v1
    let st2 := st1.storeVal .w64 ⟨3, 0, 8⟩ v2
    let st3 := st2.storeVal .w64 ⟨2, 192, 8⟩ (.int .w64 (Pure.copyTlsDtv totSize mem))
    Shallow.interp (L := arm64V4Arch.logic) st3 ⊢
      (ptsTo libc libcDq libcBs ∗
        ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (Pure.copyTlsTd align mem) .full (copyTlsTdBsParam totSize mem)) := by
  intro st0 st1 st2 st3
  have h0 : st3.bytes 0 = libcBs := rfl
  have h1 : st3.bytes 1 = mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff := rfl
  have h2 : st3.bytes 2 = copyTlsTdBsParam totSize mem := by
    change spliceBytes (List.replicate 200 0#8) 192 8 (leBytes64 (Pure.copyTlsDtv totSize mem)) =
      copyTlsTdBsParam totSize mem
    unfold spliceBytes copyTlsTdBsParam AtomSep.Pure.writeSlice
    rw [AtomSep.Pure.leBytes64_length]
  change (ptsTo libc libcDq (st3.bytes 0) ∗
    (ptsTo mainTlsAddr mainTlsDq (st3.bytes 1) ∗
      (ptsTo (Pure.copyTlsTd align mem) .full (st3.bytes 2) ∗
        (ptsTo (Pure.copyTlsDtv totSize mem) .full (st3.bytes 3) ∗ emp)))) ⊢ _
  rw [h0, h1, h2, sepConj_emp]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_left _ _))

public section

/-- Parameterized `copy_tlsAtom` contract over persistent `ctx` and `memcpySpec`, supporting any
    zeroed buffer of length `bufLen ≥ totSize` (`builtin_tls` or `mmap`) and any single `PT_TLS`
    module (`filesz`, `modSize`, power-of-2 `align ≥ 8`, `modOff`). -/
theorem copy_tls_param_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (mainTlsAddr tdataVaddr : BitVec 64)
    (filesz modSize align modOff totSize bufLen : Nat)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit
      (pl.callTarget copy_tlsAtom.id 0x74 (.sym "memcpy" false))
      ctx (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsParamSpec pl mainTlsAddr tdataVaddr filesz modSize align modOff totSize bufLen
        mainTlsDq tdataDq libcDq tdataBytes libcBs) := by
  let memcpyV4 : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args =>
        match args with
        | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
            ⌜(List.replicate filesz 0#8).length = n.toNat ∧
              tdataBytes.length = n.toNat ∧
              dst.toNat + n.toNat ≤ 2 ^ 64 ∧
              src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo dst .full (List.replicate filesz 0#8) ∗
            ptsTo src tdataDq tdataBytes
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 rv] =>
            ptsTo dst .full tdataBytes ∗
            ptsTo src tdataDq tdataBytes ∗
            ⌜rv = dst⌝
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then pl.symAddr "__libc" else 0#64
      calls := fun sym cc spec => sym = 1 ∧ cc = 1 ∧ spec = memcpyV4
      callsInd := fun _ _ _ => False }
  have hMemcpyFn : ∀ spec, envCtx.calls 1 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.callTarget copy_tlsAtom.id 0x74 (.sym "memcpy" false))
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec) := by
    intro spec ⟨_, _, hEq⟩
    subst hEq
    exact fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
      (sig := CallSig.c 3 1 0 .sysv) (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemcpy
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr copy_tlsAtom.id) ctx envCtx
      copyTls_cc 80 .sysv copyTls_l2 :=
    copyTls_lowerSound onExit (copyTlsMaskPl pl) ctx envCtx
      (Entails.trans hcode (copyTls_codeAtom_mask pl))
      (Entails.trans (affine_elim ctx) (copyTls_veneers_mask pl))
      (fun desc calleeCc sig spec hd hcc hsig hcall => by
        simp only [copyTls_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        have hccEq : calleeCc = cc3_1 := by
          dsimp only [copyTls_ccTable] at hcc
          have h1 : (List.find? (fun p => p.1 == 1) copyTls_ccEntries).map Prod.snd = some cc3_1 := by
            decide
          rw [h1] at hcc
          exact (Option.some.inj hcc).symm
        subst hccEq
        have hSigEq : sig = CallSig.c 3 1 0 .sysv := by
          rw [callConvToCallSig?_cc3_1] at hsig
          exact (Option.some.inj hsig).symm
        subst hSigEq
        exact ⟨rfl, by
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, copyTlsMaskPl]
            using hMemcpyFn spec hcall⟩)
      (fun desc hd => by
        simp only [copyTls_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        simp [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase, copyTlsMaskPl])
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 mem] =>
            ⌜mem.toNat + bufLen ≤ 2 ^ 64 ∧
              Pure.IsTlsAlign align ∧
              filesz ≤ modSize ∧
              200 + align + modOff + modSize + 16 ≤ totSize ∧
              totSize ≤ bufLen ∧
              totSize < 2 ^ 64 ∧
              mainTlsAddr ≠ 0#64 ∧
              tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
              tdataBytes.length = filesz ∧
              libcBs.length = libcAtom.size ∧
              AtomSep.Pure.readSlice libcBs 0x10 16 =
                leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) ∧
              AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 (BitVec.ofNat 64 align) ∧
              AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64⌝ ∗
            ptsTo mem .full (List.replicate bufLen 0#8) ∗
            ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__libc") libcDq libcBs
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 mem], [.int .w64 rv] =>
            let td := Pure.copyTlsTd align mem
            let tp := Pure.copyTlsTp align mem
            ⌜rv = td ∧
              td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
              tp = td + 0xc8#64 ∧
              tp.toNat % align = 0 ∧
              tp.toNat % 8 = 0 ∧
              tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
            ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
            ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__libc") libcDq libcBs
        | _, _ => ⌜False⌝ }
  have hAlloc : copyTls_l2.allocas = [] := by
    rw [copyTls_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  let libc := pl.symAddr "__libc"
  let userPre (mem : BitVec 64) : SepProp :=
    let tp := Pure.copyTlsTp align mem
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (List.replicate filesz 0#8) ∗
    ptsTo (tp + BitVec.ofNat 64 (modOff + filesz)) .full (List.replicate (modSize - filesz) 0#8) ∗
    ptsTo tdataVaddr tdataDq tdataBytes
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas
    (stSpec := shallowStateOfSep)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [] })
    (pre := fun args w =>
      ∃ mem : BitVec 64,
        args = [.int .w64 mem] ∧
        mem.toNat + bufLen ≤ 2 ^ 64 ∧
        Pure.IsTlsAlign align ∧
        filesz ≤ modSize ∧
        200 + align + modOff + modSize + 16 ≤ totSize ∧
        totSize ≤ bufLen ∧
        totSize < 2 ^ 64 ∧
        mainTlsAddr ≠ 0#64 ∧
        tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
        tdataBytes.length = filesz ∧
        libcBs.length = 104 ∧
        libc.toNat + 104 ≤ 2 ^ 64 ∧
        mainTlsAddr.toNat + 48 ≤ 2 ^ 64 ∧
        AtomSep.Pure.readSlice libcBs 0x10 16 =
          leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) ∧
        AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 (BitVec.ofNat 64 align) ∧
        AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64 ∧
        w = { mem := copyTlsParamMem0 libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
                mainTlsDq libcDq libcBs
              user := userPre mem })
    (exitPost := fun _ _ _ => False)
    (v4Spec := v4Spec)
    hAlloc (Nat.le_refl 80) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro args
    dsimp only [v4Spec]
    cases args with
    | nil => exact pure_elim False.elim
    | cons a rest =>
      cases a with
      | int w mem =>
        cases w with
        | w64 =>
          cases rest with
          | nil =>
            refine pure_sepConj_elim_left fun ⟨hmem_bound, halign, hfilesz_le, htot_ge, htot_le_buf,
                htot_lt, hmain_ne, htdata_bound, htdata_len, hlibc_len, hlibc16, hlibc32, hlibc40⟩ => ?_
            have hlibc_sz : libcBs.length = 104 := hlibc_len
            refine Entails.trans (Q := ptsTo libc libcDq libcBs ∗
                ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
                ptsTo mem .full (List.replicate bufLen 0#8) ∗
                ptsTo tdataVaddr tdataDq tdataBytes) (by dsimp only [libc]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap _ _ _)) ?_
            refine Entails.trans (Q := ⌜libc.toNat + libcBs.length ≤ 2 ^ 64⌝ ∗
                (ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
                  ptsTo libc libcDq libcBs ∗
                  ptsTo mem .full (List.replicate bufLen 0#8) ∗
                  ptsTo tdataVaddr tdataDq tdataBytes)) (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hNwLibc => ?_
            refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap _ _ _)) ?_
            refine Entails.trans (Q := ⌜mainTlsAddr.toNat +
                  (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff).length ≤ 2 ^ 64⌝ ∗
                (ptsTo mem .full (List.replicate bufLen 0#8) ∗
                  ptsTo libc libcDq libcBs ∗
                  ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
                  ptsTo tdataVaddr tdataDq tdataBytes)) (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hNwMain => ?_
            have hsplit := split_zero_buf_for_copyTls_param mem halign hfilesz_le htot_ge htot_le_buf
              htot_lt (by omega)
            dsimp only at hsplit
            rw [hsplit]
            let w0 : WorldState SepProp :=
              { mem := copyTlsParamMem0 libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
                  mainTlsDq libcDq libcBs
                user := userPre mem }
            refine Entails.trans ?_ (sepExists_intro _ w0)
            refine pure_sepConj_intro_left
              ⟨mem, rfl, hmem_bound, halign, hfilesz_le, htot_ge, htot_le_buf, htot_lt, hmain_ne,
                htdata_bound, htdata_len, hlibc_sz,
                by rw [← hlibc_sz]; exact hNwLibc,
                by rw [← mainTlsModuleBytesParam_length tdataVaddr filesz modSize align modOff]; exact hNwMain,
                hlibc16, hlibc32, hlibc40, rfl⟩ ?_
            rw [shallow_interpWorld_sep]
            dsimp only [w0, userPre]
            rw [copyTlsParamMem0_interp]
            sep_cancel
          | cons _ _ => exact pure_elim False.elim
        | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
  · intro args ab w0 ⟨mem, hargs, hmem_bound, halign, hfilesz_le, htot_ge, htot_le_buf, htot_lt,
        hmain_ne, htdata_bound, htdata_len, hlibc_sz, hNwLibc, hNwMain, hlibc16, hlibc32, hlibc40, hw0⟩
    subst hargs hw0
    have hlibc10 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 mainTlsAddr :=
      readSlice_split16_lo hlibc16
    have hlibc18 : AtomSep.Pure.readSlice libcBs 0x18 8 = leBytes64 (BitVec.ofNat 64 totSize) :=
      readSlice_split16_hi hlibc16
    have ⟨hpad_lt, htd_n, htp_n, htpOff_toNat, _, htls_le, hdtv_toNat, _, hdtv_le_buf⟩ :=
      Pure.copyTls_param_bounds halign hfilesz_le htot_ge htot_le_buf htot_lt hmem_bound
    have htd_bound : (Pure.copyTlsTd align mem).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 := by
      have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
      omega
    have htpOff_bound : (Pure.copyTlsTp align mem + BitVec.ofNat 64 modOff).toNat + filesz ≤ 2 ^ 64 := by
      omega
    have htpMod_bound : (Pure.copyTlsTp align mem).toNat + modOff + modSize ≤ 2 ^ 64 := by
      omega
    have hdtv_bound : (Pure.copyTlsDtv totSize mem).toNat + 16 ≤ 2 ^ 64 := by
      omega
    have htp_modAlign : (Pure.copyTlsTp align mem).toNat % align = 0 :=
      Pure.copyTlsTp_mod_align halign mem
    have htp_mod8 : (Pure.copyTlsTp align mem).toNat % 8 = 0 :=
      Pure.copyTlsTp_mod8 halign mem
    have hfilesz_toNat : (BitVec.ofNat 64 filesz).toNat = filesz := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let td := Pure.copyTlsTd align mem
    let tp := Pure.copyTlsTp align mem
    let dtv := Pure.copyTlsDtv totSize mem
    let st0 := copyTlsParamMem0 libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
      mainTlsDq libcDq libcBs
    have hWs0 : st0.WellSized :=
      copyTlsParamMem0_wellSized libc mainTlsAddr tdataVaddr mem filesz modSize align modOff totSize
        mainTlsDq libcDq libcBs hlibc_sz
    have hLoadLibc : ∀ (off : Nat) (v : BitVec 64),
        AtomSep.Pure.readSlice libcBs off 8 = leBytes64 v →
        st0.loadVal .w64 ⟨0, off, 8⟩ = .int .w64 v := fun off v hSlice => by
      change Val.decodeLE .w64 (AtomSep.Pure.readSlice libcBs off 8) = .int .w64 v
      rw [hSlice, val_decodeLE_w64]
    have hLibcSym : arm64V4Arch.symAddr envCtx 0 = libc := rfl
    intro bArgs w F ⟨hArgsEq, hWEq⟩ _
    subst hArgsEq hWEq
    dsimp only
    -- Block 0: load `__libc` fields (`tls_head`, `tls_size`, `tls_align`, `tls_cnt`), compute `td`, `tp`, `dtv`
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 0) (o := ⟨.immut libcDq, ⟨libc, 104⟩⟩) (off := 0x10)
      rfl hNwLibc hWs0
      (by simp only [hLibcSym, page_add_lo12]; rfl)
      (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadLibc 0x10 mainTlsAddr hlibc10]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 0) (o := ⟨.immut libcDq, ⟨libc, 104⟩⟩) (off := 0x18)
      rfl hNwLibc hWs0
      (by simp only [hLibcSym, page_add_lo12, BitVec.add_assoc]; rfl)
      (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadLibc 0x18 (BitVec.ofNat 64 totSize) hlibc18]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 0) (o := ⟨.immut libcDq, ⟨libc, 104⟩⟩) (off := 0x20)
      rfl hNwLibc hWs0
      (by simp only [hLibcSym, page_add_lo12]; rfl)
      (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadLibc 0x20 (BitVec.ofNat 64 align) hlibc32]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 0) (o := ⟨.immut libcDq, ⟨libc, 104⟩⟩) (off := 0x28)
      rfl hNwLibc hWs0
      (by simp only [hLibcSym, page_add_lo12]; rfl)
      (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadLibc 0x28 1#64 hlibc40]
    wp_erased_steps
    have hShl : (1#64 <<< 3 : BitVec 64) = 8#64 := rfl
    have hTdEq : mem + ((BitVec.ofNat 64 align - 1#64) &&& (0xffffffffffffff38#64 - mem)) = td := rfl
    have hTpEq : td + 0xc8#64 = tp := rfl
    have hDtvOff : (BitVec.ofNat 64 totSize - 8#64 - 8#64) = BitVec.ofNat 64 totSize - 16#64 := by
      have h := Pure.copyTls_dtv_off_param_eq totSize
      rw [hShl] at h
      exact h
    have hDtvEq : mem + (BitVec.ofNat 64 totSize - 16#64) = dtv := rfl
    simp only [BitVec.zero_or, hShl, hDtvOff, hTdEq, hTpEq, hDtvEq]
    -- Block 1 (iter 1): `mainTlsAddr ≠ 0` → branch to Block 2
    wp_erased_enter_l2
    wp_erased_steps
    wp_erased_split hMainZero
    · exact False.elim (hmain_ne (LawfulBEq.eq_of_beq hMainZero))
    -- Block 2: load `main_tls` fields, store `tp + modOff` into `dtv[1]`, call `memcpy`, load `next = 0`
    wp_erased_enter_l2
    wp_erased_pure
    have hLoadMain0 : ∀ (off : Nat) (v : BitVec 64),
        AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) off 8 =
          leBytes64 v →
        st0.loadVal .w64 ⟨1, off, 8⟩ = .int .w64 v := fun off v hSlice => by
      change Val.decodeLE .w64
        (AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) off 8) = _
      rw [hSlice, val_decodeLE_w64]
    refine wpOps_cons_load_world_off_erased
      (oid := 1) (o := ⟨.immut mainTlsDq, ⟨mainTlsAddr, 48⟩⟩) (off := 0x28)
      rfl hNwMain hWs0 rfl (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadMain0 0x28 (BitVec.ofNat 64 modOff) (readSlice_mainTlsParam_40 tdataVaddr filesz modSize align modOff)]
    wp_erased_pure
    refine wpOps_cons_store_world_off_erased
      (oid := 3) (o := ⟨.mut, ⟨dtv, 16⟩⟩) (off := 8)
      rfl rfl hdtv_bound hWs0 rfl (by dsimp only [MemW.bytes]; omega) ?_
    let st1 := st0.storeVal .w64 ⟨3, 8, 8⟩ (.int .w64 (tp + BitVec.ofNat 64 modOff))
    change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
      { mem := st1, user := userPre mem } ∗ F) ⊢ _
    have hWs1 : st1.WellSized :=
      wellSized_storeVal hWs0 rfl fun o ho => by
        simp only [st0, copyTlsParamMem0, memState4, memStateOfEntries, List.getElem?_map,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at ho
        subst ho; dsimp only; omega
    have hLoadMain1 : ∀ (off : Nat) (v : BitVec 64),
        AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) off 8 =
          leBytes64 v →
        st1.loadVal .w64 ⟨1, off, 8⟩ = .int .w64 v := fun off v hSlice => by
      change Val.decodeLE .w64
        (AtomSep.Pure.readSlice (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) off 8) = _
      rw [hSlice, val_decodeLE_w64]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 1) (o := ⟨.immut mainTlsDq, ⟨mainTlsAddr, 48⟩⟩) (off := 8)
      rfl hNwMain hWs1 rfl (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadMain1 8 tdataVaddr (readSlice_mainTlsParam_8 tdataVaddr filesz modSize align modOff)]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 1) (o := ⟨.immut mainTlsDq, ⟨mainTlsAddr, 48⟩⟩) (off := 16)
      rfl hNwMain hWs1
      (by simp only [envGet, Val.as64, BitVec.add_assoc]; rfl)
      (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadMain1 16 (BitVec.ofNat 64 filesz) (readSlice_mainTlsParam_16 tdataVaddr filesz modSize align modOff)]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased
      (oid := 1) (o := ⟨.immut mainTlsDq, ⟨mainTlsAddr, 48⟩⟩) (off := 0x28)
      rfl hNwMain hWs1 rfl (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadMain1 0x28 (BitVec.ofNat 64 modOff) (readSlice_mainTlsParam_40 tdataVaddr filesz modSize align modOff)]
    wp_erased_pure
    -- Call `memcpy(tp + modOff, tdataVaddr, filesz)` framing all 4 shallow origins untouched!
    let userPost : SepProp :=
      ptsTo (tp + BitVec.ofNat 64 modOff) .full tdataBytes ∗
      ptsTo (tp + BitVec.ofNat 64 (modOff + filesz)) .full (List.replicate (modSize - filesz) 0#8) ∗
      ptsTo tdataVaddr tdataDq tdataBytes
    refine wpOps_cons_call_world_sep_erased (spec := memcpyV4)
      (F' := Shallow.interp (L := arm64V4Arch.logic) st1 ∗
        ptsTo (tp + BitVec.ofNat 64 (modOff + filesz)) .full (List.replicate (modSize - filesz) 0#8) ∗ F)
      ⟨rfl, rfl, rfl⟩
      (by
        rw [shallow_interpWorld_sep]
        dsimp only [memcpyV4, WorldState.withMem, userPre, tp]
        refine Entails.trans
          (Q := (ptsTo (Pure.copyTlsTp align mem + BitVec.ofNat 64 modOff) .full (List.replicate filesz 0#8) ∗
              ptsTo tdataVaddr tdataDq tdataBytes) ∗
              (Shallow.interp (L := arm64V4Arch.logic) st1 ∗
                ptsTo (Pure.copyTlsTp align mem + BitVec.ofNat 64 (modOff + filesz)) .full
                  (List.replicate (modSize - filesz) 0#8) ∗ F))
          (by sep_perm) ?_
        exact sepConj_mono_left _
          (pure_sepConj_intro_left
            ⟨by rw [List.length_replicate, hfilesz_toNat],
             by rw [htdata_len, hfilesz_toNat],
             by rw [hfilesz_toNat]; exact htpOff_bound,
             by rw [hfilesz_toNat]; exact htdata_bound⟩ (Entails.refl _)))
      fun rets => ?_
    dsimp only [memcpyV4]
    cases rets with
    | nil => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | cons rv retsRest =>
      cases rv with
      | int rw rv64 =>
        cases rw with
        | w64 =>
          cases retsRest with
          | nil =>
            let w1 : WorldState SepProp := { mem := st1, user := userPost }
            refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w1 ∗ F)
              (by
                rw [shallow_interpWorld_sep]
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD_some, w1, userPost, tp]
                sep_cancel) ?_
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            refine wpOps_cons_load_world_off_erased
              (oid := 1) (o := ⟨.immut mainTlsDq, ⟨mainTlsAddr, 48⟩⟩) (off := 0)
              rfl hNwMain hWs1
              (by simp only [envGet, Val.as64, BitVec.add_zero]; rfl)
              (by dsimp only [MemW.bytes]; omega) ?_
            rw [hLoadMain1 0 0#64 (readSlice_mainTlsParam_0 tdataVaddr filesz modSize align modOff)]
            wp_erased_term
            -- Block 1 (iter 2): `next = 0#64` → branch to Block 3
            wp_erased_enter_l2
            wp_erased_steps
            wp_erased_split hNextZero
            · -- Block 3: load `tls_cnt = 1#64`, store `1#64` at `dtv[0]`, store `dtv` at `td + 0xc0`, return `td`
              wp_erased_enter_l2
              wp_erased_pure
              have hLoadLibc1 : st1.loadVal .w64 ⟨0, 0x28, 8⟩ = .int .w64 1#64 := by
                change Val.decodeLE .w64 (AtomSep.Pure.readSlice libcBs 0x28 8) = _
                rw [hlibc40, val_decodeLE_w64]
              refine wpOps_cons_load_world_off_erased
                (oid := 0) (o := ⟨.immut libcDq, ⟨libc, 104⟩⟩) (off := 0x28)
                rfl hNwLibc hWs1
                (by simp only [envGet, Val.as64, hLibcSym, page_add_lo12]; rfl)
                (by dsimp only [MemW.bytes]; omega) ?_
              rw [hLoadLibc1]
              wp_erased_pure
              refine wpOps_cons_store_world_off_erased
                (oid := 3) (o := ⟨.mut, ⟨dtv, 16⟩⟩) (off := 0)
                rfl rfl hdtv_bound hWs1
                (by simp only [envGet, Val.as64, BitVec.zero_or, BitVec.add_zero]; rfl)
                (by dsimp only [MemW.bytes]; omega) ?_
              let st2 := st1.storeVal .w64 ⟨3, 0, 8⟩ (.int .w64 1#64)
              change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
                { mem := st2, user := userPost } ∗ F) ⊢ _
              have hWs2 : st2.WellSized :=
                wellSized_storeVal hWs1 rfl fun o ho => by
                  simp only [st1, st0, MemState.storeVal, MemState.writeSlice, MemState.writeOrigin,
                    copyTlsParamMem0, memState4, memStateOfEntries, List.getElem?_map,
                    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
                    Option.some.injEq] at ho
                  subst ho; dsimp only; omega
              wp_erased_pure
              refine wpOps_cons_store_world_off_erased
                (oid := 2) (o := ⟨.mut, ⟨td, 200⟩⟩) (off := 192)
                rfl rfl htd_bound hWs2
                (by simp only [envGet, Val.as64, BitVec.zero_or]; rfl)
                (by dsimp only [MemW.bytes]; omega) ?_
              wp_erased_term
              dsimp only [v4Spec, Shallow.interpWorld, shallowStateOfSep, WorldState.withMem, w1, userPost]
              simp only [BitVec.zero_or]
              refine Entails.trans (sepConj_elim_left _ _) ?_
              refine Entails.trans
                (sepConj_mono_left _
                  (copyTlsParamMem_final_entails libc mainTlsAddr tdataVaddr mem filesz modSize align modOff
                    totSize mainTlsDq libcDq libcBs _ _)) ?_
              refine Entails.trans
                (Q := (ptsTo (tp + BitVec.ofNat 64 modOff) .full tdataBytes ∗
                    ptsTo (tp + BitVec.ofNat 64 (modOff + filesz)) .full (List.replicate (modSize - filesz) 0#8)) ∗
                  ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
                  ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
                  ptsTo tdataVaddr tdataDq tdataBytes ∗
                  ptsTo libc libcDq libcBs)
                (by dsimp only [td, tp, libc]; sep_perm) ?_
              rw [merge_tls_block_param tp tdataBytes htdata_len hfilesz_le (by omega)]
              refine pure_sepConj_intro_left ⟨rfl, htd_bound, rfl, htp_modAlign, htp_mod8, htpMod_bound⟩ ?_
              dsimp only [td, tp, libc]
              sep_perm
            · cases hNextZero
          | cons _ _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
        | _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

/-- Symbol-level parameterized `__copy_tls` contract (supports both `builtin_tls` and `mmap`
    buffers with arbitrary single-module `PT_TLS` sizes/alignment). -/
theorem copy_tls_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainTlsAddr tdataVaddr : BitVec 64)
    (filesz modSize align modOff totSize bufLen : Nat)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__copy_tls") ctx
      (copyTlsParamSpec pl mainTlsAddr tdataVaddr filesz modSize align modOff totSize bufLen
        mainTlsDq tdataDq libcDq tdataBytes libcBs) := by
  rw [hsym]
  apply copy_tls_param_ok_of_ctx onExit pl ctx mainTlsAddr tdataVaddr
    filesz modSize align modOff totSize bufLen mainTlsDq tdataDq libcDq tdataBytes libcBs hcode
  rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_memcpy]
  exact hmemcpy

/-- General `copy_tlsAtom` contract parameterized over persistent `ctx` and `memcpySpec`
    (backwards-compatible specialization to `filesz = 48`, `memsz = 80`, `align = 8`, `builtin_tls`). -/
theorem copy_tls_rust_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (mainTlsAddr tdataVaddr : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit
      (pl.callTarget copy_tlsAtom.id 0x74 (.sym "memcpy" false))
      ctx (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsRustSpec pl mainTlsAddr tdataVaddr mainTlsDq tdataDq libcDq tdataBytes libcBs) := by
  refine AbiCallOk.conseq (Nat.le_refl 80) (fun rb => ?_) (fun rb rb' => ?_)
    (copy_tls_param_ok_of_ctx onExit pl ctx mainTlsAddr tdataVaddr 48 80 8 16 0x140 Pure.builtinTlsBytes
      mainTlsDq tdataDq libcDq tdataBytes libcBs hcode hmemcpy)
  · dsimp only [copyTlsRustSpec, copyTlsParamSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ => ?_
    refine pure_sepConj_intro_left
      ⟨h0, Pure.isTlsAlign_8, by decide, by decide, by decide, by decide, h1, h2, h3, h4, h5, h6, h7⟩ ?_
    rw [mainTlsModuleBytesParam_rust_eq]
    exact Entails.refl _
  · dsimp only [copyTlsRustSpec, copyTlsParamSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, _, h4, _⟩ => ?_
    refine pure_sepConj_intro_left ⟨h0, h1, h2, h4⟩ ?_
    rw [Pure.copyTlsTd_8_eq, Pure.copyTlsTp_8_eq, copyTlsTdBsParam_rust_eq, mainTlsModuleBytesParam_rust_eq]
    exact Entails.refl _

@[fn_spec "__copy_tls"]
theorem copy_tls_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainTlsAddr tdataVaddr : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__copy_tls") ctx
      (copyTlsRustSpec pl mainTlsAddr tdataVaddr mainTlsDq tdataDq libcDq tdataBytes libcBs) := by
  rw [hsym]
  apply copy_tls_rust_ok_of_ctx onExit pl ctx mainTlsAddr tdataVaddr
    mainTlsDq tdataDq libcDq tdataBytes libcBs hcode
  rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_memcpy]
  exact hmemcpy

/-- Split a zeroed 8-byte `.tbss` slot at arbitrary `tp + tlsTidOff` (such as `0x58` or `0x258` for
    `std::thread::current::id::ID`) out of an initialized TLS module block
    `ptsTo (tp + modOff) .full (tdataBytes ++ List.replicate tbssLen 0#8)`, preserving the surrounding
    prefix and suffix slices. -/
theorem split_tls_tbss_u64_slot (tp : BitVec 64) {modOff filesz tbssLen : Nat}
    (tlsTidOff : BitVec 64) (tdataBytes : List (BitVec 8))
    (htdata_len : tdataBytes.length = filesz)
    (hlo : modOff + filesz ≤ tlsTidOff.toNat)
    (hhi : tlsTidOff.toNat + 8 ≤ modOff + filesz + tbssLen)
    (h64 : filesz + tbssLen ≤ 2 ^ 64) :
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate tbssLen 0#8) =
      (ptsTo (tp + BitVec.ofNat 64 modOff) .full
          (tdataBytes ++ List.replicate (tlsTidOff.toNat - (modOff + filesz)) 0#8) ∗
        ptsToU64 (tp + tlsTidOff) .full 0#64 ∗
        ptsTo (tp + tlsTidOff + 8#64) .full
          (List.replicate (modOff + filesz + tbssLen - (tlsTidOff.toNat + 8)) 0#8)) := by
  let preZeros := tlsTidOff.toNat - (modOff + filesz)
  let postZeros := modOff + filesz + tbssLen - (tlsTidOff.toNat + 8)
  have htbss : tbssLen = preZeros + (8 + postZeros) := by omega
  have h8zero : List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 := rfl
  have hpreLen : (tdataBytes ++ List.replicate preZeros 0#8).length = filesz + preZeros := by
    rw [List.length_append, htdata_len, List.length_replicate]
  have haddrMid : (tp + BitVec.ofNat 64 modOff) + BitVec.ofNat 64 (filesz + preZeros) = tp + tlsTidOff := by
    rw [BitVec.add_assoc, ofNat64_add,
      show modOff + (filesz + preZeros) = tlsTidOff.toNat by omega,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  conv => lhs; rw [htbss]
  rw [replicate_add_eq preZeros (8 + postZeros) 0#8, ← List.append_assoc,
    ptsTo_append (by rw [hpreLen, List.length_replicate]; omega), hpreLen, haddrMid]
  rw [ptsTo_replicate_split (base := tp + tlsTidOff) 8 postZeros 0#8 (by omega), h8zero]
  unfold ptsToU64
  rfl

/-- Affine projection extracting just `ptsToU64 (tp + tlsTidOff) .full 0#64` from an initialized
    TLS module block for any `.tbss` offset `tlsTidOff`. -/
theorem extract_tls_tbss_u64_slot (tp : BitVec 64) {modOff filesz tbssLen : Nat}
    (tlsTidOff : BitVec 64) (tdataBytes : List (BitVec 8))
    (htdata_len : tdataBytes.length = filesz)
    (hlo : modOff + filesz ≤ tlsTidOff.toNat)
    (hhi : tlsTidOff.toNat + 8 ≤ modOff + filesz + tbssLen)
    (h64 : filesz + tbssLen ≤ 2 ^ 64) :
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate tbssLen 0#8) ⊢
      ptsToU64 (tp + tlsTidOff) .full 0#64 := by
  rw [split_tls_tbss_u64_slot tp tlsTidOff tdataBytes htdata_len hlo hhi h64]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

end -- public section

end VerifiedLibraries.MuslRust
