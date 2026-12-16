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
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail
public import VerifiedLibraries.MuslRust.Proofs.V4.StaticInitTlsV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# Parameterized MuslRust `static_init_tls` Specs & Block 13–19 Setup (`StaticInitTlsParamTail`)

Defines the parameterized `__libc` TLS byte transformers (`staticInitTlsLibcSetupParam`,
`staticInitTlsLibcOutParam`), the three parameterized `AbiSpec`s (`staticInitTlsSmallParamSpec`,
`staticInitTlsMmapBoundedSpec`, `staticInitTlsMmapOomSpec`), and the V4 Block `13 → 14 → 15 → (19 | 16)`
setup proof `static_init_tls_setup_param_at_blk13` over `init_tls_setup_split_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open StaticInitTlsInternal

public section

/-- `struct __libc` byte image after parameterized `static_init_tls` writes
    `tls_head = mainTlsAddr` (`+0x10`), `tls_cnt = 1` (`+0x28`), and
    `(tls_size = totSize, tls_align = align)` (`+0x18..+0x28`). -/
def staticInitTlsLibcSetupParam (mainTlsAddr : BitVec 64) (totSize align : Nat)
    (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr))
      0x28 (leBytes64 1#64))
    0x18 (leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align))

/-- `struct __libc` byte image after parameterized `static_init_tls` + `__init_tp`
    (`can_do_threads = 1` at `+0x0`). -/
def staticInitTlsLibcOutParam (mainTlsAddr : BitVec 64) (totSize align : Nat)
    (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0 [1#8]

theorem staticInitTlsLibcOutParam_def (mainTlsAddr : BitVec 64) (totSize align : Nat)
    (libcBs : List (BitVec 8)) :
    staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs =
      AtomSep.Pure.writeSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0 [1#8] := by
  unfold staticInitTlsLibcOutParam
  rfl

theorem staticInitTlsLibcSetupParam_length (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcSetupParam
  have hcsz : libcAtom.size = 104 := rfl
  have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hlen, hcsz, AtomSep.Pure.leBytes64_length]; decide), hlen, hcsz]
  have h2 :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)) 0x28 (leBytes64 1#64)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  rw [AtomSep.Pure.writeSlice_length
    (by rw [h2, List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide), h2, hcsz]

theorem staticInitTlsLibcOutParam_length (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcOutParam
  have hs := staticInitTlsLibcSetupParam_length mainTlsAddr totSize align hlen
  have hcsz : libcAtom.size = 104 := rfl
  rw [AtomSep.Pure.writeSlice_length (by rw [hs, hcsz]; decide), hs]

/-- Fields `+0x02..+0x04` (`secure`, `need_locks`), `+0x08..+0x10` (`auxv`), and `+0x30..+0x38`
    (`page_size`) of `__libc` are preserved untouched across parameterized `static_init_tls`. -/
theorem staticInitTlsLibcOutParam_disjoint_slices (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs) 2 2 =
      AtomSep.Pure.readSlice libcBs 2 2 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs) 8 8 =
      AtomSep.Pure.readSlice libcBs 8 8 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOutParam mainTlsAddr totSize align libcBs) 0x30 8 =
      AtomSep.Pure.readSlice libcBs 0x30 8 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align))
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hs3 : s3.length = 104 := staticInitTlsLibcSetupParam_length mainTlsAddr totSize align hlen
  have hp16 : (leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align)).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  unfold staticInitTlsLibcOutParam staticInitTlsLibcSetupParam
  change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 2 2 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 8 8 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 0x30 8 = _
  refine ⟨?_, ?_, ?_⟩
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]

theorem staticInitTlsLibcSetupParam_slices (mainTlsAddr : BitVec 64) (totSize align : Nat)
    {libcBs : List (BitVec 8)} (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0x20 8 =
      leBytes64 (BitVec.ofNat 64 align) ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetupParam mainTlsAddr totSize align libcBs) 0x28 8 =
      leBytes64 1#64 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let p16 := leBytes64 (BitVec.ofNat 64 totSize) ++ leBytes64 (BitVec.ofNat 64 align)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hp16 : p16.length = 16 := by
    dsimp only [p16]; rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  have h_r18_16 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 16 = p16 := by
    simpa only [hp16] using AtomSep.Pure.readSlice_writeSlice_same (bs := s2) (off := 0x18) (patch := p16)
      (by rw [hs2, hp16]; decide)
  have h_r18_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 8 =
      leBytes64 (BitVec.ofNat 64 totSize) := by
    have ht : (AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 16).take 8 =
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 8 := by
      unfold AtomSep.Pure.readSlice; rw [List.take_take]; rfl
    rw [← ht, h_r18_16]; dsimp only [p16]
    exact List.take_left' (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 totSize))
  have h_r20_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x20 8 =
      leBytes64 (BitVec.ofNat 64 align) := by
    have hd : (AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 16).drop 8 =
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x20 8 := by
      unfold AtomSep.Pure.readSlice; rw [List.drop_take, List.drop_drop]
    rw [← hd, h_r18_16]; dsimp only [p16]
    exact List.drop_left' (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 totSize))
  have h_r10_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 8 =
      leBytes64 mainTlsAddr := by
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
        (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]
    simpa only [AtomSep.Pure.leBytes64_length] using
      AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x10) (patch := leBytes64 mainTlsAddr)
        (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide)
  have h_r28_8 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x28 8 = leBytes64 1#64 := by
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    simpa only [AtomSep.Pure.leBytes64_length] using
      AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 0x28) (patch := leBytes64 1#64)
        (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
  have h_r10_16 : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 (BitVec.ofNat 64 totSize) := by
    have hsp : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 16 =
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x10 8 ++
        AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s2 0x18 p16) 0x18 8 := by
      unfold AtomSep.Pure.readSlice
      rw [← List.take_append_drop 8 ((AtomSep.Pure.writeSlice s2 0x18 p16).drop 0x10 |>.take 16),
          List.take_take, List.drop_take, List.drop_drop]
      rfl
    rw [hsp, h_r10_8, h_r18_8]
  exact ⟨h_r10_16, h_r20_8, h_r28_8⟩

/-- AAPCS64 contract for parameterized `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`)
    on any small `PT_TLS` segment (`totSize ≤ 0x150 = 336`, using `builtin_tls`). -/
@[expose] def staticInitTlsSmallParamSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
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
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      totSize ≤ Pure.builtinTlsBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun rb _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let tp := Pure.copyTlsTp align (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % align = 0 ∧
      tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsSmallParamSpec

/-- AAPCS64 contract for large-`PT_TLS` `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`)
    on any `PT_TLS` segment with `totSize > 0x150 = 336`, taking musl's inline `SYS_mmap` slow path
    in bounded VA/RAM mode (consuming `physMem (Arm64.pageAlignUp totSize) ∗ vaSlotsAt vg 2`). -/
@[expose] def staticInitTlsMmapBoundedSpec (vg : VaGranularity) (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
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
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧
      pgLen ≤ vg.slotBytes ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    BssDataAtomInit main_tlsAtom pl ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp ∗
    physMem pgLen ∗
    vaSlotsAt vg 2
  post := fun rb _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    ∃ₛ mem : BitVec 64,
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
      anonRange mem pgLen ∗
      ptsTo rb.x0 auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo tdataVaddr tdataDq tdataBytes ∗
      (∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__libc") .full
        (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsMmapBoundedSpec

/-- AAPCS64 contract for large-`PT_TLS` `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`)
    in `.oomAllowed` mode: mints the needed `physMem` and `vaSlots 2` on the fly and preserves
    `oomAllowed ∗ vaSlots 1` untouched. -/
@[expose] def staticInitTlsMmapOomSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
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
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
      Pure.IsTlsAlign align ∧
      filesz ≤ memsz ∧
      memsz + 3 * align + 0x100 < 2 ^ 64 ∧
      Pure.builtinTlsBytes < totSize ∧
      pgLen ≤ 2 ^ 36 ∧
      tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
      tdataBytes.length = filesz ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    BssDataAtomInit main_tlsAtom pl ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp ∗
    oomAllowed ∗
    vaSlots 1
  post := fun rb _ =>
    let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
    let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
    let pgLen := Arm64.pageAlignUp totSize
    oomAllowed ∗
    vaSlots 1 ∗
    ∃ₛ mem : BitVec 64,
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
      anonRange mem pgLen ∗
      ptsTo rb.x0 auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo tdataVaddr tdataDq tdataBytes ∗
      (∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__libc") .full
        (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsMmapOomSpec

end -- public section

private theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem writeSlice_adj {bs b1 b2 : List (BitVec 8)} {off : Nat}
    (hbnd : off + b1.length + b2.length ≤ bs.length) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs off b1) (off + b1.length) b2 =
      AtomSep.Pure.writeSlice bs off (b1 ++ b2) := by
  unfold AtomSep.Pure.writeSlice
  have hEq : (bs.take off ++ b1).length = off + b1.length := by
    simp only [List.length_append, List.length_take]; omega
  have htake : (bs.take off ++ b1 ++ bs.drop (off + b1.length)).take (off + b1.length) =
      bs.take off ++ b1 :=
    List.take_left' hEq
  have hdrop : (bs.take off ++ b1 ++ bs.drop (off + b1.length)).drop (off + b1.length + b2.length) =
      bs.drop (off + (b1 ++ b2).length) := by
    rw [List.drop_append, hEq, List.drop_eq_nil_of_le (by rw [hEq]; omega), List.nil_append,
        List.drop_drop, List.length_append]
    congr 1; omega
  rw [htake, hdrop]
  simp only [List.append_assoc]

private theorem writeSlices_mainTlsParam_eq (tdataVaddr : BitVec 64)
    (filesz modSize align modOff : Nat) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 tdataVaddr))
            16 (leBytes64 (BitVec.ofNat 64 filesz)))
          32 (leBytes64 (BitVec.ofNat 64 align)))
        24 (leBytes64 (BitVec.ofNat 64 modSize)))
      40 (leBytes64 (BitVec.ofNat 64 modOff)) =
    mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff := by
  have hlen : ∀ (v : BitVec 64), (leBytes64 v).length = 8 := AtomSep.Pure.leBytes64_length
  let b0 := leBytes64 0#64
  let b1 := leBytes64 tdataVaddr
  let b2 := leBytes64 (BitVec.ofNat 64 filesz)
  let b3 := leBytes64 (BitVec.ofNat 64 modSize)
  let b4 := leBytes64 (BitVec.ofNat 64 align)
  let b5 := leBytes64 (BitVec.ofNat 64 modOff)
  have h1 : AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 b1 =
      b0 ++ b1 ++ List.replicate 32 0#8 := by
    unfold AtomSep.Pure.writeSlice; rw [hlen tdataVaddr]; rfl
  have h2 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ List.replicate 32 0#8) 16 b2 =
      b0 ++ b1 ++ b2 ++ List.replicate 24 0#8 := by
    unfold AtomSep.Pure.writeSlice
    have hL : (b0 ++ b1).length = 16 := by simp [b0, b1, hlen]
    rw [List.take_left' hL, List.drop_append, hL, hlen (BitVec.ofNat 64 filesz),
        List.drop_eq_nil_of_le (by rw [hL]; decide), List.nil_append]
    rfl
  have h3 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ List.replicate 24 0#8) 32 b4 =
      b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8 := by
    unfold AtomSep.Pure.writeSlice
    have hR : (List.replicate 24 (0#8 : BitVec 8)) = List.replicate 8 0#8 ++ List.replicate 16 0#8 := rfl
    have h32 : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8).length = 32 := by simp [b0, b1, b2, hlen]
    rw [hR, ← List.append_assoc (b0 ++ b1 ++ b2), List.take_left' h32,
        List.drop_append, h32, hlen (BitVec.ofNat 64 align),
        List.drop_eq_nil_of_le (by rw [h32]; decide), List.nil_append]
    rfl
  have h4 : AtomSep.Pure.writeSlice
      (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8) 24 b3 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ List.replicate 8 0#8 := by
    unfold AtomSep.Pure.writeSlice
    have hL : (b0 ++ b1 ++ b2).length = 24 := by simp [b0, b1, b2, hlen]
    have h32 : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8).length = 32 := by simp [b0, b1, b2, hlen]
    have hT : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8).take 24 =
        b0 ++ b1 ++ b2 := by
      have hAssoc : b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8 =
          (b0 ++ b1 ++ b2) ++ (List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8) := by
        simp only [List.append_assoc]
      rw [hAssoc, List.take_left' hL]
    have hD : (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8).drop (24 + b3.length) =
        b4 ++ List.replicate 8 0#8 := by
      rw [hlen (BitVec.ofNat 64 modSize)]
      have hAssoc : b0 ++ b1 ++ b2 ++ List.replicate 8 0#8 ++ b4 ++ List.replicate 8 0#8 =
          (b0 ++ b1 ++ b2 ++ List.replicate 8 0#8) ++ (b4 ++ List.replicate 8 0#8) := by
        simp only [List.append_assoc]
      rw [hAssoc, List.drop_left' h32]
    rw [hT, hD]
    simp only [List.append_assoc]
  have h5 : AtomSep.Pure.writeSlice
      (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ List.replicate 8 0#8) 40 b5 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
    unfold AtomSep.Pure.writeSlice
    have h40 : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 40 := by simp [b0, b1, b2, b3, b4, hlen]
    rw [List.take_left' h40, List.drop_append, h40, hlen (BitVec.ofNat 64 modOff),
        List.drop_eq_nil_of_le (by rw [h40]; decide), List.nil_append]
    simp
  rw [h1, h2, h3, h4, h5, mainTlsModuleBytesParam_def]

private theorem wellSized_storeVal_u64 {st : MemState} {oid off : Nat} {o : Origin} {v : Val}
    (hWs : st.WellSized) (hO : st.origins[oid]? = some (some o)) (hBnd : off + 8 ≤ o.ext.len) :
    (st.storeVal .w64 ⟨oid, off, 8⟩ v).WellSized :=
  wellSized_storeVal hWs rfl fun o' ho' => by
    rw [hO] at ho'
    injection ho' with hEq
    injection hEq with hEq'
    subst hEq'
    exact hBnd

public section

/-- Parameterized V4 WP proof of Blocks `13 → 14 → 15 → (19 | 16)` of `init_tls_setup_split_l2`
    for arbitrary `(filesz, memsz, align)` with `Pure.IsTlsAlign align`.
    - When `totSize ≤ 0x150`: enters Block `19` (`+0x188`) and discharges `post []`.
    - When `0x150 < totSize`: enters Block `16` (`+0x140`) and discharges `post [.int .w64 totSizeBV]`. -/
theorem static_init_tls_setup_param_at_blk13
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (libcBs : List (BitVec 8)) (R : SepProp)
    (post : List Val → SepProp)
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align)
    (halign : Pure.IsTlsAlign align)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hPost :
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
      let totSize := totSizeBV.toNat
      let retVals : List Val := if totSize ≤ Pure.builtinTlsBytes then [] else [.int .w64 totSizeBV]
      (ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
        R) ⊢ post retVals) :
    (ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 13
        [.int .w64 0#64, .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))] := by
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  refine Entails.trans
    (Q := (⌜(pl.atomAddr main_tlsAtomId).toNat + (List.replicate 48 0#8).length ≤ 2 ^ 64⌝ ∗
            ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8)) ∗
          (⌜(pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64⌝ ∗
            ptsTo (pl.symAddr "__libc") .full libcBs) ∗
          (ptsTo phdrAddr phdrDq phdrBytes ∗ R))
    (Entails.trans (by sep_perm)
      (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
        (sepConj_mono (shallow_ptsTo_noWrap _ _ _) (Entails.refl _)))) ?_
  refine Entails.trans
    (Q := ⌜(pl.atomAddr main_tlsAtomId).toNat + (List.replicate 48 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64⌝ ∗
          ((ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗ emp) ∗ R))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hMainNw0 => pure_sepConj_elim_left fun hLibcNw0 => ?_
  let oPhdr : Origin := ⟨.immut phdrDq, ⟨phdrAddr, phdrBytes.length⟩⟩
  let oMain : Origin := ⟨.mut, ⟨pl.atomAddr main_tlsAtomId, 48⟩⟩
  let oLibc : Origin := ⟨.mut, ⟨pl.symAddr "__libc", 104⟩⟩
  have hMainNw : oMain.ext.NoWrap := by
    dsimp only [oMain, Extent.NoWrap]; rw [List.length_replicate] at hMainNw0; exact hMainNw0
  have hLibcNw : oLibc.ext.NoWrap := by dsimp only [oLibc, Extent.NoWrap]; omega
  let st0 : MemState := memState3 oPhdr phdrBytes oMain (List.replicate 48 0#8) oLibc libcBs
  have hPhdrNw : oPhdr.ext.NoWrap := by dsimp only [oPhdr, Extent.NoWrap]; omega
  have hWs0 : st0.WellSized := by
    intro i o h
    match i with
    | 0 => simp [st0, memState3, memStateOfEntries] at h; subst h; rfl
    | 1 => simp [st0, memState3, memStateOfEntries] at h; subst h; exact List.length_replicate
    | 2 => simp [st0, memState3, memStateOfEntries] at h; subst h; exact hlibc_len'
    | _ + 3 => simp [st0, memState3, memStateOfEntries] at h
  have hA3 : arm64V4Arch.symAddr envCtx 3 = pl.atomAddr main_tlsAtomId := hMainTls
  have hA4 : arm64V4Arch.symAddr envCtx 4 = pl.symAddr "__libc" := hLibc
  change (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ R) ⊢ _
  have hTlsNe : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64 := by
    intro h0
    have hto := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hto
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  wp_erased_enter
  wp_erased_pure
  wp_erased_split hZero
  · exact False.elim (hTlsNe (beq_iff_eq.mp hZero))
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x10)
    rfl hPhdrNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdVaddr : st0.loadVal .w64 ⟨0, 56 * tlsIdx + 0x10, 8⟩ = .int .w64 tdataVaddr := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x10) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_vaddr, val_decodeLE_w64]
  rw [hLdVaddr]
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x20)
    rfl hPhdrNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdFilesz : st0.loadVal .w64 ⟨0, 56 * tlsIdx + 0x20, 8⟩ = .int .w64 (BitVec.ofNat 64 filesz) := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x20) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_filesz, val_decodeLE_w64]
  rw [hLdFilesz]
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 8)
    rfl rfl hMainNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st1 := st0.storeVal .w64 ⟨1, 8, 8⟩ (.int .w64 tdataVaddr)
  have hWs1 : st1.WellSized := wellSized_storeVal_u64 hWs0 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st1 ∗ R) ⊢ _
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 16)
    rfl rfl hMainNw hWs1
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add, BitVec.add_assoc]; rfl)
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st2 := st1.storeVal .w64 ⟨1, 16, 8⟩ (.int .w64 (BitVec.ofNat 64 filesz))
  have hWs2 : st2.WellSized := wellSized_storeVal_u64 hWs1 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st2 ∗ R) ⊢ _
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x30)
    rfl hPhdrNw hWs2
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdAlign : st2.loadVal .w64 ⟨0, 56 * tlsIdx + 0x30, 8⟩ = .int .w64 (BitVec.ofNat 64 align) := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x30) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_align, val_decodeLE_w64]
  rw [hLdAlign]
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x10)
    rfl rfl hLibcNw hWs2
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4, bv_page_lo12_add])
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st3 := st2.storeVal .w64 ⟨2, 0x10, 8⟩ (.int .w64 (pl.atomAddr main_tlsAtomId))
  have hWs3 : st3.WellSized := wellSized_storeVal_u64 hWs2 rfl (by dsimp only [oLibc]; omega)
  simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    hA3, bv_page_lo12_add]
  change (Shallow.interp (L := arm64V4Arch.logic) st3 ∗ R) ⊢ _
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 32)
    rfl rfl hMainNw hWs3
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st4 := st3.storeVal .w64 ⟨1, 32, 8⟩ (.int .w64 (BitVec.ofNat 64 align))
  have hWs4 : st4.WellSized := wellSized_storeVal_u64 hWs3 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st4 ∗ R) ⊢ _
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x28)
    rfl hPhdrNw hWs4
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdMemsz : st4.loadVal .w64 ⟨0, 56 * tlsIdx + 0x28, 8⟩ = .int .w64 (BitVec.ofNat 64 memsz) := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x28) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_memsz, val_decodeLE_w64]
  rw [hLdMemsz]
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x28)
    rfl rfl hLibcNw hWs4
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4])
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st5 := st4.storeVal .w64 ⟨2, 0x28, 8⟩ (.int .w64 1#64)
  have hWs5 : st5.WellSized := wellSized_storeVal_u64 hWs4 rfl (by dsimp only [oLibc]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st5 ∗ R) ⊢ _
  wp_erased_pure
  let modSizeBV : BitVec 64 := Pure.tlsModuleSize tdataVaddr memsz align
  let modOffBV : BitVec 64 := Pure.tlsModuleOffset tdataVaddr align
  have hModSizeEq :
      ((0#64 - (BitVec.ofNat 64 memsz + tdataVaddr)) &&& (BitVec.ofNat 64 align - 1#64)) +
        BitVec.ofNat 64 memsz = modSizeBV := rfl
  have hModOffEq :
      ((tdataVaddr - 0x10#64) &&& (BitVec.ofNat 64 align - 1#64)) + 0x10#64 = modOffBV := rfl
  rw [hModSizeEq, hModOffEq]
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 24)
    rfl rfl hMainNw hWs5
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st6 := st5.storeVal .w64 ⟨1, 24, 8⟩ (.int .w64 modSizeBV)
  have hWs6 : st6.WellSized := wellSized_storeVal_u64 hWs5 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st6 ∗ R) ⊢ _
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 40)
    rfl rfl hMainNw hWs6
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st7 := st6.storeVal .w64 ⟨1, 40, 8⟩ (.int .w64 modOffBV)
  have hWs7 : st7.WellSized := wellSized_storeVal_u64 hWs6 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st7 ∗ R) ⊢ _
  wp_erased_pure
  wp_erased_split hUle
  · exfalso
    have h8 : 8 ≤ align := halign.1
    have hlt : align < 2 ^ 64 := halign.2.1
    have hUleNat : (BitVec.ofNat 64 align).toNat ≤ (7#64 : BitVec 64).toNat :=
      BitVec.ule_iff_le.mp hUle
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hUleNat
    have h7 : (7#64 : BitVec 64).toNat = 7 := rfl
    omega
  wp_erased_enter
  wp_erased_pure
  let totSizeBV : BitVec 64 := Pure.tlsTotalSize tdataVaddr memsz align
  have hTotEq :
      ((modSizeBV + modOffBV) + (BitVec.ofNat 64 align + 0xdf#64)) &&& 0xfffffffffffffff8#64 =
        totSizeBV := rfl
  rw [hTotEq]
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x18)
    rfl rfl hLibcNw hWs7
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4, bv_page_lo12_add])
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st8 := st7.storeVal .w64 ⟨2, 0x18, 8⟩ (.int .w64 totSizeBV)
  have hWs8 : st8.WellSized := wellSized_storeVal_u64 hWs7 rfl (by dsimp only [oLibc]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st8 ∗ R) ⊢ _
  wp_erased_pure
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x20)
    rfl rfl hLibcNw hWs8
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4, bv_page_lo12_add, BitVec.add_assoc]; rfl)
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st9 := st8.storeVal .w64 ⟨2, 0x20, 8⟩ (.int .w64 (BitVec.ofNat 64 align))
  change (Shallow.interp (L := arm64V4Arch.logic) st9 ∗ R) ⊢ _
  wp_erased_pure
  have hSt9Ent :
      (Shallow.interp (L := arm64V4Arch.logic) st9 ∗ R) ⊢
        (ptsTo phdrAddr phdrDq phdrBytes ∗
         ptsTo (pl.atomAddr main_tlsAtomId) .full
           (mainTlsModuleBytesParam tdataVaddr filesz modSizeBV.toNat align modOffBV.toNat) ∗
         ptsTo (pl.symAddr "__libc") .full
           (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSizeBV.toNat align libcBs) ∗
         R) := by
    have hModSizeBV : BitVec.ofNat 64 modSizeBV.toNat = modSizeBV := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hModOffBV : BitVec.ofNat 64 modOffBV.toNat = modOffBV := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hTotSizeBV : BitVec.ofNat 64 totSizeBV.toNat = totSizeBV := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hSt9Interp :
        Shallow.interp (L := arm64V4Arch.logic) st9 =
          (ptsTo phdrAddr phdrDq phdrBytes ∗
           ptsTo (pl.atomAddr main_tlsAtomId) .full
             (AtomSep.Pure.writeSlice
               (AtomSep.Pure.writeSlice
                 (AtomSep.Pure.writeSlice
                   (AtomSep.Pure.writeSlice
                     (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 tdataVaddr))
                     16 (leBytes64 (BitVec.ofNat 64 filesz)))
                   32 (leBytes64 (BitVec.ofNat 64 align)))
                 24 (leBytes64 modSizeBV))
               40 (leBytes64 modOffBV)) ∗
           ptsTo (pl.symAddr "__libc") .full
             (AtomSep.Pure.writeSlice
               (AtomSep.Pure.writeSlice
                 (AtomSep.Pure.writeSlice
                   (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId)))
                   0x28 (leBytes64 1#64))
                 0x18 (leBytes64 totSizeBV))
               0x20 (leBytes64 (BitVec.ofNat 64 align))) ∗ emp) := rfl
    rw [hSt9Interp]
    conv => lhs; rw [← hModSizeBV, ← hModOffBV, ← hTotSizeBV, writeSlices_mainTlsParam_eq]
    have hLibcEq :
        AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice
              (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId)))
              0x28 (leBytes64 1#64))
            0x18 (leBytes64 (BitVec.ofNat 64 totSizeBV.toNat)))
          0x20 (leBytes64 (BitVec.ofNat 64 align)) =
        staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSizeBV.toNat align libcBs := by
      let l1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId))
      have hl1Len : l1.length = 104 := by
        dsimp only [l1]
        rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', AtomSep.Pure.leBytes64_length]; decide), hlibc_len']
      let l2 := AtomSep.Pure.writeSlice l1 0x28 (leBytes64 1#64)
      have hl2Len : l2.length = 104 := by
        dsimp only [l2]
        rw [AtomSep.Pure.writeSlice_length (by rw [hl1Len, AtomSep.Pure.leBytes64_length]; decide), hl1Len]
      have hAdj := writeSlice_adj (bs := l2) (off := 0x18)
        (b1 := leBytes64 (BitVec.ofNat 64 totSizeBV.toNat))
        (b2 := leBytes64 (BitVec.ofNat 64 align))
        (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length, hl2Len]; decide)
      rw [AtomSep.Pure.leBytes64_length] at hAdj
      exact hAdj
    rw [hLibcEq]
    sep_perm
  have hUleIff : totSizeBV.ule 0x150#64 = true ↔ totSizeBV.toNat ≤ Pure.builtinTlsBytes := by
    have h336 : (0x150#64 : BitVec 64).toNat = Pure.builtinTlsBytes := rfl
    rw [BitVec.ule_iff_le, BitVec.le_def, h336]
  wp_erased_split hFast
  · have hLe : totSizeBV.toNat ≤ Pure.builtinTlsBytes := hUleIff.mp hFast
    wp_erased_enter
    dsimp only [wpOps]
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    refine Entails.trans hSt9Ent ?_
    simp only [envGetList, List.map_nil]
    dsimp only [totSizeBV] at hLe
    simpa only [hLe, ↓reduceIte] using hPost
  · have hGt : ¬ (totSizeBV.toNat ≤ Pure.builtinTlsBytes) := by
      intro hLe
      have ht := hUleIff.mpr hLe
      rw [ht] at hFast; cases hFast
    wp_erased_enter
    dsimp only [wpOps]
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    refine Entails.trans hSt9Ent ?_
    simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
    dsimp only [totSizeBV] at hGt
    simpa only [hGt, ↓reduceIte] using hPost

end -- public section

end VerifiedLibraries.MuslRust
