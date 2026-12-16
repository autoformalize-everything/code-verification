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
public import VerifiedLibraries.MuslRust.Proofs.V4.StaticInitTlsV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# MuslRust `static_init_tls` Spec & V4 Setup Tail (`VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail`)

Defines `staticInitTlsLibcSetup`, `staticInitTlsLibcOut`, and `staticInitTlsRustSpec` (`stackNeed := 96`),
and proves the post-scan setup tail (Blocks `13 → 14 → 15 → 19`, `+0xb0 .. +0x188`) of
`init_tls_setup_l2` directly on ProofLib V4: populating `main_tls`, writing
`tls_head`/`tls_size`/`tls_align`/`tls_cnt` into `__libc`, and taking the static `builtin_tls`
(`0x140 ≤ 0x150`) fast path (`0` `mmap` syscalls).
-/

set_option autoImplicit false

public section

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

/-- `struct __libc` byte image after `static_init_tls` writes `tls_head = mainTlsAddr` (`+0x10`),
    `tls_cnt = 1` (`+0x28`), and `(tls_size = 0x140, tls_align = 8)` (`+0x18..0x28`). -/
def staticInitTlsLibcSetup (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr))
      0x28 (leBytes64 1#64))
    0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)

/-- `struct __libc` byte image after `static_init_tls` + `__init_tp` (`can_do_threads = 1` at `+0x0`). -/
def staticInitTlsLibcOut (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0 [1#8]

theorem staticInitTlsLibcOut_def (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) :
    staticInitTlsLibcOut mainTlsAddr libcBs =
      AtomSep.Pure.writeSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0 [1#8] := by
  rfl

theorem staticInitTlsLibcSetup_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcSetup mainTlsAddr libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcSetup
  have hcsz : libcAtom.size = 104 := rfl
  have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hlen, hcsz, AtomSep.Pure.leBytes64_length]; decide), hlen, hcsz]
  have h2 :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)) 0x28 (leBytes64 1#64)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  rw [AtomSep.Pure.writeSlice_length
    (by rw [h2, List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide), h2, hcsz]

theorem staticInitTlsLibcOut_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcOut mainTlsAddr libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcOut
  have hs := staticInitTlsLibcSetup_length mainTlsAddr hlen
  have hcsz : libcAtom.size = 104 := rfl
  rw [AtomSep.Pure.writeSlice_length (by rw [hs, hcsz]; decide), hs]

/-- Fields `+0x02..0x04` (`secure`, `need_locks`), `+0x08..0x10` (`auxv`), and `+0x30..0x38`
    (`page_size`) of `__libc` are preserved untouched across `static_init_tls`. -/
theorem staticInitTlsLibcOut_disjoint_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcOut mainTlsAddr libcBs) 2 2 =
      AtomSep.Pure.readSlice libcBs 2 2 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOut mainTlsAddr libcBs) 8 8 =
      AtomSep.Pure.readSlice libcBs 8 8 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOut mainTlsAddr libcBs) 0x30 8 =
      AtomSep.Pure.readSlice libcBs 0x30 8 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hs3 : s3.length = 104 := staticInitTlsLibcSetup_length mainTlsAddr hlen
  have hp16 : (leBytes64 0x140#64 ++ leBytes64 8#64).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  unfold staticInitTlsLibcOut staticInitTlsLibcSetup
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

/-- AAPCS64 contract for `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`) on a static
    `MuslRust` binary with unique `PT_TLS` header at `tlsIdx < phnum.toNat` (`filesz = 48`,
    `memsz = 80`, `align = 8`). -/
@[expose] def staticInitTlsRustSpec (pl : LinkPlacement)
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
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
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
    let tp := Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (staticInitTlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsRustSpec

/-! ## Shared Internal Helpers for `StaticInitTls` -/

namespace StaticInitTlsInternal

theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ofNat64_succ_sub_one (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [← ofNat64_add n 1]
  exact BitVec.add_sub_cancel _ _

theorem ofNat64_succ_ne_zero {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  change n + 1 = 0 at ht
  omega

theorem readSlice8_eq_leBytes64_word64 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 (word64OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm

theorem readSlice4_curPhdr_eq_leBytes32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 56 ≤ bs.length) :
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 56) 0 4 =
      leBytes32 (word32OfBytesLE bs off) := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, List.take_take, show min 4 56 = 4 from rfl]
  exact (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm

theorem readSlice8_curPhdr_eq_leBytes64 {bs : List (BitVec 8)} {off sub : Nat}
    (hsub : sub + 8 ≤ 56) (hbnd : off + 56 ≤ bs.length) :
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 56) sub 8 =
      leBytes64 (word64OfBytesLE bs (off + sub)) := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.drop_drop, List.take_take, show min 8 (56 - sub) = 8 by omega]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm

theorem recombine_phdr_slice (phdrAddr : BitVec 64) (phdrDq : Dfrac)
    (phdrBytes : List (BitVec 8)) (off : Nat)
    (hbnd : off + 56 ≤ phdrBytes.length)
    (hlen64 : phdrBytes.length ≤ 2 ^ 64) :
    (ptsTo phdrAddr phdrDq (phdrBytes.take off) ∗
      ptsTo (phdrAddr + BitVec.ofNat 64 off) phdrDq (AtomSep.Pure.readSlice phdrBytes off 56) ∗
      ptsTo (phdrAddr + BitVec.ofNat 64 (off + 56)) phdrDq (phdrBytes.drop (off + 56))) =
      ptsTo phdrAddr phdrDq phdrBytes :=
  (ptsTo_split_slice hbnd hlen64).symm

theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  change BitVec.setWidth 32 (BitVec.setWidth 64 w) = w
  rw [BitVec.setWidth_setWidth_of_le w (by decide), BitVec.setWidth_eq]

theorem pack_stacksize_out (pl : LinkPlacement) (bs : List (BitVec 8))
    (hlen : bs.length = default_stacksizeAtom.size) :
    ptsTo (pl.symAddr "__default_stacksize") .full bs ⊢
      ∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut := by
  refine Entails.trans ?_
    (sepExists_intro
      (fun stackSzOut =>
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
      bs)
  sep_frame

private theorem size_pad_sub_zero {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (0#64 - (0x50#64 + tdataVaddr)) &&& 7#64 = 0#64 := by
  rw [BitVec.zero_sub]
  exact Pure.staticInitTls_size_pad_zero halign

private theorem offset_mask_zero_7 {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (tdataVaddr - 0x10#64) &&& 7#64 = 0#64 :=
  Pure.staticInitTls_offset_mask_zero halign

private theorem take_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private theorem drop_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), ← h, List.drop_length, List.nil_append]

private theorem writeSlice_adj {bs b1 b2 : List (BitVec 8)} {off : Nat}
    (hb : off + b1.length + b2.length ≤ bs.length) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs off b1) (off + b1.length) b2 =
      AtomSep.Pure.writeSlice bs off (b1 ++ b2) := by
  unfold AtomSep.Pure.writeSlice
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hPrefLen : (bs.take off ++ b1).length = off + b1.length := by
    rw [List.length_append, hTakeLen]
  rw [show bs.take off ++ b1 ++ bs.drop (off + b1.length) =
        (bs.take off ++ b1) ++ bs.drop (off + b1.length) from rfl,
      take_append_exact hPrefLen,
      List.drop_append,
      List.drop_eq_nil_of_le (by omega),
      List.nil_append,
      show off + b1.length + b2.length - (bs.take off ++ b1).length = b2.length by omega,
      List.drop_drop,
      List.length_append,
      Nat.add_assoc]
  simp only [List.append_assoc]

private theorem writeSlices_six_words {b0 b1 b2 b3 b4 b5 : List (BitVec 8)}
    (h0 : b0.length = 8) (h1 : b1.length = 8) (h2 : b2.length = 8)
    (h3 : b3.length = 8) (h4 : b4.length = 8) (h5 : b5.length = 8) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0) 8 (b1 ++ b2))
          32 b4)
        24 b3)
      40 b5 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
  have hs1 :
      AtomSep.Pure.writeSlice (b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0) 8 (b1 ++ b2) =
        b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0 = b0 ++ (b0 ++ b0 ++ b0 ++ b0 ++ b0) by simp [List.append_assoc],
        take_append_exact h0,
        show b0 ++ (b0 ++ b0 ++ b0 ++ b0 ++ b0) = (b0 ++ b0 ++ b0) ++ (b0 ++ b0 ++ b0) by simp [List.append_assoc],
        show 8 + (b1 ++ b2).length = 24 by simp [h1, h2],
        drop_append_exact (by simp [h0] : (b0 ++ b0 ++ b0).length = 24)]
    simp only [List.append_assoc]
  have hs2 :
      AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0) 32 b4 =
        b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0 = (b0 ++ b1 ++ b2 ++ b0) ++ (b0 ++ b0) by simp [List.append_assoc],
        take_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0).length = 32),
        show (b0 ++ b1 ++ b2 ++ b0) ++ (b0 ++ b0) = (b0 ++ b1 ++ b2 ++ b0 ++ b0) ++ b0 by simp [List.append_assoc],
        show 32 + b4.length = 40 by simp [h4],
        drop_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0 ++ b0).length = 40)]
  have hs3 :
      AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0) 24 b3 =
        b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 = (b0 ++ b1 ++ b2) ++ (b0 ++ b4 ++ b0) by simp [List.append_assoc],
        take_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2).length = 24),
        show (b0 ++ b1 ++ b2) ++ (b0 ++ b4 ++ b0) = (b0 ++ b1 ++ b2 ++ b0) ++ (b4 ++ b0) by simp [List.append_assoc],
        show 24 + b3.length = 32 by simp [h3],
        drop_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0).length = 32)]
    simp only [List.append_assoc]
  have hs4 :
      AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b0) 40 b5 =
        b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
    unfold AtomSep.Pure.writeSlice
    rw [take_append_exact (by simp [h0, h1, h2, h3, h4] : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 40),
        show 40 + b5.length = 48 by simp [h5],
        List.drop_eq_nil_of_le (by simp [h0, h1, h2, h3, h4]),
        List.append_nil]
  rw [hs1, hs2, hs3, hs4]

private theorem writeSlices_mainTls_eq (tdataVaddr : BitVec 64) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 tdataVaddr))
            16 (leBytes64 0x30#64))
          32 (leBytes64 8#64))
        24 (leBytes64 0x50#64))
      40 (leBytes64 0x10#64) =
      mainTlsModuleBytes tdataVaddr := by
  have hAdj := writeSlice_adj (bs := List.replicate 48 0#8) (off := 8)
    (b1 := leBytes64 tdataVaddr) (b2 := leBytes64 0x30#64)
    (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)
  rw [AtomSep.Pure.leBytes64_length] at hAdj
  rw [hAdj]
  have hrep48 :
      List.replicate 48 0#8 =
        leBytes64 0#64 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
          leBytes64 0#64 ++ leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [hrep48, mainTlsModuleBytes_def]
  exact writeSlices_six_words
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)

theorem staticInitTlsLibcSetup_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0x20 8 = leBytes64 8#64 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0x28 8 = leBytes64 1#64 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hp16 : (leBytes64 0x140#64 ++ leBytes64 8#64).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  have hsplit16 : AtomSep.Pure.readSlice s3 0x10 16 =
      AtomSep.Pure.readSlice s3 0x10 8 ++ AtomSep.Pure.readSlice s3 0x18 8 := by
    unfold AtomSep.Pure.readSlice
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr10 : AtomSep.Pure.readSlice s3 0x10 8 = leBytes64 mainTlsAddr := by
    dsimp only [s3]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x10)
      (patch := leBytes64 mainTlsAddr) (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hsame
    exact hsame
  have hr18_16 : AtomSep.Pure.readSlice s3 0x18 16 = leBytes64 0x140#64 ++ leBytes64 8#64 := by
    dsimp only [s3]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := s2) (off := 0x18)
      (patch := leBytes64 0x140#64 ++ leBytes64 8#64) (by rw [hs2, hp16]; decide)
    rw [hp16] at hsame
    exact hsame
  have hr18_split : AtomSep.Pure.readSlice s3 0x18 16 =
      AtomSep.Pure.readSlice s3 0x18 8 ++ AtomSep.Pure.readSlice s3 0x20 8 := by
    unfold AtomSep.Pure.readSlice
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr18 : AtomSep.Pure.readSlice s3 0x18 8 = leBytes64 0x140#64 := by
    have ht := congrArg (List.take 8) hr18_16
    rw [hr18_split, take_append_exact (by
      unfold AtomSep.Pure.readSlice
      exact List.length_take_of_le (by rw [List.length_drop, show s3.length = 104 from
        staticInitTlsLibcSetup_length mainTlsAddr hlen]; decide)),
      take_append_exact (AtomSep.Pure.leBytes64_length _)] at ht
    exact ht
  have hr20 : AtomSep.Pure.readSlice s3 0x20 8 = leBytes64 8#64 := by
    have hd := congrArg (List.drop 8) hr18_16
    rw [hr18_split, drop_append_exact (by
      unfold AtomSep.Pure.readSlice
      exact List.length_take_of_le (by rw [List.length_drop, show s3.length = 104 from
        staticInitTlsLibcSetup_length mainTlsAddr hlen]; decide)),
      drop_append_exact (AtomSep.Pure.leBytes64_length _)] at hd
    exact hd
  have hr28 : AtomSep.Pure.readSlice s3 0x28 8 = leBytes64 1#64 := by
    dsimp only [s3]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 0x28)
      (patch := leBytes64 1#64) (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hsame
    exact hsame
  change AtomSep.Pure.readSlice s3 0x10 16 = _ ∧
    AtomSep.Pure.readSlice s3 0x20 8 = _ ∧
    AtomSep.Pure.readSlice s3 0x28 8 = _
  rw [hsplit16, hr10, hr18]
  exact ⟨rfl, hr20, hr28⟩

abbrev StaticTlsFramePreserved (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb.x29 } rb

theorem framePreserved_of_mk {rb0 rb : MachineRegs}
    (hcs : StaticTlsFramePreserved rb0 rb)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x29 x30 : BitVec 64}
    {pstate : PState} {fpsr : BitVec 32} :
    StaticTlsFramePreserved rb0
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        rb.x19 rb.x20 rb.x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 x29
        x30 rb.sp pstate fpsr
        (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5
          rb.simd.v6 rb.simd.v7 rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12
          rb.simd.v13 rb.simd.v14 rb.simd.v15 rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19
          rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23 rb.simd.v24 rb.simd.v25 rb.simd.v26
          rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)) :=
  ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq, hcs.x25_eq,
   hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, rfl, hcs.sp_eq,
   hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩

theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := h

theorem with_cur_regs_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (h : let r := rb; let b := bs; Reaches onExit pc (ctx ∗ regsOwn r ∗ ptsTo addr dq b ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ rest) post := h

/-! ## V4 Slice-Store Helpers (`w32` / `w64`) -/

/-- V4 `wpOps` store of a `w32` into a slice of a `ptsTo base .full bs` buffer. -/
theorem wpOps_store_u32_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 32} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hVal : envGet env valVar = .int .w32 v)
    (hBnd : idx + 4 ≤ bs.length) (hLen64 : bs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bs idx (Arm64.leBytes32 v)) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  have _ := hLen64
  refine wpOps_store_slice_erased (A := arm64V4Arch) hAddr hBnd ?_
  rw [hVal, val_encodeLE_w32]
  unfold AtomSep.Pure.writeSlice at hCont
  rw [AtomSep.Pure.leBytes32_length] at hCont
  exact hCont

/-- V4 `wpOps` store of a `w64` into a slice of a `ptsTo base .full bs` buffer. -/
theorem wpOps_store_u64_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hVal : envGet env valVar = .int .w64 v)
    (hBnd : idx + 8 ≤ bs.length) (hLen64 : bs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bs idx (Arm64.leBytes64 v)) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  have _ := hLen64
  refine wpOps_store_slice_erased (A := arm64V4Arch) hAddr hBnd ?_
  rw [hVal, val_encodeLE_w64]
  unfold AtomSep.Pure.writeSlice at hCont
  rw [AtomSep.Pure.leBytes64_length] at hCont
  exact hCont

/-! ## V4 Setup Tail (`Blocks 13 → 14 → 15 → 19`, `+0xb0 .. +0x188`) -/

private theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem wellSized_storeVal_u64 {st : MemState} {oid off : Nat} {o : Origin} {v : Val}
    (hWs : st.WellSized) (hO : st.origins[oid]? = some (some o)) (hBnd : off + 8 ≤ o.ext.len) :
    (st.storeVal .w64 ⟨oid, off, 8⟩ v).WellSized :=
  wellSized_storeVal hWs rfl fun o' ho' => by
    rw [hO] at ho'
    injection ho' with hEq
    injection hEq with hEq'
    subst hEq'
    exact hBnd

/-- V4 WP proof for Blocks `13 → 14 → 15 → 19` of `init_tls_setup_l2` (`+0xb0 .. +0x188`):
    populates `main_tls` with `mainTlsModuleBytes tdataVaddr`, writes `staticInitTlsLibcSetup`
    into `__libc`, checks `0x140 ≤ 0x150`, and returns cleanly at Block `19`. -/
theorem static_init_tls_setup_at_blk13
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (libcBs : List (BitVec 8)) (R : SepProp)
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (hlibc_len : libcBs.length = libcAtom.size) :
    let post : List Val → SepProp := fun _ =>
      |==> (ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr) ∗
            ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) ∗
            R)
    (ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab post (fun _ => ⌜False⌝) onExit 13
        [.int .w64 0#64, .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))] := by
  intro post
  have htls_ne_zero : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64 := by
    intro hz
    have hsum : (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx)).toNat = phdrAddr.toNat + 56 * tlsIdx := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hz] at hsum
    change 0 = phdrAddr.toNat + 56 * tlsIdx at hsum
    omega
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hA3 : arm64V4Arch.symAddr envCtx 3 = pl.atomAddr main_tlsAtomId := hMainTls
  have hA4 : arm64V4Arch.symAddr envCtx 4 = pl.symAddr "__libc" := hLibc
  -- Extract `NoWrap` for `main_tls` and `__libc` and pack `(phdr, main_tls, __libc)` into a 3-origin `MemState`.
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
  have hPhdrNw : oPhdr.ext.NoWrap := by dsimp only [oPhdr, Extent.NoWrap]; omega
  have hMainNw : oMain.ext.NoWrap := by
    dsimp only [oMain, Extent.NoWrap]
    rw [List.length_replicate] at hMainNw0; exact hMainNw0
  have hLibcNw : oLibc.ext.NoWrap := by
    dsimp only [oLibc, Extent.NoWrap]; omega
  let st0 : MemState := memState3 oPhdr phdrBytes oMain (List.replicate 48 0#8) oLibc libcBs
  have hWs0 : st0.WellSized := by
    intro i o h
    match i with
    | 0 => simp [st0, memState3, memStateOfEntries] at h; subst h; rfl
    | 1 => simp [st0, memState3, memStateOfEntries] at h; subst h; rfl
    | 2 => simp [st0, memState3, memStateOfEntries] at h; subst h; exact hlibc_len'
    | _ + 3 => simp [st0, memState3, memStateOfEntries] at h
  change (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ R) ⊢ _
  -- Block 13 (`+0xb0`): `adrp x2, main_tls; cbz x6, +0x160`
  wp_erased_enter
  wp_erased_pure
  wp_erased_split hZero
  · exact False.elim (htls_ne_zero (beq_iff_eq.mp hZero))
  -- Block 14 (`+0xb8`): load `p_vaddr`/`p_filesz`/`p_align`/`p_memsz`, store `main_tls` & `__libc`
  wp_erased_enter
  wp_erased_pure
  -- Load `p_vaddr` at `tlsPhdr + 0x10` (origin 0)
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
  -- Load `p_filesz` (`0x30`) at `tlsPhdr + 0x20` (origin 0)
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x20)
    rfl hPhdrNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdFilesz : st0.loadVal .w64 ⟨0, 56 * tlsIdx + 0x20, 8⟩ = .int .w64 0x30#64 := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x20) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_filesz, val_decodeLE_w64]
  rw [hLdFilesz]
  wp_erased_pure
  -- Store `tdataVaddr` at `main_tls + 8` (origin 1)
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 8)
    rfl rfl hMainNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st1 := st0.storeVal .w64 ⟨1, 8, 8⟩ (.int .w64 tdataVaddr)
  have hWs1 : st1.WellSized := wellSized_storeVal_u64 hWs0 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st1 ∗ R) ⊢ _
  wp_erased_pure
  -- Store `0x30` at `main_tls + 16` (origin 1)
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 16)
    rfl rfl hMainNw hWs1
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add, BitVec.add_assoc]; rfl)
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st2 := st1.storeVal .w64 ⟨1, 16, 8⟩ (.int .w64 0x30#64)
  have hWs2 : st2.WellSized := wellSized_storeVal_u64 hWs1 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st2 ∗ R) ⊢ _
  wp_erased_pure
  -- Load `p_align` (`8`) at `tlsPhdr + 0x30` (origin 0)
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x30)
    rfl hPhdrNw hWs2
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdAlign : st2.loadVal .w64 ⟨0, 56 * tlsIdx + 0x30, 8⟩ = .int .w64 8#64 := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x30) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_align, val_decodeLE_w64]
  rw [hLdAlign]
  wp_erased_pure
  -- Store `main_tls` at `__libc + 0x10` (origin 2)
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
  -- Store `8` at `main_tls + 32` (origin 1)
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 32)
    rfl rfl hMainNw hWs3
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st4 := st3.storeVal .w64 ⟨1, 32, 8⟩ (.int .w64 8#64)
  have hWs4 : st4.WellSized := wellSized_storeVal_u64 hWs3 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st4 ∗ R) ⊢ _
  wp_erased_pure
  -- Load `p_memsz` (`0x50`) at `tlsPhdr + 0x28` (origin 0)
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPhdr) (off := 56 * tlsIdx + 0x28)
    rfl hPhdrNw hWs4
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
      BitVec.add_assoc, ofNat64_add])
    (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
  have hLdMemsz : st4.loadVal .w64 ⟨0, 56 * tlsIdx + 0x28, 8⟩ = .int .w64 0x50#64 := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx + 0x28) 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), htls_memsz, val_decodeLE_w64]
  rw [hLdMemsz]
  wp_erased_pure
  -- Store `1` at `__libc + 0x28` (origin 2)
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x28)
    rfl rfl hLibcNw hWs4
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4])
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st5 := st4.storeVal .w64 ⟨2, 0x28, 8⟩ (.int .w64 1#64)
  have hWs5 : st5.WellSized := wellSized_storeVal_u64 hWs4 rfl (by dsimp only [oLibc]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st5 ∗ R) ⊢ _
  wp_erased_pure
  have hPad0' : ((0#64 - (0x50#64 + tdataVaddr)) &&& (8#64 - 1#64)) = 0#64 := by
    simpa [BitVec.zero_sub] using Pure.staticInitTls_size_pad_zero htdata_align
  have hOff0' : ((tdataVaddr - 0x10#64) &&& (8#64 - 1#64)) = 0#64 := by
    simpa using offset_mask_zero_7 htdata_align
  simp only [hPad0', hOff0', BitVec.zero_add]
  -- Store `0x50` at `main_tls + 24` (origin 1)
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 24)
    rfl rfl hMainNw hWs5
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st6 := st5.storeVal .w64 ⟨1, 24, 8⟩ (.int .w64 0x50#64)
  have hWs6 : st6.WellSized := wellSized_storeVal_u64 hWs5 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st6 ∗ R) ⊢ _
  wp_erased_pure
  -- Store `0x10` at `main_tls + 40` (origin 1)
  refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oMain) (off := 40)
    rfl rfl hMainNw hWs6
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oMain,
      hA3, bv_page_lo12_add])
    (by dsimp only [oMain, MemW.bytes]; omega) ?_
  let st7 := st6.storeVal .w64 ⟨1, 40, 8⟩ (.int .w64 0x10#64)
  have hWs7 : st7.WellSized := wellSized_storeVal_u64 hWs6 rfl (by dsimp only [oMain]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st7 ∗ R) ⊢ _
  wp_erased_pure
  -- `cmp .ule 8 7` (`false`) → Block 15
  wp_erased_split hUle
  · exfalso; exact absurd hUle (by decide)
  -- Block 15 (`+0x120`): compute `tls_size = 0x140`, store `(0x140, 8)` at `__libc + 0x18`, check `≤ 0x150`
  wp_erased_enter
  wp_erased_pure
  -- Store `0x140` at `__libc + 0x18` (origin 2)
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x18)
    rfl rfl hLibcNw hWs7
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4, bv_page_lo12_add])
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st8 := st7.storeVal .w64 ⟨2, 0x18, 8⟩ (.int .w64 0x140#64)
  have hWs8 : st8.WellSized := wellSized_storeVal_u64 hWs7 rfl (by dsimp only [oLibc]; omega)
  change (Shallow.interp (L := arm64V4Arch.logic) st8 ∗ R) ⊢ _
  wp_erased_pure
  -- Store `8` at `__libc + 0x20` (origin 2)
  refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oLibc) (off := 0x20)
    rfl rfl hLibcNw hWs8
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
      hA4, bv_page_lo12_add, BitVec.add_assoc]; rfl)
    (by dsimp only [oLibc, MemW.bytes]; omega) ?_
  let st9 := st8.storeVal .w64 ⟨2, 0x20, 8⟩ (.int .w64 8#64)
  change (Shallow.interp (L := arm64V4Arch.logic) st9 ∗ R) ⊢ _
  wp_erased_pure
  -- `0x140 ≤ 0x150` (`true`) → Block 19
  wp_erased_split hFast
  rotate_left
  · exfalso; exact absurd hFast (by decide)
  -- Block 19 (`+0x188`): exit to `init_tls_tail_reaches_v4`
  wp_erased_enter
  dsimp only [wpOps]
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  refine Entails.trans ?_ (bupd_intro _)
  have hSt9Interp :
      Shallow.interp (L := arm64V4Arch.logic) st9 =
        (ptsTo phdrAddr phdrDq phdrBytes ∗
         ptsTo (pl.atomAddr main_tlsAtomId) .full
           (AtomSep.Pure.writeSlice
             (AtomSep.Pure.writeSlice
               (AtomSep.Pure.writeSlice
                 (AtomSep.Pure.writeSlice
                   (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 tdataVaddr))
                   16 (leBytes64 0x30#64))
                 32 (leBytes64 8#64))
               24 (leBytes64 0x50#64))
             40 (leBytes64 0x10#64)) ∗
         ptsTo (pl.symAddr "__libc") .full
           (AtomSep.Pure.writeSlice
             (AtomSep.Pure.writeSlice
               (AtomSep.Pure.writeSlice
                 (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId)))
                 0x28 (leBytes64 1#64))
               0x18 (leBytes64 0x140#64))
             0x20 (leBytes64 8#64)) ∗ emp) := rfl
  rw [hSt9Interp, writeSlices_mainTls_eq tdataVaddr]
  have hLibcEq :
      AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId)))
            0x28 (leBytes64 1#64))
          0x18 (leBytes64 0x140#64))
        0x20 (leBytes64 8#64) =
      staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs := by
    let l1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId))
    have hl1Len : l1.length = 104 := by
      dsimp only [l1]
      rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', AtomSep.Pure.leBytes64_length]; decide), hlibc_len']
    let l2 := AtomSep.Pure.writeSlice l1 0x28 (leBytes64 1#64)
    have hl2Len : l2.length = 104 := by
      dsimp only [l2]
      rw [AtomSep.Pure.writeSlice_length (by rw [hl1Len, AtomSep.Pure.leBytes64_length]; decide), hl1Len]
    have hAdj := writeSlice_adj (bs := l2) (off := 0x18)
      (b1 := leBytes64 0x140#64) (b2 := leBytes64 8#64)
      (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length, hl2Len]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hAdj
    exact hAdj
  rw [hLibcEq]
  change _ ⊢ ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.atomAddr main_tlsAtomId) .full (mainTlsModuleBytes tdataVaddr) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) ∗ R
  sep_perm

end StaticInitTlsInternal

end VerifiedLibraries.MuslRust

end
