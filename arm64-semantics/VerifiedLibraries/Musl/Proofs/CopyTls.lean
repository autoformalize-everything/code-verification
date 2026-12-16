/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Musl.Generated.CopyTlsV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `__copy_tls` Zero-`PT_TLS` Proof (`VerifiedLibraries.Musl.Proofs.CopyTls`)

Verifies `copy_tlsAtom` (`__copy_tls(mem)`) via out-of-source generated `NoTpidr` ProofLib V4
(`Generated.CopyTlsV4.copyTls_lowerSound`) and `ProofLib.V4.Shallow` (`Origins` `MemState.ofMutImmut`
+ `Shallow.RegionLiftTerm` + `wpOps_{load,store}_origin_erased` + `wp_erased_*`) on the static
zero-`PT_TLS` state where `__libc` holds:
- `tls_head = 0#64` at `__libc + 0x10`,
- `tls_size = tlsSize` (`0xe0 ≤ tlsSize.toNat ≤ 0x150`) at `__libc + 0x18`,
- `tls_align = 8#64` at `__libc + 0x20`,
- `tls_cnt = 0#64` at `__libc + 0x28`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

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
open VerifiedLibraries.Musl.Generated.CopyTlsV4
open VerifiedLibraries.Musl.Proofs

public section

/-- Prefix padding bytes `[mem, td)` (`pad = (Pure.copyTlsPad8 mem).toNat` bytes) preserved by
    `__copy_tls(mem)`. -/
def copyTlsPrefixBs (mem : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  memBs.take (Pure.copyTlsPad8 mem).toNat

/-- `200`-byte thread-descriptor slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` on the
    zero-`PT_TLS` path (with `td->dtv = mem + (tlsSize - 8#64)` stored at `+0xc0`). -/
def copyTlsTdBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice ((memBs.drop (Pure.copyTlsPad8 mem).toNat).take 200) 192
    (leBytes64 (mem + (tlsSize - 8#64)))

/-- Trailing bytes `[td + 0xc8, mem + 0x150)` (`336 - pad - 200` bytes, containing the zeroed DTV
    header at `mem + (tlsSize - 8#64)`) after `__copy_tls(mem)`. -/
def copyTlsSuffixBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  let pad := (Pure.copyTlsPad8 mem).toNat
  let gap := (tlsSize.toNat - 8) - (pad + 200)
  let r2 := (memBs.drop pad).drop 200
  r2.take gap ++ (leBytes64 0#64 ++ (r2.drop gap).drop 8)

/-- AAPCS64 contract for `__copy_tls(mem)` on the zero-`PT_TLS` static binary state. -/
@[expose] def copyTlsZeroSpec (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      memBs.length = Pure.builtinTlsBytes ∧
      0xe0 ≤ tlsSize.toNat ∧
      tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
    ptsTo rb.x0 .full memBs ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsPrefixBs mem memBs).length = pad ∧
      (copyTlsTdBs mem tlsSize memBs).length = Pure.pthreadPrefixBytes ∧
      (copyTlsSuffixBs mem tlsSize memBs).length =
        Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes⌝ ∗
    ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
    ptsTo td .full (copyTlsTdBs mem tlsSize memBs) ∗
    ptsTo (td + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs) ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

#derive_abi_frames copyTlsZeroSpec

end

/-! ## 1. Auxiliary Placement Transport (Dead `memcpy` Veneer Elimination) -/

/-- Auxiliary placement folding any veneer at dead offset `0x70` (`bl memcpy`, unreachable when
    `tls_head = 0`) into `symAddr "memcpy"`, discharging `AtomVeneersLoaded` from `emp` while
    preserving `CodeAtomLoaded copy_tlsAtom`, `atomAddr`, and `symAddr "__libc"`. -/
private def stripCopyTlsVeneer (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun _ _ => none
    symAddr := fun name =>
      if name == "memcpy" then
        (pl.veneerAt copy_tlsAtom.id 0x70).getD (pl.symAddr name)
      else pl.symAddr name }

private theorem copy_tlsAtom_relocs_eq :
    copy_tlsAtom.relocs =
      [{ offset := 0x14, kind := .adrpHi21, target := .sym "__libc" false, addend := 16 },
       { offset := 0x18, kind := .addLo12, target := .sym "__libc" false, addend := 16 },
       { offset := 0x70, kind := .call26, target := .sym "memcpy" false, addend := 0 },
       { offset := 0x7c, kind := .adrpHi21, target := .sym "__libc" false, addend := 40 },
       { offset := 0x80, kind := .ldst64Lo12, target := .sym "__libc" false, addend := 40 }] := by
  decide

private theorem relocSiteAt_copy_tlsAtom (off : Nat) (r : RelocSite)
    (h : relocSiteAt copy_tlsAtom.relocs off = some r) :
    (off = 0x14 ∧ r = { offset := 0x14, kind := .adrpHi21, target := .sym "__libc" false, addend := 16 }) ∨
    (off = 0x18 ∧ r = { offset := 0x18, kind := .addLo12, target := .sym "__libc" false, addend := 16 }) ∨
    (off = 0x70 ∧ r = { offset := 0x70, kind := .call26, target := .sym "memcpy" false, addend := 0 }) ∨
    (off = 0x7c ∧ r = { offset := 0x7c, kind := .adrpHi21, target := .sym "__libc" false, addend := 40 }) ∨
    (off = 0x80 ∧ r = { offset := 0x80, kind := .ldst64Lo12, target := .sym "__libc" false, addend := 40 }) := by
  rw [copy_tlsAtom_relocs_eq] at h
  unfold relocSiteAt at h
  simp only [List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hEq; left; exact ⟨(by simpa using hEq : (0x14 : Nat) = off).symm, (Option.some.inj h).symm⟩
  · split at h
    · rename_i hEq; right; left; exact ⟨(by simpa using hEq : (0x18 : Nat) = off).symm, (Option.some.inj h).symm⟩
    · split at h
      · rename_i hEq; right; right; left; exact ⟨(by simpa using hEq : (0x70 : Nat) = off).symm, (Option.some.inj h).symm⟩
      · split at h
        · rename_i hEq; right; right; right; left; exact ⟨(by simpa using hEq : (0x7c : Nat) = off).symm, (Option.some.inj h).symm⟩
        · split at h
          · rename_i hEq; right; right; right; right; exact ⟨(by simpa using hEq : (0x80 : Nat) = off).symm, (Option.some.inj h).symm⟩
          · cases h

private theorem singleRelocRealizesWord_stripCopyTlsVeneer
    (pl : LinkPlacement) (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite)
    (h : relocSiteAt copy_tlsAtom.relocs off = some r) :
    singleRelocRealizesWord copy_tlsAtom.id (stripCopyTlsVeneer pl) pc off w0 wElf r =
    singleRelocRealizesWord copy_tlsAtom.id pl pc off w0 wElf r := by
  rcases relocSiteAt_copy_tlsAtom off r h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [singleRelocRealizesWord, stripCopyTlsVeneer, LinkPlacement.isUndefWeakTarget,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem relaxable_copy_tlsAtom_stripCopyTlsVeneer (pl : LinkPlacement) (off : Nat) :
    (∀ rd r1, relaxableAdrpAddAt copy_tlsAtom off = some (rd, r1) →
      (stripCopyTlsVeneer pl).resolveTarget r1.target r1.addend = pl.resolveTarget r1.target r1.addend) ∧
    relaxableGotPairAt copy_tlsAtom off = none ∧
    relaxableTlsIePairAt copy_tlsAtom off = none := by
  refine ⟨?_, ?_, ?_⟩
  · intro rd r1 h
    unfold relaxableAdrpAddAt at h
    cases hr : relocSiteAt copy_tlsAtom.relocs off with
    | none => simp [hr] at h
    | some r =>
      rw [hr] at h
      rcases relocSiteAt_copy_tlsAtom off r hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hr2 : relocSiteAt copy_tlsAtom.relocs (0x14 + 4) with
        | none => simp [hr2] at h
        | some r2 =>
          rw [hr2] at h
          rcases relocSiteAt_copy_tlsAtom (0x14 + 4) r2 hr2 with
            ⟨hO, _⟩ | ⟨_, rfl⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ <;> try omega
          cases h
          simp [stripCopyTlsVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simp at h
      · simp at h
      · cases hr2 : relocSiteAt copy_tlsAtom.relocs (0x7c + 4) with
        | none => simp [hr2] at h
        | some r2 =>
          rw [hr2] at h
          rcases relocSiteAt_copy_tlsAtom (0x7c + 4) r2 hr2 with
            ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨_, rfl⟩ <;> try omega
          simp at h
      · simp at h
  · unfold relaxableGotPairAt
    cases hr : relocSiteAt copy_tlsAtom.relocs off with
    | none => rfl
    | some r =>
      rcases relocSiteAt_copy_tlsAtom off r hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · unfold relaxableTlsIePairAt
    cases hr : relocSiteAt copy_tlsAtom.relocs off with
    | none => rfl
    | some r =>
      rcases relocSiteAt_copy_tlsAtom off r hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem codeAtomRealizesWords_stripCopyTlsVeneer
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords copy_tlsAtom (stripCopyTlsVeneer pl) base n off atomRest sliceRest =
      codeAtomRealizesWords copy_tlsAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    cases h : relocSiteAt copy_tlsAtom.relocs off with
    | none => rfl
    | some r => exact singleRelocRealizesWord_stripCopyTlsVeneer pl _ off _ _ r h
  | k + 2, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    obtain ⟨hAdrp, hGot, hTls⟩ := relaxable_copy_tlsAtom_stripCopyTlsVeneer pl off
    cases hA : relaxableAdrpAddAt copy_tlsAtom off with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      dsimp only []
      rw [hAdrp rd r1 hA,
        codeAtomRealizesWords_stripCopyTlsVeneer pl base k (off + 8)
          (atomRest.drop 8) (sliceRest.drop 8)]
    | none =>
      rw [hGot, hTls]
      dsimp only []
      have hRec := codeAtomRealizesWords_stripCopyTlsVeneer pl base (k + 1) (off + 4)
        (atomRest.drop 4) (sliceRest.drop 4)
      cases h : relocSiteAt copy_tlsAtom.relocs off with
      | none => dsimp only []; rw [hRec]
      | some r =>
        dsimp only []
        rw [singleRelocRealizesWord_stripCopyTlsVeneer pl _ off _ _ r h, hRec]

private theorem codeAtomLoaded_stripCopyTlsVeneer (pl : LinkPlacement) :
    CodeAtomLoaded copy_tlsAtom pl ⊢ CodeAtomLoaded copy_tlsAtom (stripCopyTlsVeneer pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => Entails.trans ?_ (sepExists_intro _ slice)
  have hReal : codeAtomRealizesSlice copy_tlsAtom (stripCopyTlsVeneer pl) slice =
      codeAtomRealizesSlice copy_tlsAtom pl slice := by
    unfold codeAtomRealizesSlice
    have hW := codeAtomRealizesWords_stripCopyTlsVeneer pl (pl.atomAddr copy_tlsAtom.id)
      (copy_tlsAtom.bytes.length / 4) 0 copy_tlsAtom.bytes slice
    change (_ && codeAtomRealizesWords copy_tlsAtom (stripCopyTlsVeneer pl)
      (pl.atomAddr copy_tlsAtom.id) (copy_tlsAtom.bytes.length / 4) 0 copy_tlsAtom.bytes slice) = _
    rw [hW]; rfl
  rw [hReal]; exact Entails.refl _

/-! ## 2. Pure Byte-Slice & Address Helpers -/

private theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
  have hEnc : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl
  rw [← hEnc]; exact Val.decodeLE_encodeLE .w64 rfl

private theorem readSlice_16_lo {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 a := by
  unfold AtomSep.Pure.readSlice at h ⊢
  have h1 := congrArg (List.take 8) h
  rw [List.take_take, Nat.min_eq_left (by decide : 8 ≤ 16),
    List.take_append_of_le_length (by rw [length_leBytes64]; decide),
    List.take_of_length_le (l := leBytes64 a) (by rw [length_leBytes64]; decide)] at h1
  exact h1

private theorem readSlice_16_hi {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    AtomSep.Pure.readSlice bs (off + 8) 8 = leBytes64 b := by
  unfold AtomSep.Pure.readSlice at h ⊢
  have h1 := congrArg (List.drop 8) h
  have hDropA : (leBytes64 a).drop 8 = [] :=
    List.drop_eq_nil_of_le (by rw [length_leBytes64]; decide)
  rw [List.drop_take, List.drop_drop, List.drop_append, length_leBytes64, hDropA] at h1
  simpa using h1

private theorem copyTls_dtv_bv (mem tlsSize : BitVec 64) (hlo : 0xe0 ≤ tlsSize.toNat) :
    mem + (tlsSize - 8#64) = mem + BitVec.ofNat 64 (tlsSize.toNat - 8) := by
  have hlt := tlsSize.isLt
  have hsub_lt : tlsSize.toNat - 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
  have hsub : tlsSize - 8#64 = BitVec.ofNat 64 (tlsSize.toNat - 8) := by
    apply BitVec.eq_of_toNat_eq
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h8]; omega), h8,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
  rw [hsub]

private theorem copyTls_td_c0_bv (mem : BitVec 64) :
    Pure.copyTlsTd8 mem + 0xc0#64 = mem + BitVec.ofNat 64 ((Pure.copyTlsPad8 mem).toNat + 192) := by
  have htd : mem + BitVec.ofNat 64 (Pure.copyTlsPad8 mem).toNat = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← htd, BitVec.add_assoc, show (0xc0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
    ← BitVec.ofNat_add]

/-- Two disjoint 8-byte `spliceBytes` updates to `memBs` (at `tlsSize - 8` and `pad + 192`)
    decompose into `copyTlsPrefixBs ++ copyTlsTdBs ++ copyTlsSuffixBs`. -/
private theorem copyTls_double_splice_eq (mem tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (hmem_len : memBs.length = Pure.builtinTlsBytes)
    (htls_lo : 0xe0 ≤ tlsSize.toNat) (htls_hi : tlsSize.toNat ≤ Pure.builtinTlsBytes) :
    let pad := (Pure.copyTlsPad8 mem).toNat
    let dtv := mem + (tlsSize - 8#64)
    spliceBytes (spliceBytes memBs (tlsSize.toNat - 8) 8 (leBytes64 0#64))
        (pad + 192) 8 (leBytes64 dtv) =
      copyTlsPrefixBs mem memBs ++ copyTlsTdBs mem tlsSize memBs ++ copyTlsSuffixBs mem tlsSize memBs := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  let dtvOff := tlsSize.toNat - 8
  let gap := dtvOff - (pad + 200)
  let b0 := leBytes64 0#64
  let bd := leBytes64 (mem + (tlsSize - 8#64))
  have hb0 : b0.length = 8 := length_leBytes64 _
  have hbd : bd.length = 8 := length_leBytes64 _
  have h1 : (memBs.take dtvOff).length = dtvOff := List.length_take_of_le (by omega)
  have h2 : (memBs.take pad).length = pad := List.length_take_of_le (by omega)
  have h3 : ((memBs.drop pad).take 200).length = 200 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h4 : ((memBs.drop pad).take 192).length = 192 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hMid : memBs.take (pad + 192) = memBs.take pad ++ (memBs.drop pad).take 192 := by
    rw [← List.take_append_drop pad (memBs.take (pad + 192)),
      List.take_take, Nat.min_eq_left (by omega),
      List.drop_take, show pad + 192 - pad = 192 by omega]
  have hTake1 : (spliceBytes memBs dtvOff 8 b0).take (pad + 192) =
      memBs.take pad ++ (memBs.drop pad).take 192 := by
    unfold spliceBytes
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_take, Nat.min_eq_left (by omega), hMid]
  have hDrop1 : (spliceBytes memBs dtvOff 8 b0).drop (pad + 200) =
      ((memBs.drop pad).drop 200).take gap ++ (b0 ++ (((memBs.drop pad).drop 200).drop gap).drop 8) := by
    unfold spliceBytes
    rw [List.append_assoc, List.drop_append, h1,
      show pad + 200 - dtvOff = 0 by omega, List.drop_zero,
      List.drop_take, List.drop_drop, List.drop_drop, List.drop_drop,
      show pad + 200 = 200 + pad by omega,
      show dtvOff - (200 + pad) = gap by omega,
      show 200 + pad + (gap + 8) = dtvOff + 8 by omega]
  have hTdTail : (((memBs.drop pad).take 200).drop (192 + 8)) = [] := by
    rw [List.drop_eq_nil_of_le (by rw [h3]; omega)]
  unfold spliceBytes copyTlsPrefixBs copyTlsTdBs copyTlsSuffixBs AtomSep.Pure.writeSlice
  rw [hbd, hTdTail, List.append_nil, List.take_take, Nat.min_eq_left (by omega : 192 ≤ 200)]
  change (spliceBytes memBs dtvOff 8 b0).take (pad + 192) ++ bd ++
      (spliceBytes memBs dtvOff 8 b0).drop (pad + 192 + 8) = _
  rw [hTake1, show pad + 192 + 8 = pad + 200 by omega, hDrop1]
  simp only [List.append_assoc, pad, dtvOff, gap, b0, bd]

private theorem ptsTo_split3_copyTls_post (mem tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (hmem_len : memBs.length = Pure.builtinTlsBytes)
    (htls_lo : 0xe0 ≤ tlsSize.toNat) (htls_hi : tlsSize.toNat ≤ Pure.builtinTlsBytes) :
    ptsTo mem .full
        (copyTlsPrefixBs mem memBs ++ copyTlsTdBs mem tlsSize memBs ++ copyTlsSuffixBs mem tlsSize memBs) =
      (ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
        ptsTo (Pure.copyTlsTd8 mem) .full (copyTlsTdBs mem tlsSize memBs) ∗
        ptsTo (Pure.copyTlsTd8 mem + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs)) := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  have htd : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hPreLen : (copyTlsPrefixBs mem memBs).length = pad := List.length_take_of_le (by omega)
  have hTd0Len : ((memBs.drop pad).take 200).length = 200 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hTdLen : (copyTlsTdBs mem tlsSize memBs).length = 200 := by
    unfold copyTlsTdBs
    rw [AtomSep.Pure.writeSlice_length (by rw [hTd0Len, length_leBytes64]; decide)]; exact hTd0Len
  have hSufLen : (copyTlsSuffixBs mem tlsSize memBs).length = 336 - pad - 200 := by
    unfold copyTlsSuffixBs
    rw [List.length_append, List.length_append, length_leBytes64,
      List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega),
      List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega
  rw [List.append_assoc,
    ptsTo_append (by rw [hPreLen, List.length_append, hTdLen, hSufLen]; omega),
    hPreLen, htd,
    ptsTo_append (by rw [hTdLen, hSufLen]; omega), hTdLen]

/-! ## 3. Shallow `Origins` + `RegionLiftTerm` Proof of `copy_tlsAtom` -/

private def copyTlsV4SpecAt (pl : LinkPlacement) (mem tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 mem] ∧
      mem.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      memBs.length = Pure.builtinTlsBytes ∧
      0xe0 ≤ tlsSize.toNat ∧
      tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
    ptsTo mem .full memBs ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun _ rets =>
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    ⌜rets = [.int .w64 td] ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsPrefixBs mem memBs).length = pad ∧
      (copyTlsTdBs mem tlsSize memBs).length = Pure.pthreadPrefixBytes ∧
      (copyTlsSuffixBs mem tlsSize memBs).length =
        Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes⌝ ∗
    ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
    ptsTo td .full (copyTlsTdBs mem tlsSize memBs) ∗
    ptsTo (td + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs) ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

private theorem copyTls_block4_lift {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {tlsSize : BitVec 64} {memBs : List (BitVec 8)} {libcDq : Dfrac} {libcBs : List (BitVec 8)}
    {mem : BitVec 64}
    (hmem_bound : mem.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hmem_len : memBs.length = Pure.builtinTlsBytes)
    (htls_lo : 0xe0 ≤ tlsSize.toNat) (htls_hi : tlsSize.toNat ≤ Pure.builtinTlsBytes) :
    let spec := copyTlsV4SpecAt pl mem tlsSize memBs libcDq libcBs
    let libc := pl.symAddr "__libc"
    let st0 := MemState.ofMutImmut mem memBs libc libcDq libcBs
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } copyTls_l2 ab
      (spec.post [.int .w64 mem]) (spec.post [.int .w64 mem]) (fun out _ => onExit out)
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 4, bodyBlocks := [4], exits := [] }
      (fun args w =>
        args = [.int .w64 0#64, .int .w64 (Pure.copyTlsTd8 mem), .int .w64 (mem + (tlsSize - 8#64))] ∧
        w.mem = st0)
      (fun _ _ _ => False) := by
  intro spec libc st0
  refine regionLiftTerm_single_erased (blk := copyTls_l2.blocks[4]) rfl ?_
  intro args w F ⟨hArgs, hMem⟩ _
  subst hArgs
  rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), hMem]
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  have ⟨hpad_lt, htd_toNat, htd_end_le, _, _⟩ := Pure.copyTls_builtin_bounds hmem_bound
  have hWs0 : st0.WellSized := MemState.wellSized_ofMutImmut mem memBs libc libcDq libcBs
  have hMemNw : (⟨mem, memBs.length⟩ : Extent).NoWrap := by
    dsimp only [Extent.NoWrap]; omega
  let sDtv : Slice := ⟨0, tlsSize.toNat - 8, 8⟩
  let sTdDtv : Slice := ⟨0, (Pure.copyTlsPad8 mem).toNat + 192, 8⟩
  have hWrTd0 : Writable st0.origins sTdDtv :=
    ⟨⟨.mut, ⟨mem, memBs.length⟩⟩, rfl, rfl, hMemNw, by dsimp only [sTdDtv]; omega⟩
  have hResTd0 : Resolves st0.origins (Pure.copyTlsTd8 mem + 0xc0#64) 8 sTdDtv :=
    ⟨rfl, ⟨.mut, ⟨mem, memBs.length⟩⟩, rfl, hMemNw, by dsimp only [sTdDtv]; omega,
      copyTls_td_c0_bv mem⟩
  dsimp only [copyTls_l2, List.getElem_cons_succ, List.getElem_cons_zero, V4Block.ops, V4Block.term]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  -- Op 0: store 0#64 at `dtv = mem + (tlsSize - 8)` via `Origins`
  refine wpOps_store_origin_erased (s := sDtv)
    ⟨⟨.mut, ⟨mem, memBs.length⟩⟩, rfl, rfl, hMemNw, by dsimp only [sDtv]; omega⟩
    ⟨rfl, ⟨.mut, ⟨mem, memBs.length⟩⟩, rfl, hMemNw, by dsimp only [sDtv]; omega,
      copyTls_dtv_bv mem tlsSize htls_lo⟩
    hWs0 ?_
  -- Ops 1..4: pure ops (`0 ||| td`, `td + 0xc0`)
  repeat wp_erased_pure
  -- Op 5: store `dtv` at `td + 0xc0 = mem + (pad + 192)` via `Origins` (`v4_frame` preserves
  -- `WellSized`, `Writable`, and `Resolves` across the first store)
  have hLenB : (Val.encodeLE .w64 (.int .w64 0#64)).length = sDtv.len := rfl
  have hBnd : ∀ o, st0.origins[sDtv.origin]? = some (some o) → sDtv.off + sDtv.len ≤ o.ext.len := by
    intro o ho; simp only [st0, MemState.ofMutImmut, sDtv, List.getElem?_cons_zero, Option.some.injEq] at ho
    subst ho; dsimp only [sDtv]; omega
  have hWs1 : (st0.writeSlice sDtv (Val.encodeLE .w64 (.int .w64 0#64))).WellSized := by
    v4_frame [hWs0, hLenB, hBnd]
  refine wpOps_store_origin_erased (s := sTdDtv)
    (by v4_frame [hWrTd0])
    (by v4_frame [hResTd0])
    hWs1 ?_
  dsimp only [wpOps]
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  -- Unfold final `Origins` `MemState` into `ptsTo mem` + `ptsTo libc` and split `mem` into 3 parts
  let st2 := (st0.writeSlice sDtv (Val.encodeLE .w64 (.int .w64 0#64))).writeSlice sTdDtv
    (Val.encodeLE .w64 (.int .w64 (mem + (tlsSize - 8#64))))
  have hLibcPres : st2.readOrigin 1 = libcBs := by
    dsimp only [st2]; v4_origin_rw; rfl
  have hFinalInterp :
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) st2 =
        (ptsTo mem .full
            (copyTlsPrefixBs mem memBs ++ copyTlsTdBs mem tlsSize memBs ++
              copyTlsSuffixBs mem tlsSize memBs) ∗
          ptsTo libc libcDq libcBs) := by
    have hOrigEq : st2.origins = st0.origins := by dsimp only [st2]; v4_origin_rw
    unfold interp
    rw [hOrigEq]
    simp only [st0, MemState.ofMutImmut, interpFrom, Kind.dq,
      ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]
    change (ptsTo mem .full (st2.bytes 0) ∗ ptsTo libc libcDq (st2.readOrigin 1)) = _
    rw [hLibcPres]
    change (ptsTo mem .full
        (spliceBytes (spliceBytes memBs (tlsSize.toNat - 8) 8 (leBytes64 0#64))
          ((Pure.copyTlsPad8 mem).toNat + 192) 8 (leBytes64 (mem + (tlsSize - 8#64)))) ∗
      ptsTo libc libcDq libcBs) = _
    rw [copyTls_double_splice_eq mem tlsSize memBs hmem_len htls_lo htls_hi]
  simp only [arm64_logic_entails, envGet, envGetList,
    List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_or]
  change (interp (L := AtomSep.IPM.instIpmLogicAtomSep)
      ((st0.writeSlice sDtv (Val.encodeLE .w64 (.int .w64 0#64))).writeSlice sTdDtv
        (Val.encodeLE .w64 (.int .w64 (mem + (tlsSize - 8#64))))) ∗ F) ⊢
      spec.post [.int .w64 mem] [.int .w64 (Pure.copyTlsTd8 mem)]
  rw [hFinalInterp, ptsTo_split3_copyTls_post mem tlsSize memBs hmem_len htls_lo htls_hi]
  dsimp only [spec, copyTlsV4SpecAt]
  have hTd0Len : ((memBs.drop (Pure.copyTlsPad8 mem).toNat).take 200).length = 200 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  refine Entails.trans (sepConj_elim_left _ F) ?_
  refine pure_sepConj_intro_left ⟨rfl, by omega, ?_, ?_, ?_⟩ (by sep_perm)
  · exact List.length_take_of_le (by omega)
  · unfold copyTlsTdBs
    rw [AtomSep.Pure.writeSlice_length (by rw [hTd0Len, length_leBytes64]; decide)]; exact hTd0Len
  · unfold copyTlsSuffixBs
    rw [List.length_append, List.length_append, length_leBytes64,
      List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega),
      List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega

private theorem copyTls_block0_lift {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {tlsSize : BitVec 64} {memBs : List (BitVec 8)} {libcDq : Dfrac} {libcBs : List (BitVec 8)}
    {mem : BitVec 64}
    (hSym0 : envCtx.symAddr 0 = pl.symAddr "__libc" + 16#64)
    (hLibcNw : (pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc24 : AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64) :
    let spec := copyTlsV4SpecAt pl mem tlsSize memBs libcDq libcBs
    let libc := pl.symAddr "__libc"
    let st0 := MemState.ofMutImmut mem memBs libc libcDq libcBs
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } copyTls_l2 ab
      (spec.post [.int .w64 mem]) (spec.post [.int .w64 mem]) (fun out _ => onExit out)
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0], exits := [4] }
      (fun args w => args = [.int .w64 mem] ∧ w.mem = st0)
      (fun b args w =>
        b = 4 ∧
        args = [.int .w64 0#64, .int .w64 (Pure.copyTlsTd8 mem), .int .w64 (mem + (tlsSize - 8#64))] ∧
        w.mem = st0) := by
  intro spec libc st0
  refine regionLiftTerm_single_erased (blk := copyTls_l2.blocks[0]) rfl ?_
  intro args w F ⟨hArgs, hMem⟩ hExit
  subst hArgs
  rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), hMem]
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hlibc24_lo := readSlice_16_lo hlibc24
  have hlibc32_hi := readSlice_16_hi hlibc24
  have hWs0 : st0.WellSized := MemState.wellSized_ofMutImmut mem memBs libc libcDq libcBs
  have hLibcExtNw : (⟨libc, libcBs.length⟩ : Extent).NoWrap := hLibcNw
  let oLibc : Origin := ⟨.immut libcDq, ⟨libc, libcBs.length⟩⟩
  dsimp only [copyTls_l2, List.getElem_cons_zero, V4Block.ops, V4Block.term]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
  have hSym0' : arm64V4Arch.symAddr envCtx 0 = libc + 16#64 := hSym0
  -- Ops 0..3: symAddr 0 0 (`libc + 16`), const -200, const 8, add (`libc + 24`)
  repeat wp_erased_pure
  -- Op 4: load `tls_size` at `libc + 24`
  refine wpOps_load_origin_erased (o := oLibc) (s := ⟨1, 24, 8⟩) rfl
    ⟨rfl, oLibc, rfl, hLibcExtNw, by dsimp only [oLibc]; omega, by
      dsimp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, oLibc]
      rw [hSym0', BitVec.add_assoc]; rfl⟩ hWs0 ?_
  have hR24 : st0.readSlice ⟨1, 24, 8⟩ = leBytes64 tlsSize := hlibc24_lo
  rw [hR24, decodeLE_w64_leBytes64]
  -- Ops 5..6: `libc + 32`
  repeat wp_erased_pure
  -- Op 7: load `tls_align = 8#64` at `libc + 32`
  refine wpOps_load_origin_erased (o := oLibc) (s := ⟨1, 32, 8⟩) rfl
    ⟨rfl, oLibc, rfl, hLibcExtNw, by dsimp only [oLibc]; omega, by
      dsimp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, oLibc]
      rw [hSym0', BitVec.add_assoc, BitVec.add_assoc]; rfl⟩ hWs0 ?_
  have hR32 : st0.readSlice ⟨1, 32, 8⟩ = leBytes64 8#64 := hlibc32_hi
  rw [hR32, decodeLE_w64_leBytes64]
  -- Ops 8..9: `libc + 40`
  repeat wp_erased_pure
  -- Op 10: load `tls_cnt = 0#64` at `libc + 40`
  refine wpOps_load_origin_erased (o := oLibc) (s := ⟨1, 40, 8⟩) rfl
    ⟨rfl, oLibc, rfl, hLibcExtNw, by dsimp only [oLibc]; omega, by
      dsimp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, oLibc]
      rw [hSym0', BitVec.add_assoc]; rfl⟩ hWs0 ?_
  have hR40 : st0.readSlice ⟨1, 40, 8⟩ = leBytes64 0#64 := hlibc40
  rw [hR40, decodeLE_w64_leBytes64]
  -- Op 11: load `tls_head = 0#64` at `libc + 16`
  refine wpOps_load_origin_erased (o := oLibc) (s := ⟨1, 16, 8⟩) rfl
    ⟨rfl, oLibc, rfl, hLibcExtNw, by dsimp only [oLibc]; omega, by
      dsimp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, oLibc]
      rw [hSym0']; rfl⟩ hWs0 ?_
  have hR16 : st0.readSlice ⟨1, 16, 8⟩ = leBytes64 0#64 := hlibc16
  rw [hR16, decodeLE_w64_leBytes64]
  -- Ops 12..23 + condBr -> Block 4
  repeat wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
  have hdtv_eq :
      (mem + tlsSize) + (~~~(0#64 : BitVec 64) <<< 3) =
        mem + (tlsSize - 8#64) := by
    rw [show (~~~(0#64 : BitVec 64) <<< 3) = -8#64 by decide,
      BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  have htd_eq :
      mem + ((8#64 - 1#64) &&& (0xffffffffffffff38#64 - mem)) = Pure.copyTlsTd8 mem := by
    rw [show (8#64 - 1#64 : BitVec 64) = 7#64 from rfl,
      show (0xffffffffffffff38#64 : BitVec 64) = -0xc8#64 from rfl, BitVec.and_comm]; rfl
  simp only [arm64_logic_entails, envGet, envGetList, List.getD_cons_zero,
    Val.asBool, beq_self_eq_true, ↓reduceIte, hdtv_eq, htd_eq]
  have hOut := hExit 4 [.int .w64 0#64, .int .w64 (Pure.copyTlsTd8 mem),
    .int .w64 (mem + (tlsSize - 8#64))] w (by simp) ⟨rfl, rfl, hMem⟩
  rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), hMem] at hOut
  exact hOut

public section

/-- General `copy_tlsAtom` zero-`PT_TLS` contract parameterized over any persistent context `ctx`. -/
theorem copy_tls_zero_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  let pl' := stripCopyTlsVeneer pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun
        | 0 => pl.symAddr "__libc" + 16#64
        | 2 => pl.symAddr "__libc"
        | _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := copyTls_ccTable }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr copy_tlsAtom.id) ctx envCtx
      copyTls_cc 64 .sysv copyTls_l2 :=
    copyTls_lowerSound onExit pl' ctx envCtx
      (Entails.trans hcode (codeAtomLoaded_stripCopyTlsVeneer pl))
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noVeneers fun _ => rfl))
      (fun _ _ _ _ _ _ _ hFalse => False.elim hFalse)
      (by
        intro desc hMem
        simp only [copyTls_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        simp [envCtx, pl', stripCopyTlsVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
      (by
        intro desc hMem
        simp only [copyTls_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        simp [envCtx, pl', stripCopyTlsVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  let mem := rb.x0
  let spec := copyTlsV4SpecAt pl mem tlsSize memBs libcDq libcBs
  let stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)
  let rv : RegionView := { entry := 0, bodyBlocks := [0, 4], exits := [] }
  let pre : List Val → WorldState Unit → Prop := fun args w =>
    args = [.int .w64 mem] ∧
    mem.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
    memBs.length = Pure.builtinTlsBytes ∧
    0xe0 ≤ tlsSize.toNat ∧
    tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
    libcBs.length = libcAtom.size ∧
    (pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64 ∧
    AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
    AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
    AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
    w.mem = MemState.ofMutImmut mem memBs (pl.symAddr "__libc") libcDq libcBs
  have hAbi : AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (V4CallSpec.toAbiSpec copyTls_cc 64 spec) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
      (U := Unit) (stSpec := stSpec) (rv := rv) (pre := pre) (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower ?_ ?_
    · intro args
      dsimp only [spec, copyTlsV4SpecAt]
      refine pure_sepConj_elim_left fun ⟨hArgs, hmb, hml, hlo, hhi, hll, h16, h24, h40⟩ => ?_
      have hLibcNe : libcBs ≠ [] := by intro hNil; rw [hNil] at hll; cases hll
      have hVa : ptsTo (pl.symAddr "__libc") libcDq libcBs ⊢
          ⌜(pl.symAddr "__libc").toNat + libcBs.length ≤ USER_VA_LIMIT⌝ ∗
            ptsTo (pl.symAddr "__libc") libcDq libcBs :=
        AtomSep.IPM.IpmLogic.assert_pure_left (self := AtomSep.IPM.instIpmLogicAtomSep)
          (ptsTo_va_bound hLibcNe)
      refine Entails.trans (sepConj_mono_right _ hVa) ?_
      refine Entails.trans
        (Q := ⌜(pl.symAddr "__libc").toNat + libcBs.length ≤ USER_VA_LIMIT⌝ ∗
          ptsTo mem .full memBs ∗ ptsTo (pl.symAddr "__libc") libcDq libcBs)
        (by sep_perm) (pure_sepConj_elim_left fun hLibcVa => ?_)
      have hLibcNw : (pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64 := by
        have hLim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        omega
      let w0 : WorldState Unit :=
        ⟨MemState.ofMutImmut mem memBs (pl.symAddr "__libc") libcDq libcBs, ()⟩
      refine Entails.trans ?_ (sepExists_intro _ w0)
      refine pure_sepConj_intro_left ⟨hArgs, hmb, hml, hlo, hhi, hll, hLibcNw, h16, h24, h40, rfl⟩ ?_
      rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofMutImmut]
      exact Entails.refl _
    · intro args ab args' w F hPre hExit
      rcases hPre with ⟨hArgs', hmb, hml, hlo, hhi, hll, hLibcNw, h16, h24, h40, hMemEq⟩
      have hPostEq : spec.post args = spec.post [.int .w64 mem] := rfl
      rw [hPostEq]
      have hLink := regionLiftTerm_seq_link
        (rv₁ := { entry := 0, bodyBlocks := [0], exits := [4] })
        (rv₂ := { entry := 4, bodyBlocks := [4], exits := [] })
        (rvOut := rv) rfl (by simp)
        (fun b hb hne => by simp at hb; exact absurd hb hne)
        (copyTls_block0_lift (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
          (libcDq := libcDq) (mem := mem) rfl hLibcNw hll h16 h24 h40)
        (fun _ _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩)
        (copyTls_block4_lift (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
          (libcDq := libcDq) (mem := mem) hmb hml hlo hhi)
        (fun _ _ _ _ h => h)
        (fun b _ _ hb hne => by simp at hb; exact absurd hb hne)
      exact hLink args' w F ⟨hArgs', hMemEq⟩ hExit
  rw [AbiCallOk.def_iff] at hAbi
  refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_))
    (hAbi rb cap hsp hcap)
  · dsimp only [copyTlsZeroSpec, V4CallSpec.toAbiSpec, spec, copyTlsV4SpecAt, readCallConvArgs,
      copyTls_cc, Arm64Loc.readMachineRegs, List.map, MachineRegs.readGpr]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, h⟩ (Entails.refl _)
  · dsimp only [copyTlsZeroSpec, V4CallSpec.toAbiSpec, spec, copyTlsV4SpecAt, readCallConvArgs,
      readCallConvRets, copyTls_cc, Arm64Loc.readMachineRegs, List.map, MachineRegs.readGpr]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_elim_left fun ⟨hRet, h1, h2, h3, h4⟩ => ?_
    have hx0 : rb'.x0 = Pure.copyTlsTd8 rb.x0 :=
      eq_of_heq (Val.int.inj (List.cons.inj hRet).1).2
    exact pure_sepConj_intro_left ⟨hx0, h1, h2, h3, h4⟩ (Entails.refl _)

/-- Concrete `copy_tlsAtom` zero-`PT_TLS` contract. -/
theorem copy_tls_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id)
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) :=
  copy_tls_zero_ok_of_ctx onExit pl (CodeAtomLoaded copy_tlsAtom pl)
    tlsSize memBs libcDq libcBs (Entails.refl _)

@[fn_spec "__copy_tls"]
theorem copy_tls_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__copy_tls")
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  rw [hsym]
  exact copy_tls_zero_atom_ok onExit pl tlsSize memBs libcDq libcBs

end

end VerifiedLibraries.Musl
