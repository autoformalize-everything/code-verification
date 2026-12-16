/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::from_pb` Shared `SretWritten` Packers (`StatesFromPbPack`)

Telescoping `tail` mergers (`0x218`, `0x200`, `0x1e8`, `0x1d0`, `0x040`) and shared `PolyEncoder` /
`PolyDecoder` spatial packers from `SretWritten` fields into `StatesOwn` across all 11 arms in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbPack

open Arm64 (leBytes32 leBytes64 leBytes128)
open AtomSep (
  SepProp Entails MachineRegs
  ptsTo ptsToU8 ptsToU32 ptsToU64
  sepConj_assoc sepExists_intro pure_sepConj_intro_left ptsTo_append
)
open AtomSep.Pure (readSlice readSlice_length)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (PolyEncoderOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (leBytes64_length add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 polyEncTag32 PolyEncCoreHeap PolyDecCoreHeap
  repack_polyEncoderTag64 repack_polyEncoderOwn repack_polyDecoderOwn
)

private theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

private theorem merge_u64_off {base : BitVec 64} {o1 o2 n2 : Nat} (w : BitVec 64) (b2 : List (BitVec 8))
    (hb2 : b2.length = n2) (ho : o1 + 8 = o2 := by decide) (h64 : 8 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToU64 (base + BitVec.ofNat 64 o1) .full w ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (leBytes64 w ++ b2) :=
  merge_pts_off (leBytes64 w) b2 (leBytes64_length w) hb2 ho h64

theorem leBytes64_split32 (w : BitVec 64) :
    leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi; simp [← Nat.add_assoc, show 8 + i < 32 by omega, show 16 + i < 32 by omega,
      show 24 + i < 32 by omega]; try omega)

theorem ptsToU64_split_u32_pad4 (addr w : BitVec 64) :
    ptsToU64 addr .full w =
      (ptsToU32 addr .full (w.truncate 32) ∗
        ptsTo (addr + 4#64) .full (leBytes32 ((w >>> 32).truncate 32))) := by
  change ptsTo addr .full (leBytes64 w) = _
  rw [leBytes64_split32 w, ptsTo_append (by simp [leBytes32]),
    show (leBytes32 (w.truncate 32)).length = 4 by simp [leBytes32]]; rfl

theorem ptsToU64_split_u8_pad7 (addr w : BitVec 64) :
    ptsToU64 addr .full w =
      (ptsToU8 addr .full (w.truncate 8) ∗ ptsTo (addr + 1#64) .full ((leBytes64 w).drop 1)) := by
  change ptsTo addr .full (leBytes64 w) = _
  rw [show leBytes64 w = [w.truncate 8] ++ (leBytes64 w).drop 1 from rfl, ptsTo_append (by simp)]; rfl

/-! ## 1. Telescoping `SretWritten` Tail Packers (`0x218`, `0x200`, `0x1e8`, `0x1d0`, `0x040`) -/

private theorem intro_tail_pts {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) :
    ptsTo addr .full bs ⊢ ∃ₛ tail : List (BitVec 8), ⌜tail.length = n⌝ ∗ ptsTo addr .full tail :=
  Entails.trans (pure_sepConj_intro_left h Entails.rfl)
    (sepExists_intro (fun tail => ⌜tail.length = n⌝ ∗ ptsTo addr .full tail) bs)

theorem pack_tail_218 (sretPtr : BitVec 64) (b94 s100 s250 s770 : List (BitVec 8))
    (hs100 : s100.length = 0x148) (hs250 : 23 ≤ s250.length) (hs770 : s770.length = 0x28) :
    (ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + 0x230#64) .full s100 ∗
      ptsTo (sretPtr + 0x378#64) .full s770) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 392⌝ ∗ ptsTo (sretPtr + 0x218#64) .full tail := by
  have h218 : ([b94.getD 0 0#8] ++ s250.take 23).length = 24 := by
    simp [List.length_take, Nat.min_eq_left hs250]
  rw [merge_pts_off (o1 := 0x230) (o2 := 0x378) (n1 := 0x148) (n2 := 0x28) s100 s770 hs100 hs770,
    merge_pts_off (o1 := 0x218) (o2 := 0x230) (n1 := 24) (n2 := 368) _ _ h218 (by simp [hs100, hs770])]
  exact intro_tail_pts (by simp [List.length_take, Nat.min_eq_left hs250, hs100, hs770])

theorem pack_tail_200 (sretPtr : BitVec 64) (v4 : BitVec 128) (wa8 : BitVec 64)
    (b94 s100 s250 s770 : List (BitVec 8))
    (hs100 : s100.length = 0x148) (hs250 : 23 ≤ s250.length) (hs770 : s770.length = 0x28) :
    (ptsTo (sretPtr + 0x200#64) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
      ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + 0x230#64) .full s100 ∗
      ptsTo (sretPtr + 0x378#64) .full s770) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 416⌝ ∗ ptsTo (sretPtr + 0x200#64) .full tail := by
  iStart as [hv4 [hwa8 [h218 [h100 h770]]]]
  iDestruct (pack_tail_218 sretPtr b94 s100 s250 s770 hs100 hs250 hs770) with [h218 h100 h770] as ⟨%t218, %ht, htP⟩
  iExists (leBytes128 v4 ++ (leBytes64 wa8 ++ t218))
  iSplitL []; · iPureIntro; simp [leBytes128, ht]
  rw [← merge_pts_off (o1 := 0x200) (o2 := 0x210) (n1 := 16) (n2 := 400) _ _ (by simp [leBytes128]) (by simp [ht]),
    ← merge_u64_off (o1 := 0x210) (o2 := 0x218) (n2 := 392) wa8 t218 ht]
  iFrame!

private theorem prepend_3u64_tail {sretPtr : BitVec 64} {o0 o1 o2 o3 nTail : Nat}
    (w0 w1 w2 : BitVec 64)
    (ho0 : o0 + 8 = o1 := by decide) (ho1 : o1 + 8 = o2 := by decide)
    (ho2 : o2 + 8 = o3 := by decide) (hn : nTail ≤ 1024 := by decide) :
    ((∃ₛ tail : List (BitVec 8), ⌜tail.length = nTail⌝ ∗
        ptsTo (sretPtr + BitVec.ofNat 64 o3) .full tail) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 o0) .full w0 ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 o1) .full w1 ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 o2) .full w2) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 24 + nTail⌝ ∗
        ptsTo (sretPtr + BitVec.ofNat 64 o0) .full tail := by
  iStart as [⟨%t, %ht, htP⟩ [h0 [h1 h2]]]
  iExists (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ t)))
  iSplitL []; · iPureIntro; simp [ht]; omega
  rw [← merge_u64_off (o1 := o0) (o2 := o1) (n2 := 16 + nTail) w0 _ (by simp [ht]; omega) ho0 (by omega),
    ← merge_u64_off (o1 := o1) (o2 := o2) (n2 := 8 + nTail) w1 _ (by simp [ht]) ho1 (by omega),
    ← merge_u64_off (o1 := o2) (o2 := o3) (n2 := nTail) w2 t ht ho2 (by omega)]
  iFrame!

theorem pack_tail_1e8 (sretPtr : BitVec 64) (x14 wd8 x17 : BitVec 64)
    (v4 : BitVec 128) (wa8 : BitVec 64) (b94 s100 s250 s770 : List (BitVec 8))
    (hs100 : s100.length = 0x148) (hs250 : 23 ≤ s250.length) (hs770 : s770.length = 0x28) :
    (ptsToU64 (sretPtr + 0x1e8#64) .full x14 ∗
      ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
      ptsToU64 (sretPtr + 0x1f8#64) .full x17 ∗
      ptsTo (sretPtr + 0x200#64) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
      ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + 0x230#64) .full s100 ∗
      ptsTo (sretPtr + 0x378#64) .full s770) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 440⌝ ∗ ptsTo (sretPtr + 0x1e8#64) .full tail := by
  sep_rw [pack_tail_200 sretPtr v4 wa8 b94 s100 s250 s770 hs100 hs250 hs770]
  exact prepend_3u64_tail (o0 := 0x1e8) (o1 := 0x1f0) (o2 := 0x1f8) (o3 := 0x200) (nTail := 416) x14 wd8 x17

theorem pack_tail_1d0 (sretPtr : BitVec 64) (x22 x2 x27 x14 wd8 x17 : BitVec 64)
    (v4 : BitVec 128) (wa8 : BitVec 64) (b94 s100 s250 s770 : List (BitVec 8))
    (hs100 : s100.length = 0x148) (hs250 : 23 ≤ s250.length) (hs770 : s770.length = 0x28) :
    (ptsToU64 (sretPtr + 0x1d0#64) .full x22 ∗
      ptsToU64 (sretPtr + 0x1d8#64) .full x2 ∗
      ptsToU64 (sretPtr + 0x1e0#64) .full x27 ∗
      ptsToU64 (sretPtr + 0x1e8#64) .full x14 ∗
      ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
      ptsToU64 (sretPtr + 0x1f8#64) .full x17 ∗
      ptsTo (sretPtr + 0x200#64) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
      ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + 0x230#64) .full s100 ∗
      ptsTo (sretPtr + 0x378#64) .full s770) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 464⌝ ∗ ptsTo (sretPtr + 0x1d0#64) .full tail := by
  sep_rw [pack_tail_1e8 sretPtr x14 wd8 x17 v4 wa8 b94 s100 s250 s770 hs100 hs250 hs770]
  exact prepend_3u64_tail (o0 := 0x1d0) (o1 := 0x1d8) (o2 := 0x1e0) (o3 := 0x1e8) (nTail := 440) x22 x2 x27

/-! ## 2. Contiguous `SretWritten` Byte Mergers (`0x010..0x190`) -/

@[expose] def sretBytes090_190 (bbc s250 s360 : List (BitVec 8)) : List (BitVec 8) :=
  ([bbc.getD 0 0#8] ++ s360.take 23) ++ s250.drop 0x20

@[expose] def sretBytes060_190 (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8)) : List (BitVec 8) :=
  ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ++
    (leBytes128 rb.simd.v3 ++
      (([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++
        (leBytes64 rb.x4 ++ sretBytes090_190 bbc s250 s360)))

@[expose] def sretBytes048_190 (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 rb.x1 ++ (leBytes64 rb.x0 ++ (leBytes64 rb.x3 ++ sretBytes060_190 rb bbc s250 s360))

@[expose] def sretBytes040_190 (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 rb.x15 ++ sretBytes048_190 rb bbc s250 s360

@[expose] def sretBytes010_190 (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 rb.x9 ++ (leBytes64 rb.x12 ++ (leBytes64 rb.x30 ++
    (leBytes64 rb.x16 ++ (leBytes64 rb.x7 ++ (leBytes64 rb.x13 ++ sretBytes040_190 rb bbc s250 s360)))))

theorem sretBytes090_190_len (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (sretBytes090_190 bbc s250 s360).length = 256 := by
  simp [sretBytes090_190, List.length_take, List.length_drop, hs250, hs360]

theorem sretBytes060_190_len (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (sretBytes060_190 rb bbc s250 s360).length = 304 := by
  have hr15 : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
  simp [sretBytes060_190, leBytes128, List.length_take, hr15, sretBytes090_190_len bbc s250 s360 hs250 hs360]

theorem sretBytes048_190_len (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (sretBytes048_190 rb bbc s250 s360).length = 328 := by
  simp [sretBytes048_190, sretBytes060_190_len rb bbc s250 s360 hs250 hs360]

theorem sretBytes040_190_len (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (sretBytes040_190 rb bbc s250 s360).length = 336 := by
  simp [sretBytes040_190, sretBytes048_190_len rb bbc s250 s360 hs250 hs360]

theorem sretBytes010_190_len (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (sretBytes010_190 rb bbc s250 s360).length = 384 := by
  simp [sretBytes010_190, sretBytes040_190_len rb bbc s250 s360 hs250 hs360]

theorem merge_sret_090_190 (sretPtr : BitVec 64) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20)) =
      ptsTo (sretPtr + 0x90#64) .full (sretBytes090_190 bbc s250 s360) :=
  merge_pts_off (o1 := 0x90) (o2 := 0xa8) (n1 := 24) (n2 := 232) _ _
    (by simp [List.length_take, hs360]) (by simp [List.length_drop, hs250])

theorem merge_sret_060_190 (sretPtr : BitVec 64) (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20)) =
      ptsTo (sretPtr + 0x60#64) .full (sretBytes060_190 rb bbc s250 s360) := by
  have hr15 : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
  have h90 := sretBytes090_190_len bbc s250 s360 hs250 hs360
  rw [merge_sret_090_190 sretPtr bbc s250 s360 hs250 hs360,
    merge_u64_off (o1 := 0x88) (o2 := 0x90) (n2 := 256) rb.x4 _ h90,
    merge_pts_off (o1 := 0x78) (o2 := 0x88) (n1 := 16) (n2 := 264) _ _ (by simp [hr15]) (by simp [h90]),
    merge_pts_off (o1 := 0x68) (o2 := 0x78) (n1 := 16) (n2 := 280) _ _ (by simp [leBytes128]) (by simp [hr15, h90]),
    merge_pts_off (o1 := 0x60) (o2 := 0x68) (n1 := 8) (n2 := 296) _ _ (by simp [List.length_take]) (by simp [leBytes128, hr15, h90])]
  rfl

theorem merge_sret_048_190 (sretPtr : BitVec 64) (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
      ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
      ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
      ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20)) =
      ptsTo (sretPtr + 0x48#64) .full (sretBytes048_190 rb bbc s250 s360) := by
  have h60 := sretBytes060_190_len rb bbc s250 s360 hs250 hs360
  rw [merge_sret_060_190 sretPtr rb bbc s250 s360 hs250 hs360,
    merge_u64_off (o1 := 0x58) (o2 := 0x60) (n2 := 304) rb.x3 _ h60,
    merge_u64_off (o1 := 0x50) (o2 := 0x58) (n2 := 312) rb.x0 _ (by simp [h60]),
    merge_u64_off (o1 := 0x48) (o2 := 0x50) (n2 := 320) rb.x1 _ (by simp [h60])]
  rfl

theorem merge_sret_040_190 (sretPtr : BitVec 64) (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
      ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
      ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
      ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
      ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20)) =
      ptsTo (sretPtr + 0x40#64) .full (sretBytes040_190 rb bbc s250 s360) := by
  rw [merge_sret_048_190 sretPtr rb bbc s250 s360 hs250 hs360]
  exact merge_u64_off (o1 := 0x40) (o2 := 0x48) (n2 := 328) rb.x15 _
    (sretBytes048_190_len rb bbc s250 s360 hs250 hs360)

theorem merge_sret_010_190 (sretPtr : BitVec 64) (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) :
    (ptsToU64 (sretPtr + 0x10#64) .full rb.x9 ∗
      ptsToU64 (sretPtr + 0x18#64) .full rb.x12 ∗
      ptsToU64 (sretPtr + 0x20#64) .full rb.x30 ∗
      ptsToU64 (sretPtr + 0x28#64) .full rb.x16 ∗
      ptsToU64 (sretPtr + 0x30#64) .full rb.x7 ∗
      ptsToU64 (sretPtr + 0x38#64) .full rb.x13 ∗
      ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
      ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
      ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
      ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
      ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20)) =
      ptsTo (sretPtr + 0x10#64) .full (sretBytes010_190 rb bbc s250 s360) := by
  have h40 := sretBytes040_190_len rb bbc s250 s360 hs250 hs360
  rw [merge_sret_040_190 sretPtr rb bbc s250 s360 hs250 hs360,
    merge_u64_off (o1 := 0x38) (o2 := 0x40) (n2 := 336) rb.x13 _ h40,
    merge_u64_off (o1 := 0x30) (o2 := 0x38) (n2 := 344) rb.x7 _ (by simp [h40]),
    merge_u64_off (o1 := 0x28) (o2 := 0x30) (n2 := 352) rb.x16 _ (by simp [h40]),
    merge_u64_off (o1 := 0x20) (o2 := 0x28) (n2 := 360) rb.x30 _ (by simp [h40]),
    merge_u64_off (o1 := 0x18) (o2 := 0x20) (n2 := 368) rb.x12 _ (by simp [h40]),
    merge_u64_off (o1 := 0x10) (o2 := 0x18) (n2 := 376) rb.x9 _ (by simp [h40])]
  rfl

theorem pack_tail_040 (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28) :
    (ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
      ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
      ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
      ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
      ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
      ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗
      ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗
      ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗
      ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
      ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗
      ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
      ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗
      ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
      ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗
      ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
      ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
      ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
      ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
      ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
      ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + 0x230#64) .full s100 ∗
      ptsTo (sretPtr + 0x378#64) .full s770) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 864⌝ ∗ ptsTo (sretPtr + 0x40#64) .full tail := by
  sep_rw [pack_tail_1d0 sretPtr rb.x22 rb.x2 rb.x27 rb.x14 wd8 rb.x17 rb.simd.v4 wa8
    b94 s100 s250 s770 hs100 (by omega) hs770]
  sep_rw [prepend_3u64_tail (o0 := 0x1b8) (o1 := 0x1c0) (o2 := 0x1c8) (o3 := 0x1d0) (nTail := 464) rb.x10 wc0 rb.x26]
  sep_rw [prepend_3u64_tail (o0 := 0x1a0) (o1 := 0x1a8) (o2 := 0x1b0) (o3 := 0x1b8) (nTail := 488) wf0 rb.x24 w918]
  sep_rw [Entails.of_eq (merge_sret_040_190 sretPtr rb bbc s250 s360 hs250 hs360)]
  iStart as [hb40 [⟨%t1a0, %ht1a0, htP⟩ [hx5 hx11]]]
  have ht512 : t1a0.length = 512 := ht1a0
  have h40 := sretBytes040_190_len rb bbc s250 s360 hs250 hs360
  iExists (sretBytes040_190 rb bbc s250 s360 ++ (leBytes64 rb.x5 ++ (leBytes64 rb.x11 ++ t1a0)))
  iSplitL []; · iPureIntro; simp [h40, ht512]
  rw [← merge_pts_off (o1 := 0x40) (o2 := 0x190) (n1 := 336) (n2 := 528) _ _ h40 (by simp [ht512]),
    ← merge_u64_off (o1 := 0x190) (o2 := 0x198) (n2 := 520) rb.x5 _ (by simp [ht512]),
    ← merge_u64_off (o1 := 0x198) (o2 := 0x1a0) (n2 := 512) rb.x11 t1a0 ht512]
  iFrame!

/-! ## 3. Shared `PolyEncoder` & `PolyDecoder` Packers -/

theorem pack_polyEncoder_at_008 (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4) :
    (ptsToU64 (sretPtr + 0x08#64) .full rb.x18 ∗
      ptsToU64 (sretPtr + 0x10#64) .full rb.x9 ∗
      ptsToU64 (sretPtr + 0x18#64) .full rb.x12 ∗
      ptsToU64 (sretPtr + 0x20#64) .full rb.x30 ∗
      ptsToU64 (sretPtr + 0x28#64) .full rb.x16 ∗
      ptsToU64 (sretPtr + 0x30#64) .full rb.x7 ∗
      ptsToU64 (sretPtr + 0x38#64) .full rb.x13 ∗
      ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
      ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
      ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
      ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
      ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
      ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗
      PolyEncCoreHeap block enc core388) ⊢
      PolyEncoderOwn block (sretPtr + 8#64) .full enc := by
  have hm_all :
      (ptsTo (sretPtr + 0x10#64) .full (sretBytes010_190 rb bbc s250 s360) ∗
        ptsToU64 (sretPtr + 0x190#64) .full rb.x5) =
      (ptsTo ((sretPtr + 8#64) + 8#64) .full core388 ∗
        ptsTo ((sretPtr + 8#64) + 0x18c#64) .full pad4) := by
    have m := merge_pts_off (base := sretPtr) (o1 := 0x10) (o2 := 0x190) (n1 := 384) (n2 := 8)
      (sretBytes010_190 rb bbc s250 s360) (leBytes64 rb.x5)
      (sretBytes010_190_len rb bbc s250 s360 hs250 hs360) (leBytes64_length rb.x5)
    change (ptsTo (sretPtr + BitVec.ofNat 64 0x10) .full _ ∗
      ptsTo (sretPtr + BitVec.ofNat 64 0x190) .full (leBytes64 rb.x5)) = _
    rw [m, hbytes, ptsTo_append (by omega), hcore,
      show sretPtr + BitVec.ofNat 64 0x10 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
      show ((sretPtr + 8#64) + 8#64) + BitVec.ofNat 64 388 = (sretPtr + 8#64) + 0x18c#64 by
        simp only [BitVec.add_assoc]; rfl]
  rw [ptsToU64_split_u32_pad4 (sretPtr + 0x08#64) rb.x18, htag]
  sep_rw [Entails.of_eq (merge_sret_010_190 sretPtr rb bbc s250 s360 hs250 hs360)]
  sep_rw [Entails.of_eq hm_all]
  refine Entails.trans (by sep_perm)
    (repack_polyEncoderOwn block (sretPtr + 8#64) enc
      (leBytes32 ((rb.x18 >>> 32).truncate 32)) core388 pad4
      (add_ofNat_bound hsret (by decide)) (by simp [leBytes32]) hcore hpad4)

theorem pack_polyEncoderTag64_at_000 (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (rb : MachineRegs) (bbc s250 s360 : List (BitVec 8))
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (htag : rb.x20 = polyEncTag64 enc)
    (hbytes : leBytes64 rb.x18 ++ sretBytes010_190 rb bbc s250 s360 = core388 ++ pad4) :
    (ptsToU64 sretPtr .full rb.x20 ∗
      ptsToU64 (sretPtr + 0x08#64) .full rb.x18 ∗
      ptsToU64 (sretPtr + 0x10#64) .full rb.x9 ∗
      ptsToU64 (sretPtr + 0x18#64) .full rb.x12 ∗
      ptsToU64 (sretPtr + 0x20#64) .full rb.x30 ∗
      ptsToU64 (sretPtr + 0x28#64) .full rb.x16 ∗
      ptsToU64 (sretPtr + 0x30#64) .full rb.x7 ∗
      ptsToU64 (sretPtr + 0x38#64) .full rb.x13 ∗
      ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
      ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
      ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
      ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
      ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
      ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
      ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
      ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
      PolyEncCoreHeap block enc core388) ⊢
      PolyEncoderTag64Own block sretPtr .full enc := by
  have hm_all :
      (ptsToU64 (sretPtr + 0x08#64) .full rb.x18 ∗
        ptsTo (sretPtr + 0x10#64) .full (sretBytes010_190 rb bbc s250 s360)) =
      (ptsTo (sretPtr + 8#64) .full core388 ∗ ptsTo (sretPtr + 0x18c#64) .full pad4) := by
    have m := merge_u64_off (base := sretPtr) (o1 := 0x08) (o2 := 0x10) (n2 := 384)
      rb.x18 (sretBytes010_190 rb bbc s250 s360)
      (sretBytes010_190_len rb bbc s250 s360 hs250 hs360)
    rw [m, hbytes, ptsTo_append (by omega), hcore,
      show (sretPtr + BitVec.ofNat 64 0x08) + BitVec.ofNat 64 388 = sretPtr + 0x18c#64 by
        simp only [BitVec.add_assoc]; rfl]
  rw [htag]
  sep_rw [Entails.of_eq (merge_sret_010_190 sretPtr rb bbc s250 s360 hs250 hs360)]
  sep_rw [Entails.of_eq hm_all]
  refine Entails.trans (by sep_perm)
    (repack_polyEncoderTag64 block sretPtr enc core388 pad4 (by omega) hcore hpad4)

theorem pack_polyDecoder_u64Done (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (wCap wPtsN wDone : BitVec 64)
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hmid : mid376.length = 376)
    (hcap : wCap = BitVec.ofNat 64 cap0)
    (hptsN : wPtsN = BitVec.ofNat 64 dec.ptsNeeded)
    (hdone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (ptsToU64 dst .full wCap ∗
      ptsTo (dst + 8#64) .full mid376 ∗
      ptsToU64 (dst + 0x180#64) .full wPtsN ∗
      ptsToU64 (dst + 0x188#64) .full wDone ∗
      PolyDecCoreHeap block dec cap0 mid376) ⊢
      PolyDecoderOwn block dst .full dec := by
  rw [hcap, hptsN, ptsToU64_split_u8_pad7 (dst + 0x188#64) wDone, hdone,
    show (dst + 0x188#64) + 1#64 = dst + 0x189#64 by rw [BitVec.add_assoc]; rfl, sepConj_assoc]
  exact repack_polyDecoderOwn block dst dec cap0 mid376 ((leBytes64 wDone).drop 1)
    hdst hmid (by simp)

end LibsignalBinary.Proofs.Spqr.StatesFromPbPack
