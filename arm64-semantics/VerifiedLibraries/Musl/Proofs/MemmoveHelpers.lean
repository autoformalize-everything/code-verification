/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.Musl.Proofs.Pure.Memmove
public import VerifiedLibraries.Musl.Proofs.ShallowHelpers
import ProofLib.Sep.Tactics

/-!
# Separation-Logic Window & Scratch-Alloca Helpers (`VerifiedLibraries.Musl.Proofs.MemmoveHelpers`)

Internal separation-logic helpers shared by the disjoint (`Memmove`) and overlapping single-buffer
(`MemmoveInBuf`) ProofLib V4 proofs of `compiler_rt.memmove.memmoveFast`:
- `ptsTo_carve_slice` / `ptsTo_carve_u8` / `ptsTo_carve_u32` / `ptsTo_carve_u128`
- `PtsToHole`, `ptsTo_carve_uninit`, `ptsTo_uncarve_write_bupd`, `ptsTo_uncarve_slice_bupd`
- `DstWindow`, `DstWindowHole`, `dstWindow_empty`, `dstWindow_full`,
  `dstWindow_carve_uninit`, `dstWindow_merge_bupd`
- 128-byte local alloca (`ab 0`) address normalization lemmas for the `memmoveFast` scratch spills.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.Pure ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure

public section

theorem ptsTo_carve_slice {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off w : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo addr dq (readSlice bs off w) ∗
       ptsTo (base + BitVec.ofNat 64 (off + w)) dq (bs.drop (off + w))) := by
  have htl : (bs.take off).length = off := by simp; omega
  have hsl : (readSlice bs off w).length = w := readSlice_length hbnd
  have hdl : (bs.drop (off + w)).length = bs.length - (off + w) := List.length_drop
  conv => lhs; rw [split_slice_three hbnd]
  rw [List.append_assoc,
      ptsTo_append (by rw [htl, List.length_append, hsl, hdl]; omega),
      htl,
      ptsTo_append (by rw [hsl, hdl]; omega),
      hsl, bv64_off_add, ← haddr]

theorem ptsTo_carve_u8 {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo addr dq [bs.getD off 0#8] ∗
       ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1))) := by
  rw [ptsTo_carve_slice haddr hbnd hlen, readSlice_one_eq_getD hbnd]

theorem ptsTo_carve_u32 {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo addr dq (leBytes32 (word32OfBytesLE bs off)) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 4)) dq (bs.drop (off + 4))) := by
  rw [ptsTo_carve_slice haddr hbnd hlen]
  unfold readSlice
  rw [← leBytes32_word32OfBytesLE hbnd]

theorem ptsTo_carve_u128 {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo addr dq (leBytes128 (word128OfBytesLE bs off)) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (bs.drop (off + 16))) := by
  rw [ptsTo_carve_slice haddr hbnd hlen]
  unfold readSlice
  rw [← leBytes128_word128OfBytesLE hbnd]

/-- Carved surround of `[off, off + w)` inside `ptsTo base .full bs`. -/
@[expose] def PtsToHole (base : BitVec 64) (bs : List (BitVec 8)) (off w : Nat) : SepProp :=
  ptsTo base .full (bs.take off) ∗
  ptsTo (base + BitVec.ofNat 64 (off + w)) .full (bs.drop (off + w))

theorem ptsTo_carve_uninit (bs : List (BitVec 8)) (off w : Nat) {base addr : BitVec 64}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> (ptsToUninit addr w ∗ PtsToHole base bs off w) := by
  rw [ptsTo_carve_slice haddr hbnd hlen]
  unfold PtsToHole
  have hsl : (readSlice bs off w).length = w := readSlice_length hbnd
  have hu : ptsTo addr .full (readSlice bs off w) ⊢ |==> ptsToUninit addr w := by
    simpa [hsl] using ptsTo_uninit_of_full addr (readSlice bs off w)
  exact Entails.trans (bupd_frame_mid hu) (bupd_mono (by sep_perm))

theorem ptsTo_uncarve_write_bupd (bs newBs : List (BitVec 8)) (off w : Nat)
    {base addr : BitVec 64}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hw : newBs.length = w)
    (hbnd : off + w ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    (ptsTo addr .full newBs ∗ PtsToHole base bs off w) ⊢ |==>
      ptsTo base .full (writeSlice bs off newBs) := by
  refine Entails.trans ?_ (bupd_intro _)
  unfold PtsToHole writeSlice
  have htl : (bs.take off).length = off := by simp; omega
  have hdl : (bs.drop (off + w)).length = bs.length - (off + w) := List.length_drop
  have heq : ptsTo base .full (bs.take off ++ newBs ++ bs.drop (off + newBs.length)) =
      (ptsTo base .full (bs.take off) ∗
       ptsTo addr .full newBs ∗
       ptsTo (base + BitVec.ofNat 64 (off + w)) .full (bs.drop (off + w))) := by
    rw [hw, List.append_assoc,
        ptsTo_append (by rw [htl, List.length_append, hw, hdl]; omega),
        htl,
        ptsTo_append (by rw [hw, hdl]; omega),
        hw, bv64_off_add, ← haddr]
  rw [heq]; sep_perm

theorem ptsTo_uncarve_slice_bupd (bs newBs srcBs : List (BitVec 8)) (off srcOff w : Nat)
    {base addr : BitVec 64}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hnew : newBs = readSlice srcBs srcOff w)
    (hsrc_bnd : srcOff + w ≤ srcBs.length)
    (hbnd : off + w ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    (ptsTo addr .full newBs ∗ PtsToHole base bs off w) ⊢ |==>
      ptsTo base .full (writeSlice bs off (readSlice srcBs srcOff w)) := by
  conv => rhs; rw [← hnew]
  exact ptsTo_uncarve_write_bupd bs newBs off w haddr
    (by rw [hnew]; exact readSlice_length hsrc_bnd) hbnd hlen

/-- Contiguous destination window `[lo, hi)` inside `[0, srcBs.length)` for `zigMemmoveUninitSpec`. -/
@[expose] def DstWindow (dst : BitVec 64) (srcBs : List (BitVec 8)) (lo hi : Nat) : SepProp :=
  ptsToUninit dst lo ∗
  ptsTo (dst + BitVec.ofNat 64 lo) .full (readSlice srcBs lo (hi - lo)) ∗
  ptsToUninit (dst + BitVec.ofNat 64 hi) (srcBs.length - hi)

/-- Carved surround of `[off, off + w)` inside `DstWindow dst srcBs lo hi`. -/
@[expose] def DstWindowHole (dst : BitVec 64) (srcBs : List (BitVec 8))
    (lo hi off w : Nat) : SepProp :=
  ptsToUninit dst (min lo off) ∗
  ptsTo (dst + BitVec.ofNat 64 (min lo off)) .full
    (readSlice srcBs (min lo off) (off - min lo off)) ∗
  ptsTo (dst + BitVec.ofNat 64 (off + w)) .full
    (readSlice srcBs (off + w) (max hi (off + w) - (off + w))) ∗
  ptsToUninit (dst + BitVec.ofNat 64 (max hi (off + w)))
    (srcBs.length - max hi (off + w))

theorem dstWindow_empty (dst : BitVec 64) (srcBs : List (BitVec 8)) {k : Nat}
    (hk : k ≤ srcBs.length) (hlen : srcBs.length ≤ 2 ^ 64) :
    ptsToUninit dst srcBs.length = DstWindow dst srcBs k k := by
  unfold DstWindow
  rw [Nat.sub_self, readSlice_zero_eq, ptsTo_nil, emp_sepConj]
  conv => lhs; rw [show srcBs.length = k + (srcBs.length - k) by omega]
  exact ptsToUninit_add (by omega)

theorem dstWindow_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstWindow dst srcBs 0 srcBs.length = ptsTo dst .full srcBs := by
  unfold DstWindow
  have h0 : (BitVec.ofNat 64 0) = 0#64 := rfl
  rw [ptsToUninit_zero, h0, BitVec.add_zero, Nat.sub_zero, Nat.sub_self,
      ptsToUninit_zero, readSlice_zero_exact rfl, emp_sepConj, sepConj_emp]

theorem dstWindow_carve_uninit (lo hi off w : Nat)
    {dst addr : BitVec 64} {srcBs : List (BitVec 8)}
    (haddr : addr = dst + BitVec.ofNat 64 off)
    (hlo_hi : lo ≤ hi) (hhi_bnd : hi ≤ srcBs.length)
    (hlen64 : srcBs.length ≤ 2 ^ 64)
    (hoff_bnd : off + w ≤ srcBs.length)
    (htouch1 : off ≤ hi) (htouch2 : lo ≤ off + w) :
    DstWindow dst srcBs lo hi ⊢ |==>
      (ptsToUninit addr w ∗ DstWindowHole dst srcBs lo hi off w) := by
  unfold DstWindow DstWindowHole
  let a := max lo off
  let b := min hi (off + w)
  have hab : lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ off ≤ a ∧ b ≤ off + w := by omega
  have hu_left : ptsToUninit dst lo =
      (ptsToUninit dst (min lo off) ∗
       ptsToUninit (dst + BitVec.ofNat 64 (min lo off)) (lo - min lo off)) := by
    conv => lhs; rw [show lo = min lo off + (lo - min lo off) by omega]
    exact ptsToUninit_add (by omega)
  have hu_right : ptsToUninit (dst + BitVec.ofNat 64 hi) (srcBs.length - hi) =
      (ptsToUninit (dst + BitVec.ofNat 64 hi) (max hi (off + w) - hi) ∗
       ptsToUninit (dst + BitVec.ofNat 64 (max hi (off + w)))
         (srcBs.length - max hi (off + w))) := by
    conv => lhs; rw [show srcBs.length - hi =
      (max hi (off + w) - hi) + (srcBs.length - max hi (off + w)) by omega]
    rw [ptsToUninit_add (by omega), bv64_off_add,
        show hi + (max hi (off + w) - hi) = max hi (off + w) by omega]
  have hmid_split : readSlice srcBs lo (hi - lo) =
      readSlice srcBs lo (a - lo) ++
      (readSlice srcBs a (b - a) ++ readSlice srcBs b (hi - b)) := by
    rw [readSlice_split_at (mid := a) (by omega) (by omega),
        readSlice_split_at (lo := a) (mid := b) (hi := hi) (by omega) (by omega)]
  have hl1 : (readSlice srcBs lo (a - lo)).length = a - lo := readSlice_length (by omega)
  have hl2 : (readSlice srcBs a (b - a)).length = b - a := readSlice_length (by omega)
  have hl3 : (readSlice srcBs b (hi - b)).length = hi - b := readSlice_length (by omega)
  have hmid_pts :
      ptsTo (dst + BitVec.ofNat 64 lo) .full (readSlice srcBs lo (hi - lo)) =
      (ptsTo (dst + BitVec.ofNat 64 lo) .full (readSlice srcBs lo (a - lo)) ∗
       ptsTo (dst + BitVec.ofNat 64 a) .full (readSlice srcBs a (b - a)) ∗
       ptsTo (dst + BitVec.ofNat 64 b) .full (readSlice srcBs b (hi - b))) := by
    rw [hmid_split,
        ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega),
        hl1, bv64_off_add, show lo + (a - lo) = a by omega,
        ptsTo_append (by rw [hl2, hl3]; omega),
        hl2, bv64_off_add, show a + (b - a) = b by omega]
  have hleft_eq :
      ptsTo (dst + BitVec.ofNat 64 lo) .full (readSlice srcBs lo (a - lo)) =
      ptsTo (dst + BitVec.ofNat 64 (min lo off)) .full
        (readSlice srcBs (min lo off) (off - min lo off)) := by
    by_cases hle : lo ≤ off
    · rw [Nat.min_eq_left hle, show a = off from Nat.max_eq_right hle]
    · rw [Nat.min_eq_right (by omega), show a = lo from Nat.max_eq_left (by omega)]
      simp only [Nat.sub_self, readSlice_zero_eq, ptsTo_nil]
  have hright_eq :
      ptsTo (dst + BitVec.ofNat 64 b) .full (readSlice srcBs b (hi - b)) =
      ptsTo (dst + BitVec.ofNat 64 (off + w)) .full
        (readSlice srcBs (off + w) (max hi (off + w) - (off + w))) := by
    by_cases hle : off + w ≤ hi
    · rw [Nat.max_eq_left hle, show b = off + w from Nat.min_eq_right hle]
    · rw [Nat.max_eq_right (by omega), show b = hi from Nat.min_eq_left (by omega)]
      simp only [Nat.sub_self, readSlice_zero_eq, ptsTo_nil]
  have hu_l_eq :
      ptsToUninit (dst + BitVec.ofNat 64 (min lo off)) (lo - min lo off) =
      ptsToUninit (dst + BitVec.ofNat 64 off) (a - off) := by
    by_cases hle : lo ≤ off
    · rw [Nat.min_eq_left hle, show a = off from Nat.max_eq_right hle]
      simp only [Nat.sub_self, ptsToUninit_zero]
    · rw [Nat.min_eq_right (by omega), show a = lo from Nat.max_eq_left (by omega)]
  have hu_r_eq :
      ptsToUninit (dst + BitVec.ofNat 64 hi) (max hi (off + w) - hi) =
      ptsToUninit (dst + BitVec.ofNat 64 b) (off + w - b) := by
    by_cases hle : off + w ≤ hi
    · rw [Nat.max_eq_left hle, show b = off + w from Nat.min_eq_right hle]
      simp only [Nat.sub_self, ptsToUninit_zero]
    · rw [Nat.max_eq_right (by omega), show b = hi from Nat.min_eq_left (by omega)]
  have hu_w_merge :
      (ptsToUninit (dst + BitVec.ofNat 64 off) (a - off) ∗
       ptsToUninit (dst + BitVec.ofNat 64 a) (b - a) ∗
       ptsToUninit (dst + BitVec.ofNat 64 b) (off + w - b)) =
      ptsToUninit addr w := by
    rw [haddr]
    symm
    conv => lhs; rw [show w = (a - off) + ((b - a) + (off + w - b)) by omega]
    rw [ptsToUninit_add (by omega), bv64_off_add, show off + (a - off) = a by omega,
        ptsToUninit_add (by omega), bv64_off_add, show a + (b - a) = b by omega]
  rw [hu_left, hmid_pts, hu_right, hleft_eq, hright_eq, hu_l_eq, hu_r_eq]
  have hmid_bupd : ptsTo (dst + BitVec.ofNat 64 a) .full (readSlice srcBs a (b - a)) ⊢
      |==> ptsToUninit (dst + BitVec.ofNat 64 a) (b - a) := by
    simpa [hl2] using ptsTo_uninit_of_full (dst + BitVec.ofNat 64 a) (readSlice srcBs a (b - a))
  let Frame :=
    ptsToUninit dst (min lo off) ∗
    ptsTo (dst + BitVec.ofNat 64 (min lo off)) .full
      (readSlice srcBs (min lo off) (off - min lo off)) ∗
    ptsTo (dst + BitVec.ofNat 64 (off + w)) .full
      (readSlice srcBs (off + w) (max hi (off + w) - (off + w))) ∗
    ptsToUninit (dst + BitVec.ofNat 64 (max hi (off + w)))
      (srcBs.length - max hi (off + w))
  refine Entails.trans
    (Q := emp ∗ ptsTo (dst + BitVec.ofNat 64 a) .full (readSlice srcBs a (b - a)) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 off) (a - off) ∗
       ptsToUninit (dst + BitVec.ofNat 64 b) (off + w - b) ∗ Frame))
    (by dsimp only [Frame]; sep_perm) ?_
  refine Entails.trans (bupd_frame_mid hmid_bupd) ?_
  refine bupd_mono ?_
  refine Entails.trans
    (Q := (ptsToUninit (dst + BitVec.ofNat 64 off) (a - off) ∗
       ptsToUninit (dst + BitVec.ofNat 64 a) (b - a) ∗
       ptsToUninit (dst + BitVec.ofNat 64 b) (off + w - b)) ∗ Frame)
    (by sep_perm) ?_
  rw [hu_w_merge]
  dsimp only [Frame]; exact Entails.rfl

theorem dstWindow_merge (lo hi off w : Nat)
    {dst addr : BitVec 64} {srcBs newBs : List (BitVec 8)}
    (haddr : addr = dst + BitVec.ofNat 64 off) (hnew : newBs = readSlice srcBs off w)
    (_hlo_hi : lo ≤ hi) (hhi_bnd : hi ≤ srcBs.length) (hlen64 : srcBs.length ≤ 2 ^ 64)
    (hoff_bnd : off + w ≤ srcBs.length) (htouch1 : off ≤ hi) (htouch2 : lo ≤ off + w) :
    (ptsTo addr .full newBs ∗ DstWindowHole dst srcBs lo hi off w) ⊢
      DstWindow dst srcBs (min lo off) (max hi (off + w)) := by
  unfold DstWindow DstWindowHole
  rw [haddr, hnew]
  have hl1 : (readSlice srcBs (min lo off) (off - min lo off)).length = off - min lo off :=
    readSlice_length (by omega)
  have hl2 : (readSlice srcBs off w).length = w := readSlice_length hoff_bnd
  have hl3 : (readSlice srcBs (off + w) (max hi (off + w) - (off + w))).length =
      max hi (off + w) - (off + w) :=
    readSlice_length (by omega)
  have hmerge :
      readSlice srcBs (min lo off) (max hi (off + w) - min lo off) =
      readSlice srcBs (min lo off) (off - min lo off) ++
      (readSlice srcBs off w ++
       readSlice srcBs (off + w) (max hi (off + w) - (off + w))) := by
    rw [readSlice_split_at (mid := off) (by omega) (by omega),
        readSlice_split_at (lo := off) (mid := off + w) (by omega) (by omega),
        show off + w - off = w by omega]
  have hpts :
      ptsTo (dst + BitVec.ofNat 64 (min lo off)) .full
        (readSlice srcBs (min lo off) (max hi (off + w) - min lo off)) =
      (ptsTo (dst + BitVec.ofNat 64 (min lo off)) .full
         (readSlice srcBs (min lo off) (off - min lo off)) ∗
       ptsTo (dst + BitVec.ofNat 64 off) .full (readSlice srcBs off w) ∗
       ptsTo (dst + BitVec.ofNat 64 (off + w)) .full
         (readSlice srcBs (off + w) (max hi (off + w) - (off + w)))) := by
    rw [hmerge,
        ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega),
        hl1, bv64_off_add, show min lo off + (off - min lo off) = off by omega,
        ptsTo_append (by rw [hl2, hl3]; omega),
        hl2, bv64_off_add]
  rw [hpts]
  sep_perm

theorem dstWindow_merge_bupd (lo hi off w : Nat)
    {dst addr : BitVec 64} {srcBs newBs : List (BitVec 8)}
    (haddr : addr = dst + BitVec.ofNat 64 off)
    (hnew : newBs = readSlice srcBs off w)
    (_hlo_hi : lo ≤ hi) (hhi_bnd : hi ≤ srcBs.length)
    (hlen64 : srcBs.length ≤ 2 ^ 64)
    (hoff_bnd : off + w ≤ srcBs.length)
    (htouch1 : off ≤ hi) (htouch2 : lo ≤ off + w) :
    (ptsTo addr .full newBs ∗ DstWindowHole dst srcBs lo hi off w) ⊢ |==>
      DstWindow dst srcBs (min lo off) (max hi (off + w)) :=
  Entails.trans (dstWindow_merge lo hi off w haddr hnew _hlo_hi hhi_bnd hlen64 hoff_bnd htouch1 htouch2)
    (bupd_intro _)

/-! ## Scratch-Alloca (`128` B) Normalization Helpers -/

theorem allocaRes_single_128 (ab : AllocaId → BitVec 64) :
    allocaRes [{ size := 128, align := 16 }] ab =
      (⌜(ab 0).toNat ≤ 2 ^ 64 - 128⌝ ∗ ptsToUninit (ab 0) 128) := by
  simp [allocaRes, allocaResAux, sepConj_emp]

theorem alloca128_split_8x16 (base : BitVec 64) :
    ptsToUninit base 128 =
      (ptsToUninit base 16 ∗
       ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 16 ∗
       ptsToUninit (base + 48#64) 16 ∗
       ptsToUninit (base + 64#64) 16 ∗
       ptsToUninit (base + 80#64) 16 ∗
       ptsToUninit (base + 96#64) 16 ∗
       ptsToUninit (base + 112#64) 16) := by
  have h1 : ptsToUninit base 128 = ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 112 :=
    ptsToUninit_add (m := 16) (n := 112) (by decide)
  have h2 : ptsToUninit (base + 16#64) 112 =
      ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 96 := by
    rw [ptsToUninit_add (m := 16) (n := 96) (by decide), BitVec.add_assoc]; rfl
  have h3 : ptsToUninit (base + 32#64) 96 =
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 80 := by
    rw [ptsToUninit_add (m := 16) (n := 80) (by decide), BitVec.add_assoc]; rfl
  have h4 : ptsToUninit (base + 48#64) 80 =
      ptsToUninit (base + 48#64) 16 ∗ ptsToUninit (base + 64#64) 64 := by
    rw [ptsToUninit_add (m := 16) (n := 64) (by decide), BitVec.add_assoc]; rfl
  have h5 : ptsToUninit (base + 64#64) 64 =
      ptsToUninit (base + 64#64) 16 ∗ ptsToUninit (base + 80#64) 48 := by
    rw [ptsToUninit_add (m := 16) (n := 48) (by decide), BitVec.add_assoc]; rfl
  have h6 : ptsToUninit (base + 80#64) 48 =
      ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 96#64) 32 := by
    rw [ptsToUninit_add (m := 16) (n := 32) (by decide), BitVec.add_assoc]; rfl
  have h7 : ptsToUninit (base + 96#64) 32 =
      ptsToUninit (base + 96#64) 16 ∗ ptsToUninit (base + 112#64) 16 := by
    rw [ptsToUninit_add (m := 16) (n := 16) (by decide), BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4, h5, h6, h7]

theorem fp128_add_neg48 (base : BitVec 64) :
    (base + BitVec.ofInt 64 128) + 18446744073709551568#64 = base + 80#64 := by
  rw [BitVec.add_assoc]; rfl

theorem fp128_add_neg32 (base : BitVec 64) :
    (base + BitVec.ofInt 64 128) + 18446744073709551584#64 = base + 96#64 := by
  rw [BitVec.add_assoc]; rfl

theorem base96_add_16 (base : BitVec 64) :
    (base + 96#64) + 16#64 = base + 112#64 := by
  rw [BitVec.add_assoc]; rfl

theorem base_add_ofInt_0 (base : BitVec 64) :
    base + BitVec.ofInt 64 0 = base := by
  change base + 0#64 = base; exact BitVec.add_zero base

theorem base_add_ofInt_32 (base : BitVec 64) :
    base + BitVec.ofInt 64 32 = base + 32#64 := rfl

theorem base_add_ofInt_64 (base : BitVec 64) :
    base + BitVec.ofInt 64 64 = base + 64#64 := rfl

theorem base32_add_16 (base : BitVec 64) :
    (base + 32#64) + 16#64 = base + 48#64 := by
  rw [BitVec.add_assoc]; rfl

/-! ## Shared BitVec & Alignment Arithmetic Helpers -/

theorem bv64_sub_nat {n : BitVec 64} {c : Nat} (hc : c ≤ n.toNat) :
    n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n.toNat - c) := by
  conv => lhs; lhs; rw [bv64_toNat_self n]
  exact bv64_sub_eq_ofNat hc

theorem bv64_lsr1_fin64 {n : BitVec 64} (hn : n.toNat < 64) :
    n >>> 1 = BitVec.ofNat 64 (n.toNat / 2) := by
  conv => lhs; lhs; rw [bv64_toNat_self n]
  exact lsr1_fin64 hn

theorem bv64_lsr1_and4 {n : BitVec 64} (hn : n.toNat < 16) :
    (n >>> 1) &&& 4#64 = BitVec.ofNat 64 (((n.toNat / 2) / 4) * 4) := by
  conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
  exact lsr1_and4_fin16 hn

theorem bv64_lsr1_and16 {n : BitVec 64} (hn : n.toNat < 64) :
    (n >>> 1) &&& 16#64 = BitVec.ofNat 64 (((n.toNat / 2) / 16) * 16) := by
  conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
  exact lsr1_and16_fin64 hn

theorem bv64_add_zero_off (x : BitVec 64) : x = x + BitVec.ofNat 64 0 := by
  change x = x + 0#64; exact (BitVec.add_zero x).symm

theorem bv64_add_neg16 {base : BitVec 64} {off : Nat} (h16 : 16 ≤ off) :
    (base + BitVec.ofNat 64 off) + 18446744073709551600#64 = base + BitVec.ofNat 64 (off - 16) := by
  have hneg : (18446744073709551600#64 : BitVec 64) = -16#64 := by decide
  rw [hneg, ← BitVec.sub_eq_add_neg]; exact bv64_add_sub_ofNat h16

theorem bv64_ofNat_beq_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact hne this

theorem d1_align_down_eq_le {dst : BitVec 64} {n : Nat}
    (hn_ge : 64 ≤ n) (hn_lt : n < 2 ^ 64) (hdst_le : dst.toNat + n ≤ 2 ^ 64) :
    (BitVec.ofNat 64 n + dst) &&& 0xfffffffffffffff0#64 =
      dst + BitVec.ofNat 64 (n - (dst.toNat + n) % 16) := by
  rcases Nat.lt_or_eq_of_le hdst_le with hlt | heq
  · exact d1_align_down_eq hn_ge hlt
  · have hmod : (dst.toNat + n) % 16 = 0 := by rw [heq]
    rw [hmod, Nat.sub_zero]
    have hsum : BitVec.ofNat 64 n + dst = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
          Nat.mod_eq_of_lt hn_lt, Nat.add_comm, heq]
    rw [hsum, BitVec.add_comm, hsum]; decide

theorem ab128_add_neg48 (base : BitVec 64) :
    (base + 128#64) + 18446744073709551568#64 = base + 80#64 := by rw [BitVec.add_assoc]; rfl

theorem ab128_add_neg32 (base : BitVec 64) :
    (base + 128#64) + 18446744073709551584#64 = base + 96#64 := by rw [BitVec.add_assoc]; rfl

theorem ab128_add_neg16 (base : BitVec 64) :
    ((base + 128#64) + 18446744073709551584#64) + 16#64 = base + 112#64 := by
  rw [ab128_add_neg32, BitVec.add_assoc]; rfl

/-! ## Shared 128-Byte Scratch-Alloca Split & Reclaim Helpers -/

theorem uninit128_split_b5 (base : BitVec 64) :
    ptsToUninit base 128 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
       ptsToUninit (base + 64#64) 64) := by
  rw [ptsToUninit_add (addr := base) (m := 16) (n := 112) (by decide),
      ptsToUninit_add (addr := base + 16#64) (m := 16) (n := 96) (by decide),
      show (base + 16#64) + 16#64 = base + 32#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 32#64) (m := 16) (n := 80) (by decide),
      show (base + 32#64) + 16#64 = base + 48#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 48#64) (m := 16) (n := 64) (by decide),
      show (base + 48#64) + 16#64 = base + 64#64 by rw [BitVec.add_assoc]; rfl]

theorem uninit128_split_d1 (base : BitVec 64) :
    ptsToUninit base 128 =
      (ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 64#64) 16 ∗
       (ptsToUninit base 64 ∗ ptsToUninit (base + 96#64) 32)) := by
  rw [ptsToUninit_add (addr := base) (m := 64) (n := 64) (by decide),
      ptsToUninit_add (addr := base + 64#64) (m := 16) (n := 48) (by decide),
      show (base + 64#64) + 16#64 = base + 80#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 80#64) (m := 16) (n := 32) (by decide),
      show (base + 80#64) + 16#64 = base + 96#64 by rw [BitVec.add_assoc]; rfl]
  sep_perm

theorem uninit128_split_d2 (base : BitVec 64) :
    ptsToUninit base 128 =
      (ptsToUninit (base + 96#64) 16 ∗ ptsToUninit (base + 112#64) 16 ∗
       ptsToUninit base 96) := by
  rw [ptsToUninit_add (addr := base) (m := 96) (n := 32) (by decide),
      ptsToUninit_add (addr := base + 96#64) (m := 16) (n := 16) (by decide),
      show (base + 96#64) + 16#64 = base + 112#64 by rw [BitVec.add_assoc]; rfl]
  sep_perm

theorem bupd_ptsTo16 {a : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a 16 := by
  simpa [h] using ptsTo_uninit_of_full a bs

theorem bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

theorem reclaim_2slots_bupd {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} {base : BitVec 64}
    {rest : SepProp}
    (h1 : bs1.length = 16) (h2 : bs2.length = 16)
    (hMerge : (ptsToUninit a1 16 ∗ ptsToUninit a2 16 ∗ rest) = ptsToUninit base 128) :
    (ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ rest) ⊢ |==> ptsToUninit base 128 := by
  rw [← hMerge]
  exact bupd_sep_pair (bupd_ptsTo16 h1) (bupd_sep_pair (bupd_ptsTo16 h2) (bupd_intro _))

theorem reclaim_4slots_bupd {a1 a2 a3 a4 : BitVec 64} {bs1 bs2 bs3 bs4 : List (BitVec 8)}
    {base : BitVec 64} {rest : SepProp}
    (h1 : bs1.length = 16) (h2 : bs2.length = 16)
    (h3 : bs3.length = 16) (h4 : bs4.length = 16)
    (hMerge : (ptsToUninit a1 16 ∗ ptsToUninit a2 16 ∗ ptsToUninit a3 16 ∗ ptsToUninit a4 16 ∗ rest) =
      ptsToUninit base 128) :
    (ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ ptsTo a3 .full bs3 ∗ ptsTo a4 .full bs4 ∗ rest) ⊢
      |==> ptsToUninit base 128 := by
  rw [← hMerge]
  exact bupd_sep_pair (bupd_ptsTo16 h1)
    (bupd_sep_pair (bupd_ptsTo16 h2)
      (bupd_sep_pair (bupd_ptsTo16 h3) (bupd_sep_pair (bupd_ptsTo16 h4) (bupd_intro _))))

/-! ## Shared `Shallow` (`FlatSlab`, `Origins`, `DstWindowState`) Erased WP Steppers -/

/-- Step `Op.load` directly over `interpWorld flatSlabState w ∗ F`. -/
theorem wpOps_load_flatWorld_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mw : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState FlatSlab} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = w.user.base + BitVec.ofNat 64 off)
    (hBnd : off + mw.bytes ≤ w.user.len)
    (hCont : (interpWorld flatSlabState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE mw (readSlice w.user.toBytes off mw.bytes) :: env) k) :
    (interpWorld flatSlabState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load mw addrVar :: rest) env k := by
  simp only [interpWorld, flatSlabState, ipm_atomsep_sepConj] at hCont ⊢
  refine Entails.trans (Q := w.user.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
      (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F)) (by sep_perm) ?_
  refine wpOps_load_slab_erased hAddr hBnd ?_
  exact Entails.trans (by sep_perm) hCont

/-- Step `Op.store` directly over `interpWorld flatSlabState w ∗ F`, updating `w.user` via
    `FlatSlab.writeRange`. -/
theorem wpOps_store_flatWorld_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {w : WorldState FlatSlab} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = w.user.base + BitVec.ofNat 64 off)
    (hBnd : off + mw.bytes ≤ w.user.len)
    (hCont : (interpWorld flatSlabState
        (w.withUser (w.user.writeRange off (Val.encodeLE mw (envGet env valVar)))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld flatSlabState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store mw addrVar valVar :: rest) env k := by
  simp only [interpWorld, flatSlabState, WorldState.withUser, ipm_atomsep_sepConj] at hCont ⊢
  refine Entails.trans (Q := w.user.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
      (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F)) (by sep_perm) ?_
  refine wpOps_store_slab_erased hAddr hBnd ?_
  exact Entails.trans (by sep_perm) hCont

/-- `FlatSlab.writeRange` preserves the `InBufWindow` invariant (via `FlatSlab.toBytes_writeRange`
    and `inBufWindow_write`). -/
theorem flatSlab_toBytes_writeRange_inBufWindow {s : FlatSlab} {bufBytes : List (BitVec 8)}
    {dstOff srcOff lo hi off w : Nat}
    (hBytes : s.toBytes = InBufWindow bufBytes dstOff srcOff lo hi)
    (hLen : s.len = bufBytes.length)
    (hlo_hi : lo ≤ hi) (hdst_hi : dstOff + hi ≤ bufBytes.length)
    (hsrc_hi : srcOff + hi ≤ bufBytes.length)
    (hdst_off : dstOff + off + w ≤ bufBytes.length)
    (hsrc_off : srcOff + off + w ≤ bufBytes.length)
    (htouch1 : off ≤ hi) (htouch2 : lo ≤ off + w) :
    (s.writeRange (dstOff + off) (readSlice bufBytes (srcOff + off) w)).toBytes =
      InBufWindow bufBytes dstOff srcOff (min lo off) (max hi (off + w)) := by
  have hrl : (readSlice bufBytes (srcOff + off) w).length = w := readSlice_length hsrc_off
  rw [s.toBytes_writeRange (dstOff + off) _ (by omega), hBytes]
  exact inBufWindow_write hlo_hi hdst_hi hsrc_hi hdst_off hsrc_off htouch1 htouch2

/-- Shallow user-state descriptor for an in-progress contiguous destination window `[lo, hi)`. -/
structure DstWindowState where
  dst : BitVec 64
  srcBs : List (BitVec 8)
  lo : Nat
  hi : Nat

/-- Separation-logic interpretation of `DstWindowState` as `DstWindow d.dst d.srcBs d.lo d.hi`. -/
@[expose] def dstWindowState : ShallowState DstWindowState SepProp where
  interpState := fun d => DstWindow d.dst d.srcBs d.lo d.hi

theorem resolves_singleImmut {src addr : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {off w : Nat}
    (hAddr : addr = src + BitVec.ofNat 64 off)
    (hBnd : off + w ≤ srcBs.length)
    (hNoWrap : src.toNat + srcBs.length ≤ 2 ^ 64) :
    Resolves (MemState.ofSingleImmut src dq srcBs).origins addr w ⟨0, off, w⟩ :=
  ⟨rfl, ⟨.immut dq, ⟨src, srcBs.length⟩⟩, rfl, hNoWrap, hBnd, hAddr⟩

/-- Step `Op.load` from origin `0` of `MemState.ofSingleImmut src dq srcBs` over
    `interpWorld spec w ∗ F`. -/
theorem wpOps_load_singleImmut_world_erased {S : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spec : ShallowState S SepProp}
    {mw : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState S} {src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} {off : Nat}
    {F : SepProp}
    (hMem : w.mem = MemState.ofSingleImmut src dq srcBs)
    (hAddr : (envGet env addrVar).as64 = src + BitVec.ofNat 64 off)
    (hBnd : off + mw.bytes ≤ srcBs.length)
    (hNoWrap : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hCont : (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE mw (readSlice srcBs off mw.bytes) :: env) k) :
    (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load mw addrVar :: rest) env k := by
  have ho : w.mem.origins[0]? = some (some ⟨.immut dq, ⟨src, srcBs.length⟩⟩) := by
    rw [hMem]; rfl
  have hres : Resolves w.mem.origins (envGet env addrVar).as64 mw.bytes ⟨0, off, mw.bytes⟩ := by
    rw [hMem]; exact resolves_singleImmut hAddr hBnd hNoWrap
  have hws : w.mem.WellSized := by rw [hMem]; exact MemState.wellSized_ofSingleImmut src dq srcBs
  refine wpOps_load_world_erased (s := ⟨0, off, mw.bytes⟩) ho hres hws ?_
  have hRead : w.mem.readSlice ⟨0, off, mw.bytes⟩ = readSlice srcBs off mw.bytes := by
    rw [hMem]; rfl
  rw [hRead]; exact hCont

/-- Step `Op.store` into `DstWindow` over `interpWorld dstWindowState w ∗ F`. -/
theorem wpOps_store_dstWindow_world_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {w : WorldState DstWindowState} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = w.user.dst + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE mw (envGet env valVar) = readSlice w.user.srcBs off mw.bytes)
    (hlo_hi : w.user.lo ≤ w.user.hi)
    (hhi_bnd : w.user.hi ≤ w.user.srcBs.length)
    (hlen64 : w.user.srcBs.length ≤ 2 ^ 64)
    (hoff_bnd : off + mw.bytes ≤ w.user.srcBs.length)
    (htouch1 : off ≤ w.user.hi)
    (htouch2 : w.user.lo ≤ off + mw.bytes)
    (hCont : (interpWorld dstWindowState
        (w.withUser { w.user with lo := min w.user.lo off, hi := max w.user.hi (off + mw.bytes) }) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld dstWindowState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store mw addrVar valVar :: rest) env k := by
  let a := w.user.dst + BitVec.ofNat 64 off
  let R := interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F
  simp only [interpWorld, dstWindowState, WorldState.withUser, ipm_atomsep_sepConj] at hCont ⊢
  refine wpOps_store_bupd_erased (A := arm64V4Arch) (a := a)
    (F := DstWindowHole w.user.dst w.user.srcBs w.user.lo w.user.hi off mw.bytes ∗ R) hAddr ?_ ?_
  · change ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
      DstWindow w.user.dst w.user.srcBs w.user.lo w.user.hi) ∗ F) ⊢
      |==> (ptsToUninit a mw.bytes ∗
        (DstWindowHole w.user.dst w.user.srcBs w.user.lo w.user.hi off mw.bytes ∗ R))
    refine Entails.trans (Q := DstWindow w.user.dst w.user.srcBs w.user.lo w.user.hi ∗ R)
      (by dsimp only [R]; sep_perm) ?_
    refine Entails.trans
      (sepConj_mono (dstWindow_carve_uninit w.user.lo w.user.hi off mw.bytes rfl hlo_hi hhi_bnd
        hlen64 hoff_bnd htouch1 htouch2) (bupd_intro R)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  · change (ptsTo a .full (Val.encodeLE mw (envGet env valVar)) ∗
      (DstWindowHole w.user.dst w.user.srcBs w.user.lo w.user.hi off mw.bytes ∗ R)) ⊢ _
    refine Entails.trans
      (Q := (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
        DstWindow w.user.dst w.user.srcBs (min w.user.lo off) (max w.user.hi (off + mw.bytes))) ∗ F)
      ?_ hCont
    refine Entails.trans
      (Q := (ptsTo a .full (Val.encodeLE mw (envGet env valVar)) ∗
        DstWindowHole w.user.dst w.user.srcBs w.user.lo w.user.hi off mw.bytes) ∗ R)
      (by sep_perm) ?_
    refine Entails.trans
      (sepConj_mono (dstWindow_merge w.user.lo w.user.hi off mw.bytes rfl hVal hlo_hi hhi_bnd
        hlen64 hoff_bnd htouch1 htouch2) Entails.rfl) ?_
    dsimp only [R]; sep_perm

/-- Step a 16-byte scratch spill store into `ptsToUninit a 16` carried inside frame `F`. -/
theorem wpOps_store_uninit16_frame_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {W Q R : SepProp} {a : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (W ∗ (Q ∗ (ptsTo a .full (Val.encodeLE .w128 (envGet env valVar)) ∗ R))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (W ∗ ((ptsToUninit a 16 ∗ Q) ∗ R)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (F := W ∗ Q ∗ R)
    (by change (W ∗ ((ptsToUninit a 16 ∗ Q) ∗ R)) = (ptsToUninit a 16 ∗ (W ∗ Q ∗ R)); sep_perm)
    hAddr ?_
  change (ptsTo a .full (Val.encodeLE .w128 (envGet env valVar)) ∗ (W ∗ Q ∗ R)) ⊢ _
  exact Entails.trans (by sep_perm) hCont

/-- Step a 16-byte scratch spill reload from `ptsTo a .full bs` carried inside frame `F`. -/
theorem wpOps_load_ptsTo16_frame_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {W Q R : SepProp} {a : BitVec 64} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = a) (hLen : bs.length = 16)
    (hCont : (W ∗ (Q ∗ (ptsTo a .full bs ∗ R))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE .w128 bs :: env) k) :
    (W ∗ ((ptsTo a .full bs ∗ Q) ∗ R)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w128 addrVar :: rest) env k := by
  refine wpOps_load_ptsTo_pulled_erased (A := arm64V4Arch) (F := W ∗ Q ∗ R)
    (by change (W ∗ ((ptsTo a .full bs ∗ Q) ∗ R)) = (ptsTo a .full bs ∗ (W ∗ Q ∗ R)); sep_perm)
    rfl hAddr hLen ?_
  exact Entails.trans (by sep_perm) hCont

/-- Argument-indexed variant of `abiCallOk_of_regionLiftTerm_noTpidr`: allows the `RegionLiftTerm`
    precondition to pin `args' = args` when `callSpec.post args rets` depends on `args`. -/
theorem abiCallOk_of_regionLiftTerm_noTpidr_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {callSpec : V4CallSpec SepProp}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : WorldState U, ⌜pre args ab args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre args ab) exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => ?_
  refine Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

end

/-- Reduce a closed `Nat` expression (`VarId` / `BlockId`) to a literal `Nat`. -/
private meta def reduceNatExpr (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let r ← Lean.Meta.withTransparency .default <| Lean.Meta.reduce e (skipTypes := true) (skipProofs := true)
  if let some n := r.nat? then pure (Lean.mkNatLit n) else pure r

/-- Reduce a closed `List Nat` expression (`List VarId`) to literal `Nat`s. -/
private meta partial def reduceNatListExpr (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let w ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf e
  if w.isAppOfArity ``List.cons 3 then
    let hd ← reduceNatExpr w.getAppArgs[1]!
    let tl ← reduceNatListExpr w.getAppArgs[2]!
    pure (Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``Nat) hd tl)
  else
    pure w

/-- Reduce a single `Op` constructor and its `VarId` indices without unfolding `BitVec` literals. -/
private meta def reduceOpExpr (op : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let w ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf op
  let a := w.getAppArgs
  match w.getAppFn.constName? with
  | some ``ProofLib.V4.Op.pure =>
    let pop0 ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf a[0]!
    let pop ← match pop0.getAppFn.constName? with
      | some ``ProofLib.V4.CorePureOp.cmp =>
        let pa := pop0.getAppArgs
        let pred ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf pa[0]!
        let w ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf pa[1]!
        pure (Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.CorePureOp.cmp) pred w)
      | _ => pure pop0
    let vs ← reduceNatListExpr a[1]!
    pure (Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.Op.pure) pop vs)
  | some ``ProofLib.V4.Op.load =>
    pure (Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.Op.load) a[0]! (← reduceNatExpr a[1]!))
  | some ``ProofLib.V4.Op.store =>
    pure (Lean.mkApp3 (Lean.mkConst ``ProofLib.V4.Op.store) a[0]! (← reduceNatExpr a[1]!) (← reduceNatExpr a[2]!))
  | _ => pure w

/-- Reduce a closed `List Op` spine without unfolding `BitVec` literals inside `Op.pure (.const ...)`. -/
private meta partial def reduceOpListExpr (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let w ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf e
  if w.isAppOfArity ``List.cons 3 then
    let hd ← reduceOpExpr w.getAppArgs[1]!
    let tl ← reduceOpListExpr w.getAppArgs[2]!
    pure (Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``ProofLib.V4.Op) hd tl)
  else
    pure w

/-- Reduce a closed `Term` constructor and its `BlockId`/`VarId` indices. -/
private meta def reduceTermExpr (t : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let w ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf t
  let a := w.getAppArgs
  match w.getAppFn.constName? with
  | some ``ProofLib.V4.Term.br =>
    pure (Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.Term.br) (← reduceNatExpr a[0]!) (← reduceNatListExpr a[1]!))
  | some ``ProofLib.V4.Term.condBr =>
    pure (Lean.mkAppN (Lean.mkConst ``ProofLib.V4.Term.condBr)
      #[← reduceNatExpr a[0]!, ← reduceNatExpr a[1]!, ← reduceNatListExpr a[2]!,
        ← reduceNatExpr a[3]!, ← reduceNatListExpr a[4]!])
  | some ``ProofLib.V4.Term.ret =>
    pure (Lean.mkApp (Lean.mkConst ``ProofLib.V4.Term.ret) (← reduceNatListExpr a[0]!))
  | _ => pure w

/-- Structurally reduce a closed `V4Block` (`L2.dceBlock` / `VarId` `Nat.add`) while preserving
    `BitVec` literals intact so `wp_erased_pure` and `wp_erased_term` step cleanly in `O(N)` time. -/
private meta def reduceV4BlockExpr (blk : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let w ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf blk
  let paramsRed ← Lean.Meta.withTransparency .default <|
    Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Block.params) w)
  let opsRed ← reduceOpListExpr (Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Block.ops) w)
  let termRed ← reduceTermExpr (Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Block.term) w)
  let blkRed := Lean.mkApp3 (Lean.mkConst ``ProofLib.V4.V4Block.mk) paramsRed opsRed termRed
  pure (blkRed, opsRed, termRed)

public section

syntax (name := v4EnterL2Stx) "v4_enter_l2" : tactic
syntax (name := v4RegionSingleL2Stx) "v4_region_single_l2" : tactic

end

/-- Enter `wpBlockTerm` on an `L2.raiseFn`-defined `V4Fn` by reducing `fn.blocks[blkId]?` to a
    literal `V4Block` with reduced `ops` and `term` before applying `wpBlockTerm_enter_erased`. -/
@[tactic v4EnterL2Stx]
public meta def evalV4EnterL2 : Lean.Elab.Tactic.Tactic := fun _ => do
  let some (ops, lhs, rhs0) ← ProofLib.V4.Tactics.normalizeGoalToIpmEntails
    | Lean.throwError "v4_enter_l2: goal is not an Entails"
  let g ← Lean.Elab.Tactic.getMainGoal
  let rhs := (← g.withContext <| Lean.Meta.whnfR rhs0.consumeMData).consumeMData
  let args := rhs.getAppArgs
  match rhs.getAppFn.constName? with
  | some ``ProofLib.V4.wpBlockTerm =>
    let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
    let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
    let tailPost := args[8]!; let onExit := args[9]!; let blkId := args[10]!; let blkArgs := args[11]!
    let mv ← g.withContext do
      let blocksExpr := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Fn.blocks) fnExpr
      let lookupExpr ← Lean.Meta.mkAppM ``GetElem?.getElem? #[blocksExpr, blkId]
      let lookupWhnf ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf lookupExpr
      if !lookupWhnf.isAppOfArity ``Option.some 2 then
        Lean.throwError "v4_enter_l2: block lookup did not reduce to `some blk`"
      let (blkRed, opsRed, termRed) ← reduceV4BlockExpr lookupWhnf.getAppArgs[1]!
      let someBlk := Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``ProofLib.V4.V4Block) blkRed
      let hBlk ← Lean.Meta.mkEqRefl someBlk
      let valTy := Lean.mkConst ``ProofLib.V4.Val
      let revArgs := Lean.mkApp2 (Lean.mkConst ``List.reverse [0]) valTy blkArgs
      let jumpFn := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpBlockTerm)
        #[ops.propTy, arch, Lean.mkConst ``ProofLib.V4.LeakModel.erased,
          envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
      let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
      let kExpr := Lean.Expr.lam `env' listValTy
        (Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpTerm)
          #[ops.propTy, arch, Lean.mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, blkId, jumpFn, post, tailPost, termRed, Lean.Expr.bvar 0])
        .default
      let bodyWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
        #[ops.propTy, arch, Lean.mkConst ``ProofLib.V4.LeakModel.erased,
          envCtx, cfg, ab, onExit, opsRed, revArgs, kExpr]
      let mv ← Lean.Meta.mkFreshExprMVar
        (Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic lhs bodyWp)
      let pf := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased)
        #[ops.propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit,
          blkId, blkRed, blkArgs, lhs, hBlk, mv]
      g.assign pf
      pure mv.mvarId!
    Lean.Elab.Tactic.replaceMainGoal [mv]
    Lean.Elab.Tactic.evalTactic
      (← `(tactic| simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]))
    ProofLib.V4.Tactics.denormalizeCurrentGoals
  | _ => Lean.throwError "v4_enter_l2: expected wpBlockTerm"

/-- Apply `regionLiftTerm_single_erased` with a fully reduced literal `V4Block` for `L2.raiseFn`
    functions, eliminating unevaluated `L2.dceBlock` / `0 + 1` `VarId` wrappers. -/
@[tactic v4RegionSingleL2Stx]
public meta def evalV4RegionSingleL2 : Lean.Elab.Tactic.Tactic := fun _ => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let gType := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let gWhnf := (← g.withContext <| Lean.Meta.whnfR gType).consumeMData
  if !gWhnf.isAppOf ``ProofLib.V4.Shallow.RegionLiftTerm then
    Lean.throwError "v4_region_single_l2: expected RegionLiftTerm goal"
  let args := gWhnf.getAppArgs
  let S := args[0]!; let envCtx := args[4]!; let cfg := args[5]!
  let fnExpr := args[6]!; let ab := args[7]!; let post := args[8]!
  let tailPost := args[9]!; let onExit := args[10]!; let spec := args[11]!
  let rvExpr := args[12]!; let pre := args[13]!; let exitPost := args[14]!
  let mv ← g.withContext do
    let blkIdExpr := Lean.mkApp (Lean.mkConst ``ProofLib.V4.Shallow.RegionView.entry) rvExpr
    let blocksExpr := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Fn.blocks) fnExpr
    let lookupExpr ← Lean.Meta.mkAppM ``GetElem?.getElem? #[blocksExpr, blkIdExpr]
    let lookupWhnf ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf lookupExpr
    if !lookupWhnf.isAppOfArity ``Option.some 2 then
      Lean.throwError "v4_region_single_l2: block lookup did not reduce to `some blk`"
    let (blkRed, _, _) ← reduceV4BlockExpr lookupWhnf.getAppArgs[1]!
    let someBlk := Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``ProofLib.V4.V4Block) blkRed
    let hBlk ← Lean.Meta.mkEqRefl someBlk
    let lemmaTy ← Lean.Meta.inferType (Lean.mkAppN (Lean.mkConst ``VerifiedLibraries.Musl.Proofs.regionLiftTerm_single_erased)
      #[S, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, spec, rvExpr, blkRed, pre, exitPost, hBlk])
    let .forallE _ stepTy _ _ := lemmaTy
      | Lean.throwError "v4_region_single_l2: unexpected lemma type"
    let mv ← Lean.Meta.mkFreshExprMVar stepTy
    let pf := Lean.mkAppN (Lean.mkConst ``VerifiedLibraries.Musl.Proofs.regionLiftTerm_single_erased)
      #[S, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, spec, rvExpr, blkRed, pre, exitPost, hBlk, mv]
    g.assign pf
    pure mv.mvarId!
  Lean.Elab.Tactic.replaceMainGoal [mv]

end VerifiedLibraries.Musl.Proofs
