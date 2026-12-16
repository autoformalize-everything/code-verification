/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
import ProofLib.BV.BitOpsEval

/-!
# Pure Span Specifications & 256-Bit Bitset Lemmas (`VerifiedLibraries.MuslRust.Proofs.Strings.StrSpanPure`)

Shared pure definitions (`bytesCspn`, `bytesSpn`, `strcspnSpec`, `strspnSpec`) and
256-bit stack-bitset / byte-slice helpers used by `StrCspn` and `StrSpan`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- Length of the initial segment of `s` consisting entirely of bytes NOT in `rej`. -/
@[expose] def bytesCspn : List (BitVec 8) → List (BitVec 8) → Nat
  | [], _ => 0
  | b :: rest, rej => if b ∈ rej then 0 else 1 + bytesCspn rest rej

/-- Length of the initial segment of `s` consisting entirely of bytes IN `acc`. -/
@[expose] def bytesSpn : List (BitVec 8) → List (BitVec 8) → Nat
  | [], _ => 0
  | b :: rest, acc => if b ∈ acc then 1 + bytesSpn rest acc else 0

/-- `AbiSpec` for `strcspn(s, rej) -> size_t`. -/
@[expose] def strcspnSpec (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (s sPad r rPad : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = rPtr ∧ s.length < 2 ^ 64 ∧ r.length < 2 ^ 64⌝ ∗
    cstrPaddedPtsTo sPtr dqS s sPad ∗
    cstrPtsTo rPtr dqR r rPad
  post _ rb' :=
    ⌜rb'.x0 = BitVec.ofNat 64 (bytesCspn s r)⌝ ∗
    cstrPaddedPtsTo sPtr dqS s sPad ∗
    cstrPtsTo rPtr dqR r rPad

/-- `AbiSpec` for `strspn(s, acc) -> size_t`. -/
@[expose] def strspnSpec (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac)
    (s sPad a aPad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = aPtr ∧ s.length < 2 ^ 64 ∧ a.length < 2 ^ 64⌝ ∗
    cstrPtsTo sPtr dqS s sPad ∗
    cstrPtsTo aPtr dqA a aPad
  post _ rb' :=
    ⌜rb'.x0 = BitVec.ofNat 64 (bytesSpn s a)⌝ ∗
    cstrPtsTo sPtr dqS s sPad ∗
    cstrPtsTo aPtr dqA a aPad

/-- 256-bit bitset encoded as 4 little-endian 64-bit words in a 32-byte list. -/
@[expose] def bitsetHas (bs : List (BitVec 8)) (b : BitVec 8) : Bool :=
  ((word64OfBytesLE bs (8 * (b.toNat / 64))) >>> (b.toNat % 64))[0]

theorem bytesCspn_nil_rej (s : List (BitVec 8)) : bytesCspn s [] = s.length := by
  induction s with
  | nil => rfl
  | cons b rest ih => simp [bytesCspn, ih, Nat.add_comm]

theorem bytesFindIdx_none_of_not_mem (s : List (BitVec 8)) (c : BitVec 8) (h : c ∉ s) :
    bytesFindIdx s c = none := by
  suffices ∀ (k : Nat), bytesFindIdx.go c k s = none by exact this 0
  induction s with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro k
    have hne : b ≠ c := fun heq => h (heq ▸ List.mem_cons_self)
    have hrest : c ∉ rest := fun hm => h (List.mem_cons_of_mem b hm)
    simp only [bytesFindIdx.go, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest (k + 1)

theorem bytesCspn_singleton_eq_findIdx (s : List (BitVec 8)) (c : BitVec 8) :
    bytesCspn s [c] = match bytesFindIdx s c with | some idx => idx | none => s.length := by
  suffices ∀ (k : Nat), bytesCspn s [c] + k =
      match bytesFindIdx.go c k s with | some idx => idx | none => k + s.length by
    simpa [bytesFindIdx] using this 0
  induction s with
  | nil => intro k; simp [bytesCspn, bytesFindIdx.go]
  | cons b rest ih =>
    intro k
    simp only [bytesCspn, bytesFindIdx.go, List.mem_singleton]
    by_cases h : b = c
    · subst h; simp
    · have hne : (b == c) = false := beq_eq_false_iff_ne.mpr h
      simp only [h, ↓reduceIte, hne, Bool.false_eq_true]
      have h1 := ih (k + 1)
      cases hgo : bytesFindIdx.go c (k + 1) rest with
      | some idx => simp only [hgo] at h1; change 1 + bytesCspn rest [c] + k = idx; omega
      | none => rw [hgo] at h1; change bytesCspn rest [c] + (k + 1) = k + 1 + rest.length at h1; change 1 + bytesCspn rest [c] + k = k + (rest.length + 1); omega

theorem bytesSpn_nil_acc (s : List (BitVec 8)) : bytesSpn s [] = 0 := by
  cases s <;> rfl

theorem bytesCspn_drop_step {s rej : List (BitVec 8)} {i : Nat} (hi : i < s.length) :
    bytesCspn (s.drop i) rej =
      if s[i] ∈ rej then 0 else 1 + bytesCspn (s.drop (i + 1)) rej := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem bytesSpn_drop_step {s acc : List (BitVec 8)} {i : Nat} (hi : i < s.length) :
    bytesSpn (s.drop i) acc =
      if s[i] ∈ acc then 1 + bytesSpn (s.drop (i + 1)) acc else 0 := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem bytesCspn_drop_end {s rej : List (BitVec 8)} :
    bytesCspn (s.drop s.length) rej = 0 := by
  simp [bytesCspn]

theorem bytesSpn_drop_end {s acc : List (BitVec 8)} :
    bytesSpn (s.drop s.length) acc = 0 := by
  simp [bytesSpn]

theorem mem_take_succ {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) (c : α) :
    (c ∈ xs.take (i + 1)) ↔ (c = xs[i] ∨ c ∈ xs.take i) := by
  rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, or_comm]

theorem bitsetHas_zero (b : BitVec 8) :
    bitsetHas (List.replicate 32 0#8) b = false := by
  unfold bitsetHas
  rw [word64OfBytesLE_replicate_zero]; simp

theorem ubfx_6_2_byte (b : BitVec 8) :
    ((BitVec.zeroExtend 64 b >>> 6).setWidth 2).setWidth 64 = BitVec.ofNat 64 (b.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem leBytes64_len (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

theorem word64_eq_readSlice (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    word64OfBytesLE bs off = word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 := by
  rw [← AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h,
    AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem bitsetHas_update (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (b : BitVec 8) :
    let w := b.toNat / 64
    let newW := word64OfBytesLE bs (8 * w) ||| (1#64 <<< (b.toNat % 64))
    let bs' := AtomSep.Pure.writeSlice bs (8 * w) (leBytes64 newW)
    bs'.length = 32 ∧
      ∀ c : BitVec 8, bitsetHas bs' c = ((c == b) || bitsetHas bs c) := by
  intro w newW bs'
  have hw : w < 4 := by have := b.isLt; omega
  have hfit : 8 * w + (leBytes64 newW).length ≤ bs.length := by
    rw [leBytes64_len, hlen]; omega
  have hlen' : bs'.length = 32 := by
    have := AtomSep.Pure.writeSlice_length (bs := bs) (off := 8 * w) (patch := leBytes64 newW) hfit
    simpa [bs', hlen] using this
  refine ⟨hlen', fun c => ?_⟩
  have hcw : c.toNat / 64 < 4 := by have := c.isLt; omega
  unfold bitsetHas
  by_cases hsame : c.toNat / 64 = w
  · rw [hsame]
    have hread : word64OfBytesLE bs' (8 * w) = newW := by
      have hslice : AtomSep.Pure.readSlice bs' (8 * w) 8 = leBytes64 newW := by
        have := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := 8 * w)
          (patch := leBytes64 newW) hfit
        simpa [bs', leBytes64_len] using this
      rw [word64_eq_readSlice bs' (8 * w) (by omega), hslice, AtomSep.Pure.word64OfBytesLE_leBytes64]
    rw [hread]
    dsimp only [newW]
    have hltc : c.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Nat.add_zero]
    by_cases hmod : c.toNat % 64 = b.toNat % 64
    · have hceq : c = b := BitVec.eq_of_toNat_eq (by omega)
      subst hceq; simp [hltc]
    · have hcne : (c == b) = false := beq_eq_false_iff_ne.mpr (fun heq => hmod (by rw [heq]))
      rw [hcne, Bool.false_or]
      by_cases hge : b.toNat % 64 ≤ c.toNat % 64
      · have hpos : 0 < c.toNat % 64 - b.toNat % 64 := by omega
        have h1 : (1#64 : BitVec 64).getLsbD (c.toNat % 64 - b.toNat % 64) = false := by
          simp [BitVec.getLsbD_one, Nat.ne_of_gt hpos]
        simp [hltc, h1]
      · simp [hltc, hge]
  · have hcne : (c == b) = false := beq_eq_false_iff_ne.mpr (fun heq => hsame (by rw [heq]))
    rw [hcne, Bool.false_or]
    have hdisj : 8 * (c.toNat / 64) + 8 ≤ 8 * w ∨ 8 * w + (leBytes64 newW).length ≤ 8 * (c.toNat / 64) := by
      rw [leBytes64_len]; omega
    have hread : word64OfBytesLE bs' (8 * (c.toNat / 64)) = word64OfBytesLE bs (8 * (c.toNat / 64)) := by
      rw [word64_eq_readSlice bs' (8 * (c.toNat / 64)) (by omega),
        word64_eq_readSlice bs (8 * (c.toNat / 64)) (by omega)]
      have hslice := AtomSep.Pure.readSlice_writeSlice_disjoint (bs := bs) (wOff := 8 * w)
        (patch := leBytes64 newW) (rOff := 8 * (c.toNat / 64)) (rLen := 8) hfit hdisj
      rw [hslice]
    rw [hread]

theorem lsl_shift_addr (w : Nat) :
    (BitVec.ofNat 64 w <<< (3 : Nat)) = BitVec.ofNat 64 (8 * w) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem readSlice1_cstr {s pad : List (BitVec 8)} {i : Nat} (hi : i ≤ s.length) :
    (AtomSep.Pure.readSlice (s ++ [0#8] ++ pad) i 1).getD 0 0#8 =
      if h : i < s.length then s[i] else 0#8 := by
  have hlt : i < (s ++ [0#8] ++ pad).length := by simp; omega
  have hdrop : (s ++ [0#8] ++ pad).drop i = (s ++ [0#8] ++ pad)[i] :: (s ++ [0#8] ++ pad).drop (i + 1) :=
    List.drop_eq_getElem_cons hlt
  simp only [AtomSep.Pure.readSlice, hdrop, List.take_succ_cons, List.take_zero, List.getD_cons_zero]
  by_cases h : i < s.length
  · simp [h, List.getElem_append_left]
  · have heq : i = s.length := by omega
    subst heq
    simp [List.getElem_append_right]

theorem bf_ubfm_6_2 (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 6 7 = ((src >>> 6).setWidth 2).setWidth 64 :=
  AtomSep.BV.evalBitfield_W64_UBFM_ubfx dst src 6 7 2 (by decide) (by decide) (by decide)

theorem bv8_eq_zero_of_zext64 {b : BitVec 8} (h : BitVec.zeroExtend 64 b = 0#64) : b = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have hlt := b.isLt
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth] at h1
  have hz : (0#64 : BitVec 64).toNat = 0 := by decide
  rw [hz] at h1
  have hz8 : (0#8 : BitVec 8).toNat = 0 := by decide
  rw [hz8]; omega

theorem bv8_eq_zero_of_trunc32_zext64 {b : BitVec 8}
    (h : BitVec.truncate 32 (BitVec.zeroExtend 64 b) = 0#32) : b = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have hlt := b.isLt
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h1
  have hz : (0#32 : BitVec 32).toNat = 0 := by decide
  rw [hz] at h1
  have hz8 : (0#8 : BitVec 8).toNat = 0 := by decide
  rw [hz8]; omega

theorem bv8_eq_of_zext32_eq {a b : BitVec 8}
    (h : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at h1
  omega

theorem toNat_zext64_mod64 (b : BitVec 8) :
    (BitVec.zeroExtend 64 b).toNat % 64 = b.toNat % 64 := by
  have hb := b.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]

theorem getLsbD_zero_trunc32_shr (w : BitVec 64) (b : BitVec 8) :
    (BitVec.truncate 32 (w >>> ((BitVec.zeroExtend 64 b).toNat % 64))).getLsbD 0 =
      (w >>> (b.toNat % 64))[0] := by
  rw [toNat_zext64_mod64]
  simp [BitVec.truncate, BitVec.getLsbD_eq_getElem]

end

end VerifiedLibraries.MuslRust
