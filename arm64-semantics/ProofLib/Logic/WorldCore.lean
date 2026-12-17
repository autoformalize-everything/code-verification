/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Pure.Bytes
public import ProofLib.IPM.Memory
public import ProofLib.Logic.SepPropCore

/-!
# Architecture-Neutral Typed Scalar Memory Assertions & Stack Ownership (`ProofLib.Logic.WorldCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Provides little-endian byte-length/splitting lemmas, typed little-endian scalar cell
  splitting/combining lemmas over `[AtomSep.IPM.IpmLogic Prop_]` (`ptsToU8G`..`ptsToU128G`), and
  downward-growing stack ownership (`StackBelowG`) with propositional splitting, prologue
  allocation, and epilogue deallocation laws.
-/

public section

set_option autoImplicit false

namespace AtomSep

open AsmCore AtomSep.IPM

/-! ## Little-Endian Byte Length & Word Round-Trip Lemmas -/

/-- Little-endian 16-bit byte encoding (`leBytes16`) always has length 2. -/
@[simp] theorem length_leBytes16 (v : BitVec 16) : (AsmCore.leBytes16 v).length = 2 := rfl
/-- Little-endian 32-bit byte encoding (`leBytes32`) always has length 4. -/
@[simp] theorem length_leBytes32 (v : BitVec 32) : (AsmCore.leBytes32 v).length = 4 := rfl
/-- Little-endian 64-bit byte encoding (`leBytes64`) always has length 8. -/
@[simp] theorem length_leBytes64 (v : BitVec 64) : (AsmCore.leBytes64 v).length = 8 := rfl
/-- Little-endian 128-bit byte encoding (`leBytes128`) always has length 16. -/
@[simp] theorem length_leBytes128 (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl

export AtomSep.Pure (
  word16OfBytesLE_leBytes16
  word32OfBytesLE_leBytes32
  word64OfBytesLE_leBytes64
  word128OfBytesLE_leBytes128
)

/-- Split a 64-bit little-endian encoding (`leBytes64`) into low and high 32-bit halves (`leBytes32`). -/
theorem leBytes64_eq_append32 (v : BitVec 64) :
    AsmCore.leBytes64 v =
      AsmCore.leBytes32 (v.extractLsb' 0 32) ++ AsmCore.leBytes32 (v.extractLsb' 32 32) := by
  unfold AsmCore.leBytes64 AsmCore.leBytes32
  have hex (off1 off2 : Nat) (h : off2 + 8 ≤ 32) :
      (v.extractLsb' off1 32).extractLsb' off2 8 = v.extractLsb' (off1 + off2) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi32 : off2 + i < 32 := by omega
    simp [hi, hi32, Nat.add_assoc]
  rw [hex 0 0 (by omega), hex 0 8 (by omega), hex 0 16 (by omega), hex 0 24 (by omega),
      hex 32 0 (by omega), hex 32 8 (by omega), hex 32 16 (by omega), hex 32 24 (by omega)]
  rfl

/-! ## Generic Typed Little-Endian Scalar Memory Lemmas -/

export AtomSep.IPM (
  ptsToU8G
  ptsToU16G
  ptsToU32G
  ptsToU64G
  ptsToU128G
)

section GenericWorld

variable {Prop_ : Type} [L : IpmLogic Prop_]

instance instIsPersistentPtsToU8GDiscarded (addr : BitVec 64) (v : BitVec 8) :
    IsPersistent (L := L) (ptsToU8G (L := L) addr .discarded v) :=
  instIsPersistentPtsToDiscarded addr [v]

instance instIsPersistentPtsToU16GDiscarded (addr : BitVec 64) (v : BitVec 16) :
    IsPersistent (L := L) (ptsToU16G (L := L) addr .discarded v) :=
  instIsPersistentPtsToDiscarded addr (AsmCore.leBytes16 v)

instance instIsPersistentPtsToU32GDiscarded (addr : BitVec 64) (v : BitVec 32) :
    IsPersistent (L := L) (ptsToU32G (L := L) addr .discarded v) :=
  instIsPersistentPtsToDiscarded addr (AsmCore.leBytes32 v)

instance instIsPersistentPtsToU64GDiscarded (addr : BitVec 64) (v : BitVec 64) :
    IsPersistent (L := L) (ptsToU64G (L := L) addr .discarded v) :=
  instIsPersistentPtsToDiscarded addr (AsmCore.leBytes64 v)

instance instIsPersistentPtsToU128GDiscarded (addr : BitVec 64) (v : BitVec 128) :
    IsPersistent (L := L) (ptsToU128G (L := L) addr .discarded v) :=
  instIsPersistentPtsToDiscarded addr (AsmCore.leBytes128 v)

/-- Split or combine a 64-bit scalar points-to (`ptsToU64G`) into two adjacent 32-bit halves (`ptsToU32G`). -/
theorem ptsToU64G_split32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64G (L := L) addr dq v =
      L.sepConj (ptsToU32G (L := L) addr dq (v.extractLsb' 0 32))
        (ptsToU32G (L := L) (addr + 4#64) dq (v.extractLsb' 32 32)) := by
  unfold ptsToU64G ptsToU32G
  rw [leBytes64_eq_append32, L.ptsTo_append (by simp)]
  rfl

/-- Split or combine a 128-bit scalar points-to (`ptsToU128G`) into two adjacent 64-bit halves (`ptsToU64G`). -/
theorem ptsToU128G_split64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsToU128G (L := L) addr dq v =
      L.sepConj (ptsToU64G (L := L) addr dq (v.extractLsb' 0 64))
        (ptsToU64G (L := L) (addr + 8#64) dq (v.extractLsb' 64 64)) := by
  unfold ptsToU128G ptsToU64G AsmCore.leBytes128
  rw [L.ptsTo_append (by simp)]
  rfl

/-- Split or combine a contiguous `L.ptsTo` byte slice across a three-part append `b1 ++ b2 ++ b3`. -/
theorem ptsToG_split3 {addr : BitVec 64} {dq : Dfrac} {b1 b2 b3 : List (BitVec 8)}
    (h : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    L.ptsTo addr dq (b1 ++ b2 ++ b3) =
      L.sepConj (L.ptsTo addr dq b1)
        (L.sepConj (L.ptsTo (addr + BitVec.ofNat 64 b1.length) dq b2)
          (L.ptsTo (addr + BitVec.ofNat 64 (b1.length + b2.length)) dq b3)) := by
  rw [List.append_assoc,
      L.ptsTo_append (by rw [List.length_append]; omega),
      L.ptsTo_append (by omega),
      BitVec.add_assoc, BitVec.ofNat_add]

/-- Split `L.ptsTo addr dq bs` into its length-`n` prefix `bs.take n` and remaining suffix `bs.drop n`. -/
theorem ptsToG_split_prefix {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    L.ptsTo addr dq bs =
      L.sepConj (L.ptsTo addr dq (bs.take n))
        (L.ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have h1 : (bs.take n).length = n := List.length_take_of_le hn
  have h2 : (bs.take n).length + (bs.drop n).length ≤ 2 ^ 64 := by
    rw [h1, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop n bs]
  rw [L.ptsTo_append h2, h1]

/-- Split `L.ptsTo addr dq bs` at index `n` into `bs.take n` and `bs.drop n`
    (alias of `ptsToG_split_prefix`). -/
theorem ptsToG_split_at {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    L.ptsTo addr dq bs =
      L.sepConj (L.ptsTo addr dq (bs.take n))
        (L.ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  ptsToG_split_prefix hn hbs

/-- Split or combine a 16-byte `L.ptsTo` of two little-endian 64-bit words into two adjacent `ptsToU64G` cells. -/
theorem ptsToU64G_pair_eq (addr : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    L.ptsTo addr dq (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) =
      L.sepConj (ptsToU64G (L := L) addr dq v1) (ptsToU64G (L := L) (addr + 8#64) dq v2) := by
  unfold ptsToU64G
  rw [L.ptsTo_append (by simp)]
  rfl

/-- Combine two adjacent `ptsToU64G` cells into a 16-byte `L.ptsTo`. -/
theorem ptsToG_u64_pair_eq (a : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    L.sepConj (ptsToU64G (L := L) a dq x) (ptsToU64G (L := L) (a + 8#64) dq y) =
      L.ptsTo a dq (AsmCore.leBytes64 x ++ AsmCore.leBytes64 y) :=
  (ptsToU64G_pair_eq a dq x y).symm

/-- Split `L.ptsTo base dq bs` around byte `idx` (`idx < bs.length`) into prefix, single byte, and suffix. -/
theorem ptsToG_split_byte {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat}
    (hidx : idx < bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo base dq (bs.take idx))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]])
          (L.ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)))) := by
  have hdecomp : bs = bs.take idx ++ [bs[idx]] ++ bs.drop (idx + 1) := by
    rw [List.append_assoc]
    have hdrop : [bs[idx]] ++ bs.drop (idx + 1) = bs.drop idx :=
      (List.drop_eq_getElem_cons hidx).symm
    rw [hdrop, List.take_append_drop]
  have htake : (bs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hdrop : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := List.length_drop
  have hlen : (bs.take idx).length + ([bs[idx]] : List (BitVec 8)).length +
      (bs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    simp only [htake, List.length_singleton, hdrop]; omega
  conv => lhs; rw [hdecomp]
  rw [ptsToG_split3 hlen, htake, List.length_singleton]

/-- Split or combine uninitialized writable memory (`L.ptsToUninit base (m + n)`) at prefix length `m`. -/
theorem ptsToUninitG_split (base : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    L.ptsToUninit base (m + n) =
      L.sepConj (L.ptsToUninit base m) (L.ptsToUninit (base + BitVec.ofNat 64 m) n) :=
  L.ptsToUninit_add h

/-- Split or combine uninitialized writable memory at a `BitVec.ofNat 64` offset `off`. -/
theorem ptsToUninitG_split_at (base : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    L.ptsToUninit (base + BitVec.ofNat 64 off) (m + n) =
      L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) m)
        (L.ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) := by
  rw [L.ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Generic Downward-Growing Stack Ownership (`StackBelowG`) -/

/-- Exclusive uninitialized downward-growing stack capacity `[sp - cap, sp)` without 64-bit
    underflow (`cap ≤ sp.toNat`) over any `IpmLogic` carrier. -/
@[expose] def StackBelowG (sp : BitVec 64) (cap : Nat) : Prop_ :=
  L.sepConj (L.pure (cap ≤ sp.toNat)) (L.ptsToUninit (sp - BitVec.ofNat 64 cap) cap)

private theorem bv_sub_add_cancel_mid {w : Nat} (sp a b : BitVec w) :
    (sp - (a + b)) + a = sp - b := by
  have h1 : ((sp - (a + b)) + a) + b = sp := by
    rw [BitVec.add_assoc, BitVec.sub_add_cancel]
  have h2 := congrArg (· - b) h1
  simpa only [BitVec.add_sub_cancel] using h2

private theorem bv_sub_sub_eq_sub_add {w : Nat} (sp a b : BitVec w) :
    sp - b - a = sp - (a + b) := by
  have h1 : (sp - b - a) + (a + b) = sp := by
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have h2 := congrArg (· - (a + b)) h1
  simpa only [BitVec.add_sub_cancel] using h2

private theorem sub_ofNat_toNat_eq {sp : BitVec 64} {k : Nat} (hk : k ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
  have hsp : sp.toNat < 2 ^ 64 := sp.isLt
  have hk_lt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk hsp
  have hk_mod : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt hk_lt
  rw [BitVec.toNat_sub, hk_mod]
  have heq : 2 ^ 64 - k + sp.toNat = (sp.toNat - k) + 1 * 2 ^ 64 := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Zero-byte downward stack capacity (`StackBelowG sp 0`) simplifies to `L.emp`. -/
@[simp]
theorem stackBelowG_zero (sp : BitVec 64) : StackBelowG (L := L) sp 0 = L.emp := by
  unfold StackBelowG
  have hle : (0 ≤ sp.toNat) = True := propext ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩
  rw [hle, L.pure_true, L.ptsToUninit_zero, L.emp_sepConj]

/-- Carve out the top `need` bytes `[sp - need, sp)` from `StackBelowG sp cap` (`need ≤ cap`),
    leaving the lower unused stack prefix `[sp - cap, sp - need)` as a frameable assertion. -/
theorem stackBelowG_split_bottom {sp : BitVec 64} {cap need : Nat} (hle : need ≤ cap) :
    StackBelowG (L := L) sp cap =
      L.sepConj (StackBelowG (L := L) sp need)
        (L.sepConj (L.pure (cap ≤ sp.toNat))
          (L.ptsToUninit (sp - BitVec.ofNat 64 cap) (cap - need))) := by
  unfold StackBelowG
  apply L.entails_antisymm
  · refine L.pure_sepConj_elim_left fun hcap => ?_
    have hneed : need ≤ sp.toNat := Nat.le_trans hle hcap
    have hsum : (cap - need) + need = cap := Nat.sub_add_cancel hle
    have h264 : (cap - need) + need ≤ 2 ^ 64 := by
      have := sp.isLt; omega
    have hbv_sum : BitVec.ofNat 64 (cap - need) + BitVec.ofNat 64 need = BitVec.ofNat 64 cap := by
      rw [← BitVec.ofNat_add, hsum]
    have haddr :
        (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - need) = sp - BitVec.ofNat 64 need := by
      rw [← hbv_sum, bv_sub_add_cancel_mid]
    rw [← hsum, L.ptsToUninit_add h264]
    simp only [hsum, haddr]
    rw [L.sepConj_comm (L.ptsToUninit (sp - BitVec.ofNat 64 cap) (cap - need))]
    refine L.sepConj_mono (L.pure_sepConj_intro_left hneed (L.entails_refl _)) ?_
    exact L.pure_sepConj_intro_left hcap (L.entails_refl _)
  · rw [L.sepConj_assoc]
    refine L.pure_sepConj_elim_left fun _ => ?_
    rw [IpmLogic.sepConj_left_comm]
    refine L.pure_sepConj_elim_left fun hcap => ?_
    refine L.pure_sepConj_intro_left hcap ?_
    have hsum : (cap - need) + need = cap := Nat.sub_add_cancel hle
    have h264 : (cap - need) + need ≤ 2 ^ 64 := by
      have := sp.isLt; omega
    have hbv_sum : BitVec.ofNat 64 (cap - need) + BitVec.ofNat 64 need = BitVec.ofNat 64 cap := by
      rw [← BitVec.ofNat_add, hsum]
    have haddr :
        (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - need) = sp - BitVec.ofNat 64 need := by
      rw [← hbv_sum, bv_sub_add_cancel_mid]
    have hpts :
        L.ptsToUninit (sp - BitVec.ofNat 64 cap) cap =
          L.sepConj (L.ptsToUninit (sp - BitVec.ofNat 64 cap) (cap - need))
            (L.ptsToUninit (sp - BitVec.ofNat 64 need) need) := by
      have h1 := L.ptsToUninit_add (addr := sp - BitVec.ofNat 64 cap) h264
      rwa [hsum, haddr] at h1
    rw [hpts, L.sepConj_comm]
    exact L.entails_refl _

/-- Monotonically shrink `StackBelowG` capacity in the affine logic. -/
theorem stackBelowG_shrink {sp : BitVec 64} {need cap : Nat} (hle : need ≤ cap) :
    L.Entails (StackBelowG (L := L) sp cap) (StackBelowG (L := L) sp need) := by
  rw [stackBelowG_split_bottom hle]
  exact L.sepConj_elim_left _ _

/-- Prologue allocation: splits `StackBelowG sp cap` (`frame ≤ cap`) into `frame ≤ sp.toNat`,
    the remaining `StackBelowG (sp - frame) (cap - frame)`, and `L.ptsToUninit (sp - frame) frame`. -/
theorem stackBelowG_alloc {sp : BitVec 64} {cap frame : Nat} (hle : frame ≤ cap) :
    L.Entails (StackBelowG (L := L) sp cap)
      (L.sepConj (L.pure (frame ≤ sp.toNat))
        (L.sepConj (StackBelowG (L := L) (sp - BitVec.ofNat 64 frame) (cap - frame))
          (L.ptsToUninit (sp - BitVec.ofNat 64 frame) frame))) := by
  unfold StackBelowG
  refine L.pure_sepConj_elim_left fun hcap => ?_
  have hf : frame ≤ sp.toNat := Nat.le_trans hle hcap
  have hrem : cap - frame ≤ (sp - BitVec.ofNat 64 frame).toNat := by
    rw [sub_ofNat_toNat_eq hf]; omega
  have hsum : (cap - frame) + frame = cap := Nat.sub_add_cancel hle
  have h264 : (cap - frame) + frame ≤ 2 ^ 64 := by
    have := sp.isLt; omega
  have hbv_sum : BitVec.ofNat 64 (cap - frame) + BitVec.ofNat 64 frame = BitVec.ofNat 64 cap := by
    rw [← BitVec.ofNat_add, hsum]
  have hbase :
      (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 cap := by
    rw [bv_sub_sub_eq_sub_add, hbv_sum]
  have haddr :
      (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 frame := by
    rw [← hbv_sum, bv_sub_add_cancel_mid]
  rw [← hsum, L.ptsToUninit_add h264]
  simp only [hsum, hbase, haddr]
  refine L.pure_sepConj_intro_left hf ?_
  exact IpmLogic.sepConj_mono_left _ (L.pure_sepConj_intro_left hrem (L.entails_refl _))

/-- Epilogue deallocation over uninitialized frame bytes: propositionally reunites
    `StackBelowG (sp - frame) rem` and `L.ptsToUninit (sp - frame) frame` into
    `StackBelowG sp (rem + frame)`. -/
theorem stackBelowG_free_uninit {sp : BitVec 64} {rem frame : Nat} (hf : frame ≤ sp.toNat) :
    L.sepConj (StackBelowG (L := L) (sp - BitVec.ofNat 64 frame) rem)
      (L.ptsToUninit (sp - BitVec.ofNat 64 frame) frame) =
      StackBelowG (L := L) sp (rem + frame) := by
  unfold StackBelowG
  have hsp_sub : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame :=
    sub_ofNat_toNat_eq hf
  have hiff : (rem ≤ (sp - BitVec.ofNat 64 frame).toNat) = (rem + frame ≤ sp.toNat) := by
    rw [hsp_sub]
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [L.sepConj_assoc, hiff]
  apply L.entails_antisymm
  · refine L.pure_sepConj_elim_left fun hcap => ?_
    refine L.pure_sepConj_intro_left hcap ?_
    have h264 : rem + frame ≤ 2 ^ 64 := by
      have := sp.isLt; omega
    have hbv_sum : BitVec.ofNat 64 rem + BitVec.ofNat 64 frame = BitVec.ofNat 64 (rem + frame) := by
      rw [← BitVec.ofNat_add]
    have hbase :
        (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 rem = sp - BitVec.ofNat 64 (rem + frame) := by
      rw [bv_sub_sub_eq_sub_add, hbv_sum]
    have haddr :
        (sp - BitVec.ofNat 64 (rem + frame)) + BitVec.ofNat 64 rem = sp - BitVec.ofNat 64 frame := by
      rw [← hbv_sum, bv_sub_add_cancel_mid]
    rw [L.ptsToUninit_add h264, hbase, haddr]
    exact L.entails_refl _
  · refine L.pure_sepConj_elim_left fun hcap => ?_
    refine L.pure_sepConj_intro_left hcap ?_
    have h264 : rem + frame ≤ 2 ^ 64 := by
      have := sp.isLt; omega
    have hbv_sum : BitVec.ofNat 64 rem + BitVec.ofNat 64 frame = BitVec.ofNat 64 (rem + frame) := by
      rw [← BitVec.ofNat_add]
    have hbase :
        (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 rem = sp - BitVec.ofNat 64 (rem + frame) := by
      rw [bv_sub_sub_eq_sub_add, hbv_sum]
    have haddr :
        (sp - BitVec.ofNat 64 (rem + frame)) + BitVec.ofNat 64 rem = sp - BitVec.ofNat 64 frame := by
      rw [← hbv_sum, bv_sub_add_cancel_mid]
    rw [L.ptsToUninit_add h264, hbase, haddr]
    exact L.entails_refl _

/-- Epilogue deallocation over initialized `.full` frame bytes: forgets the frame contents via
    `L.bupd` (`L.ptsTo_uninit_of_full`) and reunites `StackBelowG sp (rem + frame)`. -/
theorem stackBelowG_free {sp : BitVec 64} {rem frame : Nat} {bs : List (BitVec 8)}
    (hlen : bs.length = frame) (hf : frame ≤ sp.toNat) :
    L.Entails
      (L.sepConj (StackBelowG (L := L) (sp - BitVec.ofNat 64 frame) rem)
        (L.ptsTo (sp - BitVec.ofNat 64 frame) .full bs))
      (L.bupd (StackBelowG (L := L) sp (rem + frame))) := by
  refine L.entails_trans
    (L.entails_trans
      (IpmLogic.sepConj_mono_right _ (L.ptsTo_uninit_of_full (sp - BitVec.ofNat 64 frame) bs))
      (IpmLogic.bupd_frame_l _ _)) ?_
  rw [hlen, stackBelowG_free_uninit hf]
  exact L.entails_refl _

end GenericWorld

end AtomSep
