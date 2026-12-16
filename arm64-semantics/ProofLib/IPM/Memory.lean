/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.IPM.Core

/-!
# Architecture-Neutral IPM Memory Library Lemmas & Typeclass Instances (`ProofLib.IPM.Memory`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Design**: Parameterized over any `{Prop_ : Type} [IpmLogic Prop_]` carrier, providing open
  `ElimModal` / `CombineSepAs` instances for `ptsToUninit` and adjacent `ptsTo` slices together
  with implicit-first memory slicing, reclamation, freezing, and pure bound lemmas.
-/

public section

set_option autoImplicit false

namespace AtomSep.IPM

open AtomSep

/-! ## 1. Open Modality & Combination Instances -/

/-- `L.ptsToUninit addr len` eliminates via `ElimModal` into an existential initialized byte buffer
    under any goal satisfying `ElimUninit` (`ExecAt`, `WpAt`, `VDec.V2.wp*`) in any `IpmLogic`. -/
instance instElimModalPtsToUninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (len : Nat) (Q : Prop_) [ElimUninit Q] :
    ElimModal (L.ptsToUninit addr len)
      (L.sepExistsT fun bs : List (BitVec 8) =>
        L.sepConj (L.pure (bs.length = len)) (L.ptsTo addr .full bs)) Q where
  elim_modal {R} h :=
    ElimUninit.elim_uninit addr len R fun bs hbs => by
      refine L.entails_trans ?_ h
      refine IpmLogic.sepConj_mono_left _ ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj _).symm) ?_
      exact IpmLogic.sepConj_mono_left _ (L.pure_intro hbs)


/-- Unconditional contiguous merge of two adjacent `ptsToUninit` regions: the `m + n ≤ 2 ^ 64`
    bound follows automatically from virtual-address bounds (`L.ptsToUninit_va_bound`) or zero length. -/
theorem ptsToUninit_merge {Prop_ : Type} [L : IpmLogic Prop_] {addr : BitVec 64} {m n : Nat} :
    L.Entails
      (L.sepConj (L.ptsToUninit addr m) (L.ptsToUninit (addr + BitVec.ofNat 64 m) n))
      (L.ptsToUninit addr (m + n)) := by
  by_cases hm : m = 0
  · subst hm
    simp only [L.ptsToUninit_zero, L.emp_sepConj, BitVec.add_zero, Nat.zero_add]
    exact L.entails_refl _
  · by_cases hn : n = 0
    · subst hn
      simp only [L.ptsToUninit_zero, IpmLogic.sepConj_emp, Nat.add_zero]
      exact L.entails_refl _
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
      have hnPos : 0 < n := Nat.pos_of_ne_zero hn
      refine L.entails_trans
        (L.sepConj_mono (L.assert_pure_left (L.ptsToUninit_va_bound hmPos))
          (L.assert_pure_left (L.ptsToUninit_va_bound hnPos))) ?_
      rw [L.sepConj_assoc]
      refine L.pure_sepConj_elim_left fun h1 => ?_
      rw [IpmLogic.sepConj_left_comm (L.ptsToUninit addr m) (L.pure _) _]
      refine L.pure_sepConj_elim_left fun h2 => ?_
      have hva : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
      have hadd : (addr + BitVec.ofNat 64 m).toNat = addr.toNat + m := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr.toNat + m < 2 ^ 64)]
      have hsum : m + n ≤ 2 ^ 64 := by omega
      exact IpmLogic.entails_of_eq (L.ptsToUninit_add (addr := addr) (n := m) (m := n) hsum).symm

/-- Contiguous merge of two `ptsToUninit` regions with an explicit address equality side condition. -/
theorem ptsToUninit_merge_at {Prop_ : Type} [L : IpmLogic Prop_]
    {addr1 addr2 : BitVec 64} {m n : Nat}
    (haddr : addr2 = addr1 + BitVec.ofNat 64 m) :
    L.Entails (L.sepConj (L.ptsToUninit addr1 m) (L.ptsToUninit addr2 n))
      (L.ptsToUninit addr1 (m + n)) := by
  subst haddr
  exact ptsToUninit_merge

/-- Unconditional contiguous merge of two adjacent initialized `ptsTo` slices with the same `Dfrac`. -/
theorem ptsTo_merge {Prop_ : Type} [L : IpmLogic Prop_]
    {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs1) (L.ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2))
      (L.ptsTo addr dq (bs1 ++ bs2)) := by
  cases bs1 with
  | nil =>
    simp only [List.length_nil, L.ptsTo_nil, L.emp_sepConj, BitVec.add_zero, List.nil_append]
    exact L.entails_refl _
  | cons b1 rest1 =>
    cases bs2 with
    | nil =>
      simp only [L.ptsTo_nil, IpmLogic.sepConj_emp, List.append_nil]
      exact L.entails_refl _
    | cons b2 rest2 =>
      refine L.entails_trans
        (L.sepConj_mono (L.assert_pure_left (L.ptsTo_va_bound (by simp)))
          (L.assert_pure_left (L.ptsTo_va_bound (by simp)))) ?_
      rw [L.sepConj_assoc]
      refine L.pure_sepConj_elim_left fun h1 => ?_
      rw [IpmLogic.sepConj_left_comm (L.ptsTo addr dq (b1 :: rest1)) (L.pure _) _]
      refine L.pure_sepConj_elim_left fun h2 => ?_
      have hva : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
      have hadd : (addr + BitVec.ofNat 64 (b1 :: rest1).length).toNat =
          addr.toNat + (b1 :: rest1).length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : (b1 :: rest1).length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr.toNat + (b1 :: rest1).length < 2 ^ 64)]
      have hsum : (b1 :: rest1).length + (b2 :: rest2).length ≤ 2 ^ 64 := by omega
      exact IpmLogic.entails_of_eq (L.ptsTo_append (addr := addr) (dq := dq) hsum).symm

/-- Contiguous merge of two `ptsTo` slices with an explicit address equality side condition. -/
theorem ptsTo_merge_at {Prop_ : Type} [L : IpmLogic Prop_]
    {addr1 addr2 : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (haddr : addr2 = addr1 + BitVec.ofNat 64 bs1.length) :
    L.Entails (L.sepConj (L.ptsTo addr1 dq bs1) (L.ptsTo addr2 dq bs2))
      (L.ptsTo addr1 dq (bs1 ++ bs2)) := by
  subst haddr
  exact ptsTo_merge

instance instCombinePtsToUninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (m n : Nat) :
    CombineSepAs (L.ptsToUninit addr m) (L.ptsToUninit (addr + BitVec.ofNat 64 m) n)
      (L.ptsToUninit addr (m + n)) where
  combine_sep_as := ptsToUninit_merge


instance instCombinePtsTo {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    CombineSepAs (L.ptsTo addr dq bs1) (L.ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2)
      (L.ptsTo addr dq (bs1 ++ bs2)) where
  combine_sep_as := ptsTo_merge


/-! ## 2. Implicit-First Memory Slicing, Reclamation, & Pure Fact Lemmas -/

/-- Focus a mutable byte sub-slice `[off, off + len)` out of `L.ptsTo base .full bs`, returning
    the focused sub-slice and a closing magic wand restoring the updated full buffer. -/
theorem ptsTo_slice {Prop_ : Type} [L : IpmLogic Prop_]
    (off len : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hbound : off + len ≤ bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len))
        (L.sepForallT fun bs' : List (BitVec 8) =>
          L.sepImp (L.pure (bs'.length = len))
            (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) .full bs')
              (L.ptsTo base .full (bs.take off ++ bs' ++ bs.drop (off + len)))))) :=
  EnvsEntails.ptsTo_focus_wandG rfl hbound

/-- Offset-0 mutable prefix slice `[0, len)` out of `L.ptsTo base .full bs` (avoids `+ 0#64` noise). -/
theorem ptsTo_slice0 {Prop_ : Type} [L : IpmLogic Prop_]
    (len : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hbound : len ≤ bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo base .full (bs.take len))
        (L.sepForallT fun bs' : List (BitVec 8) =>
          L.sepImp (L.pure (bs'.length = len))
            (L.sepImp (L.ptsTo base .full bs')
              (L.ptsTo base .full (bs' ++ bs.drop len))))) :=
  EnvsEntails.ptsTo_focus_zero_wandG hbound

/-- Focus a read-only / polymorphic-`Dfrac` sub-slice `[off, off + len)` with restoration wand. -/
theorem ptsTo_slice_ro {Prop_ : Type} [L : IpmLogic Prop_]
    (off len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : off + len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
        (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
          (L.ptsTo base dq bs))) :=
  EnvsEntails.ptsTo_focus_ro_wandG hbound

/-- Offset-0 read-only / polymorphic-`Dfrac` prefix slice `[0, len)` with restoration wand. -/
theorem ptsTo_slice_ro0 {Prop_ : Type} [L : IpmLogic Prop_]
    (len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo base dq (bs.take len))
        (L.sepImp (L.ptsTo base dq (bs.take len)) (L.ptsTo base dq bs))) :=
  EnvsEntails.ptsTo_focus_ro_zero_wandG hbound

/-- Project a read-only sub-slice `[off, off + len)` without a restoration wand (ideal for
    non-consuming borrowing from persistent `.rodata` hypotheses). -/
theorem ptsTo_slice_ro_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (off len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : off + len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len)) :=
  EnvsEntails.ptsTo_focus_ro_persG hbound

/-- Offset-0 read-only sub-slice projection without a restoration wand. -/
theorem ptsTo_slice_ro0_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (len : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbound : len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs) (L.ptsTo base dq (bs.take len)) :=
  EnvsEntails.ptsTo_focus_ro_zero_persG hbound

/-- Focus a single mutable byte at `off` out of `L.ptsTo base .full bs`. -/
theorem ptsTo_byte {Prop_ : Type} [L : IpmLogic Prop_]
    (off : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hlt : off < bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]])
        (L.sepForallT fun b : BitVec 8 =>
          L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) .full [b])
            (L.ptsTo base .full (bs.set off b)))) :=
  EnvsEntails.ptsTo_focus_byte_rwG hlt

/-- Focus a single read-only byte at `off` out of `L.ptsTo base dq bs`. -/
theorem ptsTo_byte_ro {Prop_ : Type} [L : IpmLogic Prop_]
    (off : Nat) {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlt : off < bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]])
        (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]])
          (L.ptsTo base dq bs))) :=
  EnvsEntails.ptsTo_focus_byte_roG hlt

/-- Direct `Entails` form of `EnvsEntails.ptsTo_focus_byte_roG`: focus byte `idx` inside
    `L.ptsTo base dq bs` (`idx < bs.length`) with a restoration wand. -/
theorem ptsTo_focus_byte {Prop_ : Type} [L : IpmLogic Prop_]
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {idx : Nat} (hidx : idx < bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]])
        (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]])
          (L.ptsTo base dq bs))) :=
  EnvsEntails.ptsTo_focus_byte_roG hidx

/-- Split a non-empty `L.ptsTo addr dq (b :: rest)` into its head byte and tail buffer. -/
theorem ptsTo_cons_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    L.ptsTo addr dq (b :: rest) =
      L.sepConj (L.ptsTo addr dq [b]) (L.ptsTo (addr + 1#64) dq rest) :=
  EnvsEntails.ptsTo_cons_eqG addr dq b rest hlen

/-- Split an uninitialized buffer `L.ptsToUninit base total` at prefix length `len` into
    `L.ptsToUninit base len ∗ L.ptsToUninit (base + len) (total - len)`. -/
theorem ptsToUninit_slice0 {Prop_ : Type} [L : IpmLogic Prop_]
    (len : Nat) {base : BitVec 64} {total : Nat}
    (hbound : len ≤ total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit base len)
        (L.ptsToUninit (base + BitVec.ofNat 64 len) (total - len))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base total)) ?_
  refine L.pure_sepConj_elim_left fun h264 => ?_
  have hsum : len + (total - len) = total := by omega
  have hadd := L.ptsToUninit_add (addr := base) (n := len) (m := total - len) (by omega)
  rw [hsum] at hadd
  exact IpmLogic.entails_of_eq hadd

/-- Focus an interior uninitialized sub-slice `[off, off + len)` out of `L.ptsToUninit base total`
    with a closing restoration wand. -/
theorem ptsToUninit_slice {Prop_ : Type} [L : IpmLogic Prop_]
    (off len : Nat) {base : BitVec 64} {total : Nat}
    (hbound : off + len ≤ total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len)
        (L.sepImp (L.ptsToUninit (base + BitVec.ofNat 64 off) len)
          (L.ptsToUninit base total))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base total)) ?_
  refine L.pure_sepConj_elim_left fun h264 => ?_
  have h1 := L.ptsToUninit_add (addr := base) (n := off) (m := total - off) (by omega)
  have h2 := L.ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (n := len)
    (m := total - off - len) (by omega)
  have hsum1 : off + (total - off) = total := by omega
  have hsum2 : len + (total - off - len) = total - off := by omega
  rw [hsum1] at h1
  rw [hsum2] at h2
  rw [h1, h2]
  have hcomm :
      L.sepConj (L.ptsToUninit base off)
        (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len)
          (L.ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (total - off - len))) =
      L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len)
        (L.sepConj (L.ptsToUninit base off)
          (L.ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (total - off - len))) := by
    rw [IpmLogic.sepConj_left_comm]
  rw [hcomm]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepImp_intro
  rw [L.sepConj_comm, ← hcomm, ← h2, ← h1]
  exact L.entails_refl _

/-- Reclaim exclusive initialized bytes back into uninitialized writable memory via `|==>`. -/
theorem ptsTo_reclaim {Prop_ : Type} [L : IpmLogic Prop_]
    {addr : BitVec 64} {bs : List (BitVec 8)} :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr bs.length)) :=
  L.ptsTo_uninit_of_full addr bs

/-- Reclaim exclusive initialized bytes back into `L.ptsToUninit addr bs.length` via `|==>`
    (explicit-argument naming alias for `ptsTo_reclaim` matching `ptsToU*_to_uninit`). -/
theorem ptsTo_to_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr bs.length)) :=
  ptsTo_reclaim

/-- Reclaim exclusive initialized bytes of known length `n` into `L.ptsToUninit addr n` via `|==>`. -/
theorem ptsTo_reclaim_len {Prop_ : Type} [L : IpmLogic Prop_]
    (n : Nat) {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = n) :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr n)) := by
  subst hlen
  exact L.ptsTo_uninit_of_full addr bs

/-- Reclaim an exclusive 128-bit cell (`ptsToU128 addr .full v`) into `ptsToUninit addr 16` via `|==>`. -/
theorem ptsToU128_to_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (v : BitVec 128) :
    L.Entails (L.ptsTo addr .full (AsmCore.leBytes128 v)) (L.bupd (L.ptsToUninit addr 16)) :=
  ptsTo_reclaim_len 16 rfl

/-- Reclaim an exclusive 64-bit cell (`ptsToU64 addr .full v`) into `ptsToUninit addr 8` via `|==>`. -/
theorem ptsToU64_to_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (v : BitVec 64) :
    L.Entails (L.ptsTo addr .full (AsmCore.leBytes64 v)) (L.bupd (L.ptsToUninit addr 8)) :=
  ptsTo_reclaim_len 8 rfl

/-- Reclaim an exclusive 32-bit cell (`ptsToU32 addr .full v`) into `ptsToUninit addr 4` via `|==>`. -/
theorem ptsToU32_to_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (v : BitVec 32) :
    L.Entails (L.ptsTo addr .full (AsmCore.leBytes32 v)) (L.bupd (L.ptsToUninit addr 4)) :=
  ptsTo_reclaim_len 4 rfl

/-- Reclaim an exclusive 16-bit cell (`ptsToU16 addr .full v`) into `ptsToUninit addr 2` via `|==>`. -/
theorem ptsToU16_to_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (v : BitVec 16) :
    L.Entails (L.ptsTo addr .full (AsmCore.leBytes16 v)) (L.bupd (L.ptsToUninit addr 2)) :=
  ptsTo_reclaim_len 2 rfl

/-- Reclaim an exclusive 8-bit cell (`ptsToU8 addr .full b`) into `ptsToUninit addr 1` via `|==>`. -/
theorem ptsToU8_to_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (b : BitVec 8) :
    L.Entails (L.ptsTo addr .full [b]) (L.bupd (L.ptsToUninit addr 1)) :=
  L.ptsTo_uninit_of_full addr [b]

/-- Freeze initialized bytes permanently into a persistent discarded read-only share via `|==>`. -/
theorem ptsTo_freeze {Prop_ : Type} [L : IpmLogic Prop_]
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    L.Entails (L.ptsTo addr dq bs) (L.bupd (L.ptsTo addr .discarded bs)) :=
  L.ptsTo_persist addr dq bs

/-- Implicit-first 64-bit length bound extraction (`bs.length ≤ 2 ^ 64`). -/
theorem ptsTo_len_bound {Prop_ : Type} [L : IpmLogic Prop_]
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    L.Entails (L.ptsTo addr dq bs) (L.pure (bs.length ≤ 2 ^ 64)) :=
  L.ptsTo_length_le addr dq bs

/-- Implicit-first non-empty user virtual-address bound extraction. -/
theorem ptsTo_va {Prop_ : Type} [L : IpmLogic Prop_]
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    L.Entails (L.ptsTo addr dq bs) (L.pure (addr.toNat + bs.length ≤ L.vaLimit)) :=
  L.ptsTo_va_bound hne

/-! ## 3. Architecture-Neutral Little-Endian Scalar Cells & Prefix Reclamation -/

/-- Polymorphic 8-bit cell `ptsTo addr dq [b]`. -/
@[expose, reducible] def ptsToU8G {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) : Prop_ :=
  L.ptsTo addr dq [b]

/-- Polymorphic little-endian 16-bit cell `ptsTo addr dq (leBytes16 v)`. -/
@[expose, reducible] def ptsToU16G {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) : Prop_ :=
  L.ptsTo addr dq (AsmCore.leBytes16 v)

/-- Polymorphic little-endian 32-bit cell `ptsTo addr dq (leBytes32 v)`. -/
@[expose, reducible] def ptsToU32G {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32) : Prop_ :=
  L.ptsTo addr dq (AsmCore.leBytes32 v)

/-- Polymorphic little-endian 64-bit cell `ptsTo addr dq (leBytes64 v)`. -/
@[expose, reducible] def ptsToU64G {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) : Prop_ :=
  L.ptsTo addr dq (AsmCore.leBytes64 v)

/-- Polymorphic little-endian 128-bit cell `ptsTo addr dq (leBytes128 v)`. -/
@[expose, reducible] def ptsToU128G {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) : Prop_ :=
  L.ptsTo addr dq (AsmCore.leBytes128 v)

/-- Reclaim a `Vec`-shaped buffer (`bs.length ≤ cap` initialized prefix plus `cap - bs.length`
    uninitialized tail) into `L.ptsToUninit ptr cap` via `|==>`. -/
theorem ptsTo_reclaim_vec_prefix {Prop_ : Type} [L : IpmLogic Prop_]
    {ptr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hle : bs.length ≤ cap) (hbound : cap ≤ 2 ^ 64) :
    L.Entails
      (L.sepConj (L.ptsTo ptr .full bs)
        (L.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)))
      (L.bupd (L.ptsToUninit ptr cap)) := by
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left _ (L.ptsTo_uninit_of_full ptr bs))
    (L.entails_trans (L.bupd_frame_r _ _) (L.bupd_mono ?_))
  have hadd : bs.length + (cap - bs.length) ≤ 2 ^ 64 := by omega
  have heq : bs.length + (cap - bs.length) = cap := by omega
  have h := (L.ptsToUninit_add (addr := ptr) (n := bs.length) (m := cap - bs.length) hadd).symm
  rw [heq] at h
  exact IpmLogic.entails_of_eq h

end AtomSep.IPM
