/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft

/-!
# Musl SWAR String Search Functions (`VerifiedLibraries.MuslRust.Proofs.Strings.StrSwar`)

Machine-code correctness proofs for musl 1.2.5's word-at-a-time (Mycroft SWAR)
search routines in `MuslRustAtoms`:
- `memchr` (`memchrAtom`, 48 insns, 0B stack)
- `__strchrnul` / `strchrnul` (`strchrnulAtom`, 42 insns, 32B stack; calls `strlen` when `c = 0`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust.Pure

/-! ## 1. Pure SWAR & `bytesFindIdx` Helpers -/

private def broadcast8 (c : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 c * 0x0101010101010101#64

private theorem broadcast8_extract_byte (c : BitVec 8) (k : Nat) (hk : k < 8) :
    (broadcast8 c).extractLsb' (8 * k) 8 = c := by
  unfold broadcast8
  match k with
  | 0 => revert c; decide
  | 1 => revert c; decide
  | 2 => revert c; decide
  | 3 => revert c; decide
  | 4 => revert c; decide
  | 5 => revert c; decide
  | 6 => revert c; decide
  | 7 => revert c; decide
  | k + 8 => omega

private theorem sxtw_trunc32_mul_eq (c : BitVec 8) :
    (BitVec.zeroExtend 64 c &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.zeroExtend 64 c).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) * 72340172838076673#64 =
      broadcast8 c := by
  unfold broadcast8; revert c; decide

private theorem mask_0xff000000ff_bit (j : Fin 32) :
    (1095216660735#64 : BitVec 64).getLsbD j.val = decide (j.val < 8) := by
  revert j; decide

private theorem and_0xff_mask_trunc32 (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1095216660735#64) =
      BitVec.zeroExtend 32 (BitVec.truncate 8 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, hi64, decide_true, Bool.true_and, mask_0xff000000ff_bit ⟨i, hi⟩]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem and_0xff_mask_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1095216660735#64)) =
      BitVec.zeroExtend 64 (BitVec.truncate 8 x) := by
  rw [and_0xff_mask_trunc32]; bv_omega

private theorem mask_not7_bit (j : Fin 64) :
    (0xfffffffffffffff8#64 : BitVec 64).getLsbD j.val = decide (3 ≤ j.val) := by
  revert j; decide

private theorem and_not7_eq (n : Nat) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (n / 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hshift : 8 * (n / 8) = (n >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hshift]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    mask_not7_bit ⟨i, hi⟩, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h3 : 3 ≤ i
  · have hsub : 3 + (i - 3) = i := by omega
    simp [h3, hsub]
  · simp [h3]

private theorem add_fefeff_eq_sub (x : BitVec 64) :
    x + 0xfefefefefefefeff#64 = x - 0x0101010101010101#64 := by
  bv_omega

private theorem or_and_eq_zero_iff (a b m : BitVec 64) :
    (a ||| b) &&& m = 0#64 ↔ a &&& m = 0#64 ∧ b &&& m = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h' ⊢
      revert h'; cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h' ⊢
      revert h'; cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide
  · rintro ⟨ha, hb⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) ha
    have h2 := congrArg (fun v : BitVec 64 => v.getLsbD i) hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h1 h2 ⊢
    revert h1 h2; cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide

private theorem reaches_perm_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {Q : BitVec 64 → SepProp} {rb : MachineRegs}
    (hr : Reaches onExit pc (A ∗ regsOwn rb ∗ C) Q) (h : B ⊢ C) :
    Reaches onExit pc (A ∗ regsOwn rb ∗ B) Q :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h)) hr

private theorem xor_extract_byte (a b : BitVec 64) (k : Nat) :
    (a ^^^ b).extractLsb' (8 * k) 8 = a.extractLsb' (8 * k) 8 ^^^ b.extractLsb' (8 * k) 8 := by
  ext i
  simp [BitVec.getElem_extractLsb']

private theorem readSlice_one_getD_swar (bs : List (BitVec 8)) (i : Nat) :
    (readSlice bs i 1).getD 0 0#8 = bs.getD i 0#8 := by
  simp only [readSlice, List.getD_eq_getElem?_getD, List.getElem?_take,
    show 0 < 1 by omega, ↓reduceIte, List.getElem?_drop, Nat.add_zero]

private theorem readSlice_word64_extract_byte {bs : List (BitVec 8)} {off k : Nat}
    (hoff : off + 8 ≤ bs.length) (hk : k < 8) :
    (word64OfBytesLE (readSlice bs off 8) 0).extractLsb' (8 * k) 8 = bs.getD (off + k) 0#8 := by
  have hlen : (readSlice bs off 8).length = 8 := by
    simp only [readSlice, List.length_take, List.length_drop]; omega
  rw [word64OfBytesLE_extract_byte (off := 0) (by omega) hk]
  simp only [Nat.zero_add, readSlice, List.getD_eq_getElem?_getD]
  have hge : (List.take 8 (List.drop off bs))[k]'(by rw [List.length_take, List.length_drop]; omega) =
      bs[off + k]'(by omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [hge, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem mycroft_memchr_no_match {bs : List (BitVec 8)} {off : Nat} {c : BitVec 8}
    (hoff : off + 8 ≤ bs.length)
    (hzero : mycroftZeroMask (broadcast8 c ^^^ word64OfBytesLE (readSlice bs off 8) 0) = 0#64) :
    ∀ k < 8, bs.getD (off + k) 0#8 ≠ c := by
  intro k hk heq
  have hne := (mycroftZeroMask_eq_zero_iff _).1 hzero k hk
  rw [xor_extract_byte, broadcast8_extract_byte c k hk,
      readSlice_word64_extract_byte hoff hk, heq, BitVec.xor_self] at hne
  exact hne rfl

private theorem mycroft_strchrnul_no_match {bs : List (BitVec 8)} {off : Nat} {c : BitVec 8}
    (hoff : off + 8 ≤ bs.length)
    (hz0 : mycroftZeroMask (word64OfBytesLE (readSlice bs off 8) 0) = 0#64)
    (hzc : mycroftZeroMask (word64OfBytesLE (readSlice bs off 8) 0 ^^^ broadcast8 c) = 0#64) :
    ∀ k < 8, bs.getD (off + k) 0#8 ≠ 0#8 ∧ bs.getD (off + k) 0#8 ≠ c := by
  intro k hk
  constructor
  · intro h0
    have hne := (mycroftZeroMask_eq_zero_iff _).1 hz0 k hk
    rw [readSlice_word64_extract_byte hoff hk, h0] at hne
    exact hne rfl
  · intro hc
    have hne := (mycroftZeroMask_eq_zero_iff _).1 hzc k hk
    rw [xor_extract_byte, readSlice_word64_extract_byte hoff hk,
        broadcast8_extract_byte c k hk, hc, BitVec.xor_self] at hne
    exact hne rfl

private theorem bytesFindIdx_go_of_first (bs : List (BitVec 8)) (c : BitVec 8) :
    ∀ (idx i : Nat), i < bs.length → (∀ j < i, bs.getD j 0#8 ≠ c) → bs.getD i 0#8 = c →
      bytesFindIdx.go c idx bs = some (idx + i) := by
  induction bs with
  | nil => intro _ _ hi; simp at hi
  | cons b rest ih =>
    intro idx i hi hprev heq
    cases i with
    | zero =>
      have hb : b = c := by simpa [List.getD] using heq
      simp [bytesFindIdx.go, hb]
    | succ i' =>
      have hne : b ≠ c := by
        have := hprev 0 (Nat.zero_lt_succ _)
        simpa [List.getD] using this
      simp only [bytesFindIdx.go, show (b == c) = false from beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      have hprev' : ∀ j < i', rest.getD j 0#8 ≠ c := fun j hj => by
        have := hprev (j + 1) (Nat.succ_lt_succ hj)
        simpa [List.getD] using this
      have heq' : rest.getD i' 0#8 = c := by simpa [List.getD] using heq
      have hrec := ih (idx + 1) i' (by simpa using hi) hprev' heq'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private theorem bytesFindIdx_eq_some_of_first {bs : List (BitVec 8)} {c : BitVec 8} {i : Nat}
    (hi : i < bs.length) (hprev : ∀ j < i, bs.getD j 0#8 ≠ c) (heq : bs.getD i 0#8 = c) :
    bytesFindIdx bs c = some i := by
  simpa [bytesFindIdx] using bytesFindIdx_go_of_first bs c 0 i hi hprev heq

private theorem bytesFindIdx_go_none (bs : List (BitVec 8)) (c : BitVec 8) :
    ∀ (idx : Nat), (∀ j < bs.length, bs.getD j 0#8 ≠ c) →
      bytesFindIdx.go c idx bs = none := by
  induction bs with
  | nil => intro _ _; rfl
  | cons b rest ih =>
    intro idx hall
    have hne : b ≠ c := by simpa [List.getD] using hall 0 (Nat.zero_lt_succ _)
    simp only [bytesFindIdx.go, show (b == c) = false from beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (idx + 1) (fun j hj => by simpa [List.getD] using hall (j + 1) (Nat.succ_lt_succ hj))

private theorem bytesFindIdx_eq_none_of_all_ne {bs : List (BitVec 8)} {c : BitVec 8}
    (hall : ∀ j < bs.length, bs.getD j 0#8 ≠ c) :
    bytesFindIdx bs c = none :=
  bytesFindIdx_go_none bs c 0 hall

private theorem bytesFindIdx_none_of_not_mem {bs : List (BitVec 8)} {c : BitVec 8}
    (h : c ∉ bs) : bytesFindIdx bs c = none := by
  apply bytesFindIdx_eq_none_of_all_ne
  intro j hj heq
  apply h
  have : bs[j]'hj = c := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using heq
  rw [← this]
  exact List.getElem_mem hj

/-! ## 2. Machine-Code Proof of `memchr` -/

private theorem memchr_tail_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (c : BitVec 8)
    (_hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      i + rem = bs.length →
      (∀ j < i, bs.getD j 0#8 ≠ c) →
      rb.x0 = ptr + BitVec.ofNat 64 i →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x2 = ptr + BitVec.ofNat 64 bs.length →
      rb.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr memchrAtom.id + 160#64)
        (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ ptsTo ptr dq bs)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx bs c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => 0#64⌝ ∗
          ptsTo ptr dq bs) := by
  intro rem
  induction rem with
  | zero =>
    intro i rb hlen hall hx0 hx1 hx2 hx30 hcs
    have hi : i = bs.length := by omega
    subst hi
    have hrb : rb = { rb with x0 := ptr + BitVec.ofNat 64 bs.length, x1 := BitVec.zeroExtend 64 c, x2 := ptr + BitVec.ofNat 64 bs.length, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    rw [bytesFindIdx_eq_none_of_all_ne hall]
    sym_ret
  | succ rem' ih =>
    intro i rb hlen hall hx0 hx1 hx2 hx30 hcs
    have hrb : rb = { rb with x0 := ptr + BitVec.ofNat 64 i, x1 := BitVec.zeroExtend 64 c, x2 := ptr + BitVec.ofNat 64 bs.length, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hne_end : ptr + BitVec.ofNat 64 i ≠ ptr + BitVec.ofNat 64 bs.length := by
      intro heq
      have hsub : BitVec.ofNat 64 i = BitVec.ofNat 64 bs.length := by bv_omega
      have := congrArg BitVec.toNat hsub
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    sym_steps
    sym_branch
    · exfalso; exact hne_end (by simpa [beq_iff_eq] using hbr)
    · clear hbr
      have hi_bv : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hi_lt : i + 1 ≤ bs.length := by omega
      sym_steps!
      have hbyte : (readSlice bs i 1).getD 0 0#8 = bs.getD i 0#8 := by
        rw [readSlice_one_getD_swar]
      sym_branch
      · have hne : bs.getD i 0#8 ≠ c := by
          intro hce; rw [hbyte, hce] at hbr; simp at hbr
        clear hbr
        sym_step
        have hall' : ∀ j < i + 1, bs.getD j 0#8 ≠ c := fun j hj => by
          by_cases hji : j = i
          · subst hji; exact hne
          · exact hall j (by omega)
        refine reaches_perm_tail (ih (i + 1) _ (by omega) hall' ?_ ?_ ?_ ?_ ?_) (by sep_perm)
        · rfl
        · rfl
        · rfl
        · rfl
        · exact { hcs with }
      · have heq : bs.getD i 0#8 = c := by
          rw [hbyte] at hbr
          simp only [bne_eq_false_iff_eq] at hbr
          bv_omega
        rw [bytesFindIdx_eq_some_of_first (by omega) hall heq]
        sym_ret

private theorem memchr_enter_tail_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (c : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) (i : Nat) (rb : MachineRegs)
    (hi : i ≤ bs.length) (hall : ∀ j < i, bs.getD j 0#8 ≠ c)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 c)
    (hx2 : rb.x2 = BitVec.ofNat 64 (bs.length - i))
    (hx3 : rb.x3 = ptr + BitVec.ofNat 64 i)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memchrAtom.id + 44#64)
      (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ⌜rb'.x0 = match bytesFindIdx bs c with
          | some idx => ptr + BitVec.ofNat 64 idx
          | none => 0#64⌝ ∗
        ptsTo ptr dq bs) := by
  have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x2 := BitVec.ofNat 64 (bs.length - i), x3 := ptr + BitVec.ofNat 64 i, x30 := rb0.x30 } := by
    cases rb; simp_all
  rw [hrb]
  sym_step; sym_step; sym_step
  refine reaches_perm_tail (memchr_tail_loop_ok onExit pl ptr dq bs c hbnd hlt rb0 cap (bs.length - i) i _
    (by omega) hall ?_ ?_ ?_ ?_ ?_) (by sep_perm)
  · rfl
  · rfl
  · dsimp only; congr 2; omega
  · rfl
  · exact { hcs with }

private theorem memchr_swar_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (c : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) :
    ∀ (q i : Nat) (rb : MachineRegs),
      i + 8 * q ≤ bs.length →
      (∀ j < i, bs.getD j 0#8 ≠ c) →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x3 = ptr + BitVec.ofNat 64 i →
      rb.x5 = ptr + BitVec.ofNat 64 (i + 8 * q) →
      rb.x6 = broadcast8 c →
      rb.x7 = ptr + BitVec.ofNat 64 bs.length →
      rb.x8 = 0xfefefefefefefeff#64 →
      rb.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr memchrAtom.id + 116#64)
        (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ ptsTo ptr dq bs)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx bs c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => 0#64⌝ ∗
          ptsTo ptr dq bs) := by
  intro q
  induction q with
  | zero =>
    intro i rb hle hall hx1 hx3 hx5 hx6 hx7 hx8 hx30 hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x3 := ptr + BitVec.ofNat 64 i, x5 := ptr + BitVec.ofNat 64 i, x6 := broadcast8 c, x7 := ptr + BitVec.ofNat 64 bs.length, x8 := 0xfefefefefefefeff#64, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_step; sym_step; sym_step
    have hsub : ptr + BitVec.ofNat 64 bs.length - (ptr + BitVec.ofNat 64 i) =
        BitVec.ofNat 64 (bs.length - i) := by
      have hsum : BitVec.ofNat 64 i + BitVec.ofNat 64 (bs.length - i) =
          BitVec.ofNat 64 bs.length := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← hsum]; bv_omega
    refine reaches_perm_tail (memchr_enter_tail_ok onExit pl ptr dq bs c hbnd hlt rb0 cap i _ (by omega) hall
      ?_ ?_ ?_ ?_ ?_) (by sep_perm)
    · rfl
    · exact hsub
    · rfl
    · rfl
    · exact { hcs with }
  | succ q' ih =>
    intro i rb hle hall hx1 hx3 hx5 hx6 hx7 hx8 hx30 hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x3 := ptr + BitVec.ofNat 64 i, x5 := ptr + BitVec.ofNat 64 (i + 8 * (q' + 1)), x6 := broadcast8 c, x7 := ptr + BitVec.ofNat 64 bs.length, x8 := 0xfefefefefefefeff#64, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hne : ptr + BitVec.ofNat 64 i ≠ ptr + BitVec.ofNat 64 (i + 8 * (q' + 1)) := by
      intro heq
      have hsub : BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 8 * (q' + 1)) := by bv_omega
      have := congrArg BitVec.toNat hsub
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hsub : ptr + BitVec.ofNat 64 bs.length - (ptr + BitVec.ofNat 64 i) =
        BitVec.ofNat 64 (bs.length - i) := by
      have hsum : BitVec.ofNat 64 i + BitVec.ofNat 64 (bs.length - i) =
          BitVec.ofNat 64 bs.length := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← hsum]; bv_omega
    sym_steps
    sym_branch
    · exfalso; exact hne (by simpa [beq_iff_eq] using hbr)
    · clear hbr
      have hi_bv : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h8 : i + 8 ≤ bs.length := by omega
      sym_steps!
      sym_branch
      · have hmz : mycroftZeroMask (broadcast8 c ^^^ word64OfBytesLE (readSlice bs i 8) 0) = 0#64 := by
          unfold mycroftZeroMask
          simp only [beq_iff_eq] at hbr
          rw [add_fefeff_eq_sub] at hbr
          exact hbr
        have hno := mycroft_memchr_no_match h8 hmz
        clear hbr
        sym_step
        have hall' : ∀ j < i + 8, bs.getD j 0#8 ≠ c := fun j hj => by
          by_cases hji : j < i
          · exact hall j hji
          · have hkj := hno (j - i) (by omega)
            rwa [show i + (j - i) = j by omega] at hkj
        have hend' : ptr + BitVec.ofNat 64 (i + 8 * (q' + 1)) =
            ptr + BitVec.ofNat 64 (i + 8 + 8 * q') := by
          congr 2; omega
        refine reaches_perm_tail (ih (i + 8) _ (by omega) hall' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by sep_perm)
        · rfl
        · rfl
        · exact hend'
        · rfl
        · rfl
        · rfl
        · rfl
        · exact { hcs with }
      · clear hbr
        sym_step
        refine reaches_perm_tail (memchr_enter_tail_ok onExit pl ptr dq bs c hbnd hlt rb0 cap i _ (by omega) hall
          ?_ ?_ ?_ ?_ ?_) (by sep_perm)
        · rfl
        · exact hsub
        · rfl
        · rfl
        · exact { hcs with }

private theorem memchr_prefix_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (c : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      i + rem = bs.length →
      (∀ j < i, bs.getD j 0#8 ≠ c) →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x2 = BitVec.ofNat 64 rem →
      rb.x3 = ptr + BitVec.ofNat 64 i →
      rb.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr memchrAtom.id + 20#64)
        (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ ptsTo ptr dq bs)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx bs c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => 0#64⌝ ∗
          ptsTo ptr dq bs) := by
  intro rem
  induction rem with
  | zero =>
    intro i rb hlen hall hx1 hx2 hx3 hx30 hcs
    have hi : i = bs.length := by omega
    subst hi
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x2 := 0#64, x3 := ptr + BitVec.ofNat 64 bs.length, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    sym_branch
    · clear hbr
      sym_steps
      rw [bytesFindIdx_eq_none_of_all_ne hall]
      sym_ret
    · clear hbr
      sym_steps
      rw [bytesFindIdx_eq_none_of_all_ne hall]
      sym_ret
  | succ rem' ih =>
    intro i rb hlen hall hx1 hx2 hx3 hx30 hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x2 := BitVec.ofNat 64 (rem' + 1), x3 := ptr + BitVec.ofNat 64 i, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hrem_ne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    have hi_bv : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hi_lt : i + 1 ≤ bs.length := by omega
    have hbyte : (readSlice bs i 1).getD 0 0#8 = bs.getD i 0#8 := by
      rw [readSlice_one_getD_swar]
    sym_steps
    sym_branch
    · -- aligned: jump to +0x38
      clear hbr
      sym_steps
      sym_branch
      · exfalso; exact hrem_ne0 (by simpa [beq_iff_eq] using hbr)
      · clear hbr
        sym_steps!
        sym_branch
        · -- first aligned byte equals c -> jump to +0x2c
          clear hbr
          refine reaches_perm_tail (memchr_enter_tail_ok onExit pl ptr dq bs c hbnd hlt rb0 cap i _ (by omega) hall
            ?_ ?_ ?_ ?_ ?_) (by sep_perm)
          · rfl
          · exact congrArg (BitVec.ofNat 64) (by omega)
          · rfl
          · rfl
          · exact { hcs with }
        · -- enter SWAR loop with q = (rem' + 1) / 8
          clear hbr
          sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
          have hq_le : i + 8 * ((rem' + 1) / 8) ≤ bs.length := by omega
          have hx5_eq : ptr + BitVec.ofNat 64 i + (BitVec.ofNat 64 (rem' + 1) &&& 0xfffffffffffffff8#64) =
              ptr + BitVec.ofNat 64 (i + 8 * ((rem' + 1) / 8)) := by
            rw [and_not7_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
          refine reaches_perm_tail (memchr_swar_loop_ok onExit pl ptr dq bs c hbnd hlt rb0 cap ((rem' + 1) / 8) i _
            hq_le hall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by sep_perm)
          · rfl
          · rfl
          · dsimp only; exact hx5_eq
          · dsimp only; exact sxtw_trunc32_mul_eq c
          · dsimp only; rw [hlen]
          · rfl
          · rfl
          · exact { hcs with }
    · -- unaligned: check byte at i
      clear hbr
      sym_branch
      · exfalso; exact hrem_ne0 (by simpa [beq_iff_eq] using hbr)
      · clear hbr
        sym_steps!
        sym_branch
        · have hne : bs.getD i 0#8 ≠ c := by
            intro hce; rw [hbyte, hce] at hbr; simp at hbr
          clear hbr
          sym_step; sym_step
          have hall' : ∀ j < i + 1, bs.getD j 0#8 ≠ c := fun j hj => by
            by_cases hji : j = i
            · subst hji; exact hne
            · exact hall j (by omega)
          have hx2' : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
            have : BitVec.ofNat 64 (rem' + 1) = BitVec.ofNat 64 rem' + 1#64 := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
            rw [this]; bv_omega
          refine reaches_perm_tail (ih (i + 1) _ (by omega) hall' ?_ ?_ ?_ ?_ ?_) (by sep_perm)
          · rfl
          · exact hx2'
          · rfl
          · rfl
          · exact { hcs with }
        · clear hbr
          refine reaches_perm_tail (memchr_enter_tail_ok onExit pl ptr dq bs c hbnd hlt rb0 cap i _ (by omega) hall
            ?_ ?_ ?_ ?_ ?_) (by sep_perm)
          · rfl
          · exact congrArg (BitVec.ofNat 64) (by omega)
          · rfl
          · rfl
          · exact { hcs with }

private theorem memchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memchrAtom.id)
      (CodeAtomLoaded memchrAtom pl)
      (memchrSpec ptr dq bs) := by
  intro rb0 cap hsp hcap
  dsimp only [memchrSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = ptr ∧ rb0.x2.toNat = bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx2len, hbnd⟩ => ?_)
  have hlt : bs.length < 2 ^ 64 := by rw [← hx2len]; exact rb0.x2.isLt
  have hx2 : rb0.x2 = BitVec.ofNat 64 bs.length := by
    rw [← hx2len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  sym_step
  sym_step
  sym_step
  refine reaches_perm_tail (memchr_prefix_loop_ok onExit pl ptr dq bs (BitVec.truncate 8 rb0.x1) hbnd hlt rb0 cap bs.length 0 _
    (by omega) (fun _ hj => by omega) ?_ ?_ ?_ ?_ ?_) (by sep_cancel)
  · exact and_0xff_mask_eq rb0.x1
  · exact hx2
  · rw [hx0]; simp
  · rfl
  · exact {}

/-! ## 3. Machine-Code Proof of `__strchrnul` -/

private theorem strchrnul_tail_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) (c : BitVec 8)
    (h0 : 0#8 ∉ s) (_hc0 : c ≠ 0#8)
    (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) (hsp : rb0.sp.toNat % 16 = 0) (hsp32 : 32 ≤ rb0.sp.toNat)
    (R : SepProp) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      i + rem = s.length →
      (∀ j < i, s.getD j 0#8 ≠ c) →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x19 = ptr + BitVec.ofNat 64 i →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr strchrnulAtom.id + 148#64)
        (CodeAtomLoaded strchrnulAtom pl ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
         ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8 ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx s c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => ptr + BitVec.ofNat 64 s.length⌝ ∗
          ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R) := by
  intro rem
  induction rem with
  | zero =>
    intro i rb hlen hall hx1 hx19 hx29 hsprb hcs
    have hi : i = s.length := by omega
    subst hi
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x19 := ptr + BitVec.ofNat 64 s.length, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    have hi_bv : (BitVec.ofNat 64 s.length).toNat = s.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_all : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
    sym_steps!
    have hbyte : (readSlice (s ++ [0#8] ++ pad) s.length 1).getD 0 0#8 = 0#8 := by
      rw [readSlice_one_getD_swar, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _)]
      simp
    sym_branch
    · clear hbr
      sym_steps
      sym_stack_free
      rw [bytesFindIdx_eq_none_of_all_ne hall]
      sym_ret
    · rw [hbyte] at hbr; simp at hbr
  | succ rem' ih =>
    intro i rb hlen hall hx1 hx19 hx29 hsprb hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x19 := ptr + BitVec.ofNat 64 i, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    have hi_bv : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_all : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
    have hi_lt : i < s.length := by omega
    sym_steps!
    have hbyte : (readSlice (s ++ [0#8] ++ pad) i 1).getD 0 0#8 = s.getD i 0#8 := by
      rw [readSlice_one_getD_swar, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi_lt, ← List.getD_eq_getElem?_getD]
    have hb_ne0 : s.getD i 0#8 ≠ 0#8 := by
      intro hz
      apply h0
      have : s[i]'hi_lt = 0#8 := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] using hz
      rw [← this]; exact List.getElem_mem hi_lt
    sym_branch
    · exfalso; rw [hbyte] at hbr; apply hb_ne0
      simp only [beq_iff_eq] at hbr; bv_omega
    · clear hbr
      sym_branch
      · have hne : s.getD i 0#8 ≠ c := by
          intro hce; rw [hbyte, hce] at hbr; simp at hbr
        clear hbr
        sym_step
        have hall' : ∀ j < i + 1, s.getD j 0#8 ≠ c := fun j hj => by
          by_cases hji : j = i
          · subst hji; exact hne
          · exact hall j (by omega)
        refine reaches_perm_tail (ih (i + 1) _ (by omega) hall' ?_ ?_ ?_ ?_ ?_) (by sep_perm)
        · rfl
        · rfl
        · rfl
        · rfl
        · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
      · have heq : s.getD i 0#8 = c := by
          rw [hbyte] at hbr; simp only [bne_eq_false_iff_eq] at hbr; bv_omega
        clear hbr
        sym_steps
        sym_stack_free
        rw [bytesFindIdx_eq_some_of_first hi_lt hall heq]
        sym_ret

private theorem strchrnul_swar_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) (c : BitVec 8)
    (h0 : 0#8 ∉ s) (hc0 : c ≠ 0#8) (hpad : 7 ≤ pad.length)
    (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) (hsp : rb0.sp.toNat % 16 = 0) (hsp32 : 32 ≤ rb0.sp.toNat)
    (R : SepProp) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      i + rem = s.length →
      (∀ j < i, s.getD j 0#8 ≠ c) →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x3 = 0xfefefefefefefeff#64 →
      rb.x6 = broadcast8 c →
      rb.x19 = ptr + BitVec.ofNat 64 i →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr strchrnulAtom.id + 100#64)
        (CodeAtomLoaded strchrnulAtom pl ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
         ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8 ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx s c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => ptr + BitVec.ofNat 64 s.length⌝ ∗
          ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R) := by
  intro rem
  suffices h : ∀ (fuel rem i : Nat) (rb : MachineRegs),
      rem ≤ fuel → i + rem = s.length →
      (∀ j < i, s.getD j 0#8 ≠ c) →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x3 = 0xfefefefefefefeff#64 →
      rb.x6 = broadcast8 c →
      rb.x19 = ptr + BitVec.ofNat 64 i →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr strchrnulAtom.id + 100#64)
        (CodeAtomLoaded strchrnulAtom pl ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
         ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8 ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx s c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => ptr + BitVec.ofNat 64 s.length⌝ ∗
          ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R) from
    fun i rb => h rem rem i rb (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro rem i rb hle hlen hall hx1 hx3 hx6 hx19 hx29 hsprb hcs
    have hrem0 : rem = 0 := by omega
    subst hrem0
    have hi : i = s.length := by omega
    subst hi
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x3 := 0xfefefefefefefeff#64, x6 := broadcast8 c, x19 := ptr + BitVec.ofNat 64 s.length, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    have hi_bv : (BitVec.ofNat 64 s.length).toNat = s.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_all : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
    have h8 : s.length + 8 ≤ (s ++ [0#8] ++ pad).length := by omega
    sym_steps!
    sym_branch
    · clear hbr
      refine reaches_perm_tail (strchrnul_tail_loop_ok onExit pl ptr dq s pad c h0 hc0 hbnd rb0 cap hsp hsp32 R
        0 s.length _ (by omega) hall ?_ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · exfalso
      have hmz : mycroftZeroMask (word64OfBytesLE (readSlice (s ++ [0#8] ++ pad) s.length 8) 0) = 0#64 ∧
          mycroftZeroMask (word64OfBytesLE (readSlice (s ++ [0#8] ++ pad) s.length 8) 0 ^^^ broadcast8 c) = 0#64 := by
        unfold mycroftZeroMask
        simp only [bne_eq_false_iff_eq] at hbr
        rw [add_fefeff_eq_sub, add_fefeff_eq_sub, or_and_eq_zero_iff] at hbr
        exact hbr
      have hne0 := (mycroft_strchrnul_no_match h8 hmz.1 hmz.2 0 (by omega)).1
      rw [Nat.add_zero, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _)] at hne0
      simp at hne0
  | succ fuel' ih =>
    intro rem i rb hle hlen hall hx1 hx3 hx6 hx19 hx29 hsprb hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x3 := 0xfefefefefefefeff#64, x6 := broadcast8 c, x19 := ptr + BitVec.ofNat 64 i, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    have hi_bv : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_all : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
    have h8 : i + 8 ≤ (s ++ [0#8] ++ pad).length := by omega
    sym_steps!
    sym_branch
    · -- hit zero or c in this 8-byte word -> jump to tail loop at +0x94
      clear hbr
      refine reaches_perm_tail (strchrnul_tail_loop_ok onExit pl ptr dq s pad c h0 hc0 hbnd rb0 cap hsp hsp32 R
        rem i _ hlen hall ?_ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · -- neither zero nor c in these 8 bytes!
      have hmz : mycroftZeroMask (word64OfBytesLE (readSlice (s ++ [0#8] ++ pad) i 8) 0) = 0#64 ∧
          mycroftZeroMask (word64OfBytesLE (readSlice (s ++ [0#8] ++ pad) i 8) 0 ^^^ broadcast8 c) = 0#64 := by
        unfold mycroftZeroMask
        simp only [bne_eq_false_iff_eq] at hbr
        rw [add_fefeff_eq_sub, add_fefeff_eq_sub, or_and_eq_zero_iff] at hbr
        exact hbr
      have hno := mycroft_strchrnul_no_match h8 hmz.1 hmz.2
      have hi8_le : i + 8 ≤ s.length := by
        by_cases hle' : i + 8 ≤ s.length
        · exact hle'
        · exfalso
          have hk : s.length - i < 8 := by omega
          have hne0 := (hno (s.length - i) hk).1
          have hidx : i + (s.length - i) = s.length := by omega
          rw [hidx, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _)] at hne0
          simp at hne0
      have hall' : ∀ j < i + 8, s.getD j 0#8 ≠ c := fun j hj => by
        by_cases hji : j < i
        · exact hall j hji
        · have hnec := (hno (j - i) (by omega)).2
          rw [show i + (j - i) = j by omega, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD] at hnec
          exact hnec
      clear hbr
      sym_step; sym_step
      refine reaches_perm_tail (ih (s.length - (i + 8)) (i + 8) _ (by omega) (by omega) hall' ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem strchrnul_prefix_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) (c : BitVec 8)
    (h0 : 0#8 ∉ s) (hc0 : c ≠ 0#8) (hpad : 7 ≤ pad.length)
    (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) (hsp : rb0.sp.toNat % 16 = 0) (hsp32 : 32 ≤ rb0.sp.toNat)
    (R : SepProp) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      i + rem = s.length →
      (∀ j < i, s.getD j 0#8 ≠ c) →
      rb.x1 = BitVec.zeroExtend 64 c →
      rb.x19 = ptr + BitVec.ofNat 64 i →
      rb.x29 = rb0.sp - 32#64 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr strchrnulAtom.id + 40#64)
        (CodeAtomLoaded strchrnulAtom pl ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
         ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8 ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match bytesFindIdx s c with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => ptr + BitVec.ofNat 64 s.length⌝ ∗
          ptsTo ptr dq (s ++ [0#8] ++ pad) ∗ R) := by
  intro rem
  induction rem with
  | zero =>
    intro i rb hlen hall hx1 hx19 hx29 hsprb hcs
    have hi : i = s.length := by omega
    subst hi
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x19 := ptr + BitVec.ofNat 64 s.length, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    sym_branch
    · -- aligned: jump to SWAR setup at +0x50
      clear hbr
      sym_step; sym_step; sym_step; sym_step; sym_step
      refine reaches_perm_tail (strchrnul_swar_loop_ok onExit pl ptr dq s pad c h0 hc0 hpad hbnd rb0 cap hsp hsp32 R
        0 s.length _ (by omega) hall ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · dsimp only; exact sxtw_trunc32_mul_eq c
      · rfl
      · rfl
      · rfl
      · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · -- unaligned: load NUL byte at s.length and return
      clear hbr
      have hi_bv : (BitVec.ofNat 64 s.length).toNat = s.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlen_all : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
      sym_steps!
      have hbyte : (readSlice (s ++ [0#8] ++ pad) s.length 1).getD 0 0#8 = 0#8 := by
        rw [readSlice_one_getD_swar, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _)]
        simp
      sym_branch
      · clear hbr
        sym_steps
        sym_stack_free
        rw [bytesFindIdx_eq_none_of_all_ne hall]
        sym_ret
      · rw [hbyte] at hbr; simp at hbr
  | succ rem' ih =>
    intro i rb hlen hall hx1 hx19 hx29 hsprb hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 c, x19 := ptr + BitVec.ofNat 64 i, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    sym_branch
    · -- aligned: jump to SWAR setup at +0x50
      clear hbr
      sym_step; sym_step; sym_step; sym_step; sym_step
      refine reaches_perm_tail (strchrnul_swar_loop_ok onExit pl ptr dq s pad c h0 hc0 hpad hbnd rb0 cap hsp hsp32 R
        (rem' + 1) i _ hlen hall ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · dsimp only; exact sxtw_trunc32_mul_eq c
      · rfl
      · rfl
      · rfl
      · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · -- unaligned: check byte at i
      clear hbr
      have hi_bv : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlen_all : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
      have hbnd_all : ptr.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64 := by omega
      have hi_lt : i < s.length := by omega
      have hi_in : (BitVec.ofNat 64 i).toNat + 1 ≤ (s ++ [0#8] ++ pad).length := by omega
      sym_steps!
      have hbyte : (readSlice (s ++ [0#8] ++ pad) i 1).getD 0 0#8 = s.getD i 0#8 := by
        rw [readSlice_one_getD_swar, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hi_lt, ← List.getD_eq_getElem?_getD]
      have hb_ne0 : s.getD i 0#8 ≠ 0#8 := by
        intro hz
        apply h0
        have : s[i]'hi_lt = 0#8 := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] using hz
        rw [← this]; exact List.getElem_mem hi_lt
      sym_branch
      · exfalso; rw [hbyte] at hbr; apply hb_ne0
        simp only [beq_iff_eq] at hbr; bv_omega
      · clear hbr
        sym_branch
        · have hne : s.getD i 0#8 ≠ c := by
            intro hce; rw [hbyte, hce] at hbr; simp at hbr
          clear hbr
          sym_step
          have hall' : ∀ j < i + 1, s.getD j 0#8 ≠ c := fun j hj => by
            by_cases hji : j = i
            · subst hji; exact hne
            · exact hall j (by omega)
          refine reaches_perm_tail (ih (i + 1) _ (by omega) hall' ?_ ?_ ?_ ?_ ?_) (by sep_perm)
          · rfl
          · rfl
          · rfl
          · rfl
          · exact { hcs with x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
        · have heq : s.getD i 0#8 = c := by
            rw [hbyte] at hbr; simp only [bne_eq_false_iff_eq] at hbr; bv_omega
          clear hbr
          sym_steps
          sym_stack_free
          rw [bytesFindIdx_eq_some_of_first hi_lt hall heq]
          sym_ret

private theorem strchrnul_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrlen : SepProp} [SepPersistent ctxStrlen]
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hVen : pl.veneerAt strchrnulAtom.id 24 = none)
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec ptr dq s pad)) :
    AbiCallOk onExit (pl.atomAddr strchrnulAtom.id)
      (CodeAtomLoaded strchrnulAtom pl ∗ ctxStrlen)
      (strchrnulSpec ptr dq s pad) := by
  intro rb0 cap hsp hcap
  dsimp only [strchrnulSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap32 : 32 ≤ cap := hcap
  sym_stack_alloc 32
  sym_steps
  have hc_t32 := and_0xff_mask_trunc32 rb0.x1
  have hc_eq := and_0xff_mask_eq rb0.x1
  sym_branch
  · -- b.ne taken: c ≠ 0
    have hc0 : BitVec.truncate 8 rb0.x1 ≠ 0#8 := by
      intro hcz
      rw [hc_t32, hcz] at hbr
      simp at hbr
    clear hbr
    dsimp only [cstrPaddedPtsTo]
    refine Reaches.mono_pre
      (P' := ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hptr0, h0, hpad, hbnd⟩ => ?_)
    have hsp32 : 32 ≤ rb0.sp.toNat := by omega
    refine reaches_perm_tail (Reaches.mono_post (fun pc' => ?_)
      (strchrnul_prefix_loop_ok onExit pl ptr dq s pad (BitVec.truncate 8 rb0.x1) h0 hc0 hpad hbnd
        rb0 cap hsp hsp32 emp
        s.length 0 _ (by omega) (fun _ hj => by omega) ?_ ?_ ?_ ?_ ?_)) (by sep_cancel)
    · refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb')
      have hp_ent : (emp : SepProp) ⊢
          ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ :=
        pure_intro ⟨hptr0, h0, hpad, hbnd⟩
      cases bytesFindIdx s (BitVec.truncate 8 rb0.x1) <;>
        exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (Entails.trans (sepConj_mono hp_ent Entails.rfl) (by sep_perm))
    · exact hc_eq
    · rw [hx0]; simp
    · rfl
    · rfl
    · exact { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · -- b.ne not taken: c = 0 -> bl strlen
    have hc0 : BitVec.truncate 8 rb0.x1 = 0#8 := by
      rw [hc_t32] at hbr
      simp only [bne_eq_false_iff_eq] at hbr
      bv_omega
    clear hbr
    sym_call hStrlen
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 s.length⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hlen => ?_)
    dsimp only [cstrPaddedPtsTo]
    refine Reaches.mono_pre
      (P' := ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hptr0, h0, hpad, hbnd⟩ => ?_)
    sym_steps
    sym_stack_free
    rw [hc0, bytesFindIdx_none_of_not_mem h0]
    sym_ret
    rw [hx0, hlen]

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `memchr` and `__strchrnul`. -/
@[expose] def strSwarCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memchrAtom pl ∗
  CodeAtomLoaded strchrnulAtom pl

instance instSepPersistentStrSwarCodeCtx (pl : LinkPlacement) :
    SepPersistent (strSwarCodeCtx pl) := by
  unfold strSwarCodeCtx; infer_instance

/-- Placement conditions for `memchr` and `__strchrnul`. -/
@[expose] def StrSwarPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "memchr" = pl.atomAddr memchrAtom.id ∧
  pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id ∧
  pl.veneerAt strchrnulAtom.id 24 = none

/-- Existential interface bundle for `memchr` and `__strchrnul`. -/
structure StrSwarIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  memchr_ok : ∀ ptr dq bs,
    AbiCallOk onExit (pl.symAddr "memchr") Ctx (memchrSpec ptr dq bs)
  strchrnul_ok : ∀ ptr dq s pad,
    AbiCallOk onExit (pl.symAddr "__strchrnul") Ctx (strchrnulSpec ptr dq s pad)

attribute [instance] StrSwarIface.isPers

/-- Build `StrSwarIface` from `StrSwarPlacement` and a verified `strlen` contract. -/
def mkStrSwarIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrlen : SepProp} [SepPersistent ctxStrlen]
    (hPl : StrSwarPlacement pl)
    (hStrlen : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec ptr dq s pad)) :
    StrSwarIface onExit pl where
  Ctx := strSwarCodeCtx pl ∗ ctxStrlen
  memchr_ok ptr dq bs := by
    obtain ⟨hM, _, _⟩ := hPl
    rw [hM]
    exact (memchr_atom_ok onExit pl ptr dq bs).mono_ctx (by unfold strSwarCodeCtx; sep_cancel)
  strchrnul_ok ptr dq s pad := by
    obtain ⟨_, hC, hV⟩ := hPl
    rw [hC]
    exact (strchrnul_atom_ok onExit pl ptr dq s pad hV (hStrlen ptr dq s pad)).mono_ctx
      (by unfold strSwarCodeCtx; sep_cancel)

theorem mkStrSwarIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrlen : SepProp} [SepPersistent ctxStrlen]
    (hPl : StrSwarPlacement pl)
    (hStrlen : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec ptr dq s pad)) :
    (mkStrSwarIface onExit pl hPl hStrlen).Ctx = strSwarCodeCtx pl ∗ ctxStrlen := by rfl

@[fn_spec "memchr"]
theorem memchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "memchr" = pl.atomAddr memchrAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memchrAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memchr") ctx
      (memchrSpec ptr dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memchr_atom_ok onExit pl ptr dq bs)

@[fn_spec "__strchrnul"]
theorem dunder_strchrnul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hven : pl.veneerAt strchrnulAtom.id 24 = none)
    (hcode : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad)) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      (strchrnulSpec ptr dq s pad) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (Entails.trans (pers_dup ctx ▸ Entails.refl _) (sepConj_mono hcode (Entails.refl ctx)))
    (strchrnul_atom_ok onExit pl ptr dq s pad hven hStrlen)

@[fn_spec "strchrnul"]
theorem strchrnul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hven : pl.veneerAt strchrnulAtom.id 24 = none)
    (hcode : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad)) :
    AbiCallOk onExit (pl.symAddr "strchrnul") ctx
      (strchrnulSpec ptr dq s pad) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (Entails.trans (pers_dup ctx ▸ Entails.refl _) (sepConj_mono hcode (Entails.refl ctx)))
    (strchrnul_atom_ok onExit pl ptr dq s pad hven hStrlen)

end

end VerifiedLibraries.MuslRust
