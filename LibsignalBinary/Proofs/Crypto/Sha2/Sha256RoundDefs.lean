/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref -- proof-setup: allow-public-import

/-!
# Linear Round Recurrence & Step-Folding Lemmas for SHA-256

Pure 32-bit instruction-AST identities, linear ($O(n)$) message-schedule (`sha256W`) and
working-state (`sha256A`, `sha256E`) recurrences, and HACL step-folding lemmas for SHA-256
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs

open Arm64 (rev32_64 leBytes32 word32OfBytesLE)
open AtomSep.Pure (leBytes32_word32OfBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref (
  sha256K beU32OfBytes
  sha256SmallSigma0 sha256SmallSigma1 sha256BigSigma0 sha256BigSigma1
  sha256Ch sha256Maj sha256Schedule sha256Round sha256CompressBlock
)

/-! ## 1. 32-Bit Truncation, Byte-Reversal, & Bitwise Bridges -/

theorem trunc32_zext64 (a : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

private theorem shl8_or_eq_append32 {w : Nat} (x : BitVec w) (b : BitVec 8) :
    (x.zeroExtend 32 <<< 8) ||| b.zeroExtend 32 = (x ++ b).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 32 by omega, BitVec.getLsbD_of_ge b i (by omega)]

private theorem truncate32_tail4 {m : Nat} (p : BitVec m) (b3 b2 b1 b0 : BitVec 8) :
    (p ++ b3 ++ b2 ++ b1 ++ b0).truncate 32 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_append]
  by_cases h8 : i < 8; · simp [h8]
  by_cases h16 : i - 8 < 8; · simp [h8, h16]
  by_cases h24 : i - 8 - 8 < 8; · simp [h8, h16, h24]
  simp [h8, h16, h24, show i - 8 - 8 - 8 < 8 by omega]

private theorem extractLsb'_zext64 {w : Nat} (v : BitVec w) (k : Nat) (hk : k + 8 ≤ 64) :
    (v.zeroExtend 64).extractLsb' k 8 = v.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show k + i < 64 by omega]

private theorem rev32_eq_beU32_leBytes32 (w : BitVec 32) :
    (rev32_64 (w.zeroExtend 64)).truncate 32 = beU32OfBytes (leBytes32 w) := by
  unfold rev32_64 leBytes32 beU32OfBytes; dsimp only [List.foldl]
  rw [extractLsb'_zext64 w 0 (by omega), extractLsb'_zext64 w 8 (by omega),
      extractLsb'_zext64 w 16 (by omega), extractLsb'_zext64 w 24 (by omega), truncate32_tail4,
      show (0#32 <<< 8 ||| (w.extractLsb' 0 8).zeroExtend 32) = (w.extractLsb' 0 8).zeroExtend 32 by simp]
  iterate 3 rw [shl8_or_eq_append32]
  exact (BitVec.setWidth_eq _).symm

private theorem bv32_add_left_comm (a b c : BitVec 32) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem bv32_xor_left_comm (a b c : BitVec 32) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

local macro "bv32_add_ac" : tactic =>
  `(tactic| simp only [BitVec.add_assoc, BitVec.add_comm, bv32_add_left_comm])

local macro "bv32_xor_ac" : tactic =>
  `(tactic| simp only [BitVec.xor_assoc, BitVec.xor_comm, bv32_xor_left_comm])

private theorem carry_ch_false (e f g : BitVec 32) :
    ∀ i : Nat, BitVec.carry i (e &&& f) (g &&& ~~~e) false = false
  | 0 => BitVec.carry_zero
  | i + 1 => by
    rw [BitVec.carry_succ, carry_ch_false e f g i]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.atLeastTwo]
    by_cases hi : i < 32
    · simp only [hi, decide_true, Bool.true_and]
      cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
    · simp [hi]

private theorem sha256Ch_eq_add_bic (e f g : BitVec 32) :
    (e &&& f) + (g &&& ~~~e) = sha256Ch e f g := by
  unfold sha256Ch
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, carry_ch_false]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, Bool.bne_false]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem sha256Maj_eq_and_xor_comm (a b c : BitVec 32) :
    ((a ^^^ b) &&& c) ^^^ (a &&& b) = sha256Maj a b c := by
  unfold sha256Maj
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem extr32_eq (x : BitVec 32) (r : Nat) (hr : r < 32 := by decide) :
    BitVec.setWidth 32 ((x ++ x) >>> r) = x.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : r + i < 32
  · simp [hlt, Nat.mod_eq_of_lt hr, show i < 32 - r by omega]
  · simp [hlt, Nat.mod_eq_of_lt hr, show ¬(i < 32 - r) by omega,
      show r + i - 32 = i - (32 - r) by omega, show i - (32 - r) < 32 by omega]

abbrev extrSig0 (x : BitVec 32) : BitVec 32 :=
  (BitVec.setWidth 32 ((x ++ x) >>> 18) ^^^ (x >>> 3)) ^^^ x.rotateRight 7
abbrev extrSig1 (x : BitVec 32) : BitVec 32 :=
  (BitVec.setWidth 32 ((x ++ x) >>> 19) ^^^ (x >>> 10)) ^^^ x.rotateRight 17
abbrev extrBig0 (x : BitVec 32) : BitVec 32 :=
  (BitVec.setWidth 32 ((x ++ x) >>> 13) ^^^ x.rotateRight 22) ^^^ x.rotateRight 2
abbrev extrBig1 (x : BitVec 32) : BitVec 32 :=
  (BitVec.setWidth 32 ((x ++ x) >>> 11) ^^^ x.rotateRight 25) ^^^ x.rotateRight 6

private theorem sha256SmallSigma0_eq_18_3_7 (x : BitVec 32) : extrSig0 x = sha256SmallSigma0 x := by
  unfold extrSig0 sha256SmallSigma0; rw [extr32_eq x 18]; bv32_xor_ac
private theorem sha256SmallSigma1_eq_19_10_17 (x : BitVec 32) : extrSig1 x = sha256SmallSigma1 x := by
  unfold extrSig1 sha256SmallSigma1; rw [extr32_eq x 19]; bv32_xor_ac
private theorem sha256BigSigma0_eq_13_22_2 (x : BitVec 32) : extrBig0 x = sha256BigSigma0 x := by
  unfold extrBig0 sha256BigSigma0; rw [extr32_eq x 13]; bv32_xor_ac
private theorem sha256BigSigma1_eq_11_25_6 (x : BitVec 32) : extrBig1 x = sha256BigSigma1 x := by
  unfold extrBig1 sha256BigSigma1; rw [extr32_eq x 11]; bv32_xor_ac

/-! ## 2. Linear Schedule (`sha256W`) & Linear Working-State Window (`sha256A`, `sha256E`) -/

private def sha256ScheduleStep (ws : List (BitVec 32)) (i : Nat) : List (BitVec 32) :=
  let next := ws.getD i 0#32 + sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
    ws.getD (i + 9) 0#32 + sha256SmallSigma1 (ws.getD (i + 14) 0#32)
  ws ++ [next]

private def sha256ScheduleN (n : Nat) (w16 : List (BitVec 32)) : List (BitVec 32) :=
  (List.range n).foldl sha256ScheduleStep (w16.take 16)

/-- Linear ($O(1)$ lookup over the 64-word `foldl` schedule) `i`-th schedule word `W_i`. -/
def sha256W (block : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  (sha256ScheduleN 48
    ((List.range 16).map fun j => beU32OfBytes ((block.drop (4 * j)).take 4))).getD i 0#32

theorem sha256Schedule_getD_eq_sha256W (block : List (BitVec 8)) (i : Nat) :
    (sha256Schedule
      ((List.range 16).map fun j => beU32OfBytes ((block.drop (4 * j)).take 4))).getD i 0#32 =
      sha256W block i := by
  unfold sha256W sha256Schedule sha256ScheduleN sha256ScheduleStep; rfl

private theorem getD_append_singleton {α : Type} (xs : List α) (x d : α) (k : Nat) :
    (xs ++ [x]).getD k d =
      if k < xs.length then xs.getD k d else if k = xs.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : k < xs.length
  · simp only [h1, ↓reduceIte, List.getElem?_append_left h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k = xs.length
    · subst h2; simp only [↓reduceIte, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · simp only [h2, ↓reduceIte, List.getElem?_append_right (by omega : xs.length ≤ k)]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl

private theorem sha256ScheduleN_succ (n : Nat) (w16 : List (BitVec 32)) :
    sha256ScheduleN (n + 1) w16 = sha256ScheduleStep (sha256ScheduleN n w16) n := by
  unfold sha256ScheduleN
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

attribute [local irreducible] sha256ScheduleN

private theorem sha256ScheduleN_spec (block : List (BitVec 8)) (n : Nat) :
    let w16 := (List.range 16).map fun j => beU32OfBytes ((block.drop (4 * j)).take 4)
    (sha256ScheduleN n w16).length = 16 + n ∧
      (∀ k < 16, (sha256ScheduleN n w16).getD k 0#32 = beU32OfBytes ((block.drop (4 * k)).take 4)) ∧
      (∀ k, 16 ≤ k → k < 16 + n →
        (sha256ScheduleN n w16).getD k 0#32 =
          (sha256ScheduleN n w16).getD (k - 16) 0#32 +
            sha256SmallSigma0 ((sha256ScheduleN n w16).getD (k - 15) 0#32) +
            (sha256ScheduleN n w16).getD (k - 7) 0#32 +
            sha256SmallSigma1 ((sha256ScheduleN n w16).getD (k - 2) 0#32)) := by
  intro w16
  induction n with
  | zero =>
    have h0 : sha256ScheduleN 0 w16 = w16 := by
      unfold sha256ScheduleN; exact List.take_of_length_le (by simp [w16])
    rw [h0]
    refine ⟨by simp [w16], fun k hk => ?_, fun k h16 hk => by omega⟩
    simp [w16, List.getD_eq_getElem?_getD, hk]
  | succ n ih =>
    rcases ih with ⟨hlen, hlt16, hge16⟩
    rw [sha256ScheduleN_succ]; unfold sha256ScheduleStep
    refine ⟨by rw [List.length_append, List.length_singleton, hlen]; omega,
      fun k hk => by simp only [getD_append_singleton, hlen, show k < 16 + n by omega, ↓reduceIte]; exact hlt16 k hk,
      fun k h16 hk => ?_⟩
    by_cases hlt : k < 16 + n
    · simp only [getD_append_singleton, hlen, hlt, ↓reduceIte,
        show k - 16 < 16 + n by omega, show k - 15 < 16 + n by omega,
        show k - 7 < 16 + n by omega, show k - 2 < 16 + n by omega]
      exact hge16 k h16 hlt
    · have heq : k = 16 + n := by omega
      subst heq
      rw [show 16 + n - 16 = n by omega, show 16 + n - 15 = n + 1 by omega,
          show 16 + n - 7 = n + 9 by omega, show 16 + n - 2 = n + 14 by omega]
      simp only [getD_append_singleton, hlen, Nat.lt_irrefl, ↓reduceIte,
        show n < 16 + n by omega, show n + 1 < 16 + n by omega,
        show n + 9 < 16 + n by omega, show n + 14 < 16 + n by omega]

theorem sha256W_lt_16 (block : List (BitVec 8)) (i : Nat) (hi : i < 16 := by decide) :
    sha256W block i = beU32OfBytes ((block.drop (4 * i)).take 4) :=
  (sha256ScheduleN_spec block 48).2.1 i hi

theorem sha256W_ge_16 (block : List (BitVec 8)) (i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide) :
    sha256W block i =
      sha256W block (i - 16) + sha256SmallSigma0 (sha256W block (i - 15)) +
        sha256W block (i - 7) + sha256SmallSigma1 (sha256W block (i - 2)) :=
  (sha256ScheduleN_spec block 48).2.2 i h16 (by omega)

theorem sha256W_init_off (block : List (BitVec 8)) (off i : Nat)
    (hblock : block.length = 64) (hi : i < 16 := by decide) (hoff : 4 * i = off := by decide) :
    (rev32_64 ((word32OfBytesLE block off).zeroExtend 64)).truncate 32 = sha256W block i := by
  subst hoff
  rw [rev32_eq_beU32_leBytes32, leBytes32_word32OfBytesLE (by omega), sha256W_lt_16 block i hi]

def sha256T1 (e f g h k w : BitVec 32) : BitVec 32 :=
  h + sha256BigSigma1 e + sha256Ch e f g + k + w

def sha256T2 (a b c : BitVec 32) : BitVec 32 :=
  sha256BigSigma0 a + sha256Maj a b c

/-- Linear ($O(i)$ single-recursion) 4-step sliding window of `(a, e)` pairs. -/
private def sha256Window (st : List (BitVec 32)) (block : List (BitVec 8)) :
    Nat → (BitVec 32 × BitVec 32) × (BitVec 32 × BitVec 32) ×
          (BitVec 32 × BitVec 32) × (BitVec 32 × BitVec 32)
  | 0 => ((st.getD 0 0#32, st.getD 4 0#32), (st.getD 1 0#32, st.getD 5 0#32),
          (st.getD 2 0#32, st.getD 6 0#32), (st.getD 3 0#32, st.getD 7 0#32))
  | i + 1 =>
    let ((a3, e3), (a2, e2), (a1, e1), (a0, e0)) := sha256Window st block i
    let t1 := sha256T1 e3 e2 e1 e0 (sha256K.getD i 0#32) (sha256W block i)
    let t2 := sha256T2 a3 a2 a1
    ((t1 + t2, a0 + t1), (a3, e3), (a2, e2), (a1, e1))

private def sha256AE (st : List (BitVec 32)) (block : List (BitVec 8)) :
    Nat → BitVec 32 × BitVec 32
  | 0 => (st.getD 3 0#32, st.getD 7 0#32)
  | 1 => (st.getD 2 0#32, st.getD 6 0#32)
  | 2 => (st.getD 1 0#32, st.getD 5 0#32)
  | k + 3 => (sha256Window st block k).1

def sha256A (st : List (BitVec 32)) (block : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  (sha256AE st block k).1

def sha256E (st : List (BitVec 32)) (block : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  (sha256AE st block k).2

private theorem sha256Window_eq (st : List (BitVec 32)) (block : List (BitVec 8)) (i : Nat) :
    sha256Window st block i =
      (sha256AE st block (i + 3), sha256AE st block (i + 2),
       sha256AE st block (i + 1), sha256AE st block i) := by
  induction i with
  | zero => simp only [sha256Window, sha256AE]
  | succ i ih =>
    have hstep : sha256AE st block (i + 1 + 3) = (sha256Window st block (i + 1)).1 := by
      simp only [sha256AE]
    rw [hstep]; simp only [sha256Window, ih]

section Window
variable (st : List (BitVec 32)) (block : List (BitVec 8))

theorem sha256A_0 : st.getD 3 0#32 = sha256A st block 0 := by rfl
theorem sha256A_1 : st.getD 2 0#32 = sha256A st block 1 := by rfl
theorem sha256A_2 : st.getD 1 0#32 = sha256A st block 2 := by rfl
theorem sha256A_3 : st.getD 0 0#32 = sha256A st block 3 := by rfl
theorem sha256E_0 : st.getD 7 0#32 = sha256E st block 0 := by rfl
theorem sha256E_1 : st.getD 6 0#32 = sha256E st block 1 := by rfl
theorem sha256E_2 : st.getD 5 0#32 = sha256E st block 2 := by rfl
theorem sha256E_3 : st.getD 4 0#32 = sha256E st block 3 := by rfl

private theorem sha256A_step (i : Nat) :
    sha256A st block (i + 4) =
      sha256T1 (sha256E st block (i + 3)) (sha256E st block (i + 2))
        (sha256E st block (i + 1)) (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) +
      sha256T2 (sha256A st block (i + 3)) (sha256A st block (i + 2)) (sha256A st block (i + 1)) := by
  change (sha256Window st block (i + 1)).1.1 = _
  simp only [sha256Window, sha256Window_eq, sha256A, sha256E]

private theorem sha256E_step (i : Nat) :
    sha256E st block (i + 4) =
      sha256A st block i +
      sha256T1 (sha256E st block (i + 3)) (sha256E st block (i + 2))
        (sha256E st block (i + 1)) (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  change (sha256Window st block (i + 1)).1.2 = _
  simp only [sha256Window, sha256Window_eq, sha256A, sha256E]

end Window

attribute [local irreducible] sha256W sha256Window sha256AE sha256A sha256E

private def sha256CompressRounds (n : Nat) (st : List (BitVec 32)) (ws : List (BitVec 32)) :
    List (BitVec 32) :=
  (List.range n).foldl (fun cur i => sha256Round cur (sha256K.getD i 0#32) (ws.getD i 0#32)) st

private theorem sha256CompressRounds_succ (n : Nat) (st ws : List (BitVec 32)) :
    sha256CompressRounds (n + 1) st ws =
      sha256Round (sha256CompressRounds n st ws) (sha256K.getD n 0#32) (ws.getD n 0#32) := by
  unfold sha256CompressRounds
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

attribute [local irreducible] sha256CompressRounds

private theorem sha256CompressRounds_eq_sha256AE (st : List (BitVec 32)) (block : List (BitVec 8))
    (hst : st.length = 8) (n : Nat) :
    sha256CompressRounds n st
      (sha256Schedule ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4))) =
      [sha256A st block (n + 3), sha256A st block (n + 2),
       sha256A st block (n + 1), sha256A st block n,
       sha256E st block (n + 3), sha256E st block (n + 2),
       sha256E st block (n + 1), sha256E st block n] := by
  induction n with
  | zero =>
    have h0 : ∀ ws, sha256CompressRounds 0 st ws = st := fun _ => by unfold sha256CompressRounds; rfl
    rw [h0]
    rcases st with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hst)
    simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
      ← sha256A_0, ← sha256A_1, ← sha256A_2, ← sha256A_3,
      ← sha256E_0, ← sha256E_1, ← sha256E_2, ← sha256E_3]
  | succ n ih =>
    rw [sha256CompressRounds_succ, ih, sha256Schedule_getD_eq_sha256W block n]
    unfold sha256Round; simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
        show n + 1 + 1 = n + 2 by omega, sha256A_step, sha256E_step]
    unfold sha256T1 sha256T2; rfl

theorem sha256CompressBlock_eq_sha256AE (st : List (BitVec 32)) (block : List (BitVec 8))
    (hst : st.length = 8) :
    sha256CompressBlock st block =
      [st.getD 0 0#32 + sha256A st block 67, st.getD 1 0#32 + sha256A st block 66,
       st.getD 2 0#32 + sha256A st block 65, st.getD 3 0#32 + sha256A st block 64,
       st.getD 4 0#32 + sha256E st block 67, st.getD 5 0#32 + sha256E st block 66,
       st.getD 6 0#32 + sha256E st block 65, st.getD 7 0#32 + sha256E st block 64] := by
  have hcb : sha256CompressBlock st block =
      let st' := sha256CompressRounds 64 st
        (sha256Schedule ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)))
      (List.range 8).map fun i => st.getD i 0#32 + st'.getD i 0#32 := by
    unfold sha256CompressBlock sha256CompressRounds; rfl
  rw [hcb, sha256CompressRounds_eq_sha256AE st block hst 64]
  rfl

/-! ## 3. HACL Instruction-AST Step-Folding Lemmas -/

theorem sha256E_from_t1 (st : List (BitVec 32)) (block : List (BitVec 8))
    (i3 i2 i1 i i4 : Nat)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hi4 : i + 4 = i4 := by decide) :
    sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
      (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) +
      sha256A st block i = sha256E st block i4 := by
  subst hi1 hi2 hi3 hi4; rw [sha256E_step]; exact BitVec.add_comm _ _

theorem sha256A_from_t1_t2' (st : List (BitVec 32)) (block : List (BitVec 8))
    (i3 i2 i1 i i4 : Nat)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hi4 : i + 4 = i4 := by decide) :
    sha256T2 (sha256A st block i3) (sha256A st block i2) (sha256A st block i1) +
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) =
      sha256A st block i4 := by
  subst hi1 hi2 hi3 hi4; rw [sha256A_step]; exact BitVec.add_comm _ _

theorem sha256Final4 (st : List (BitVec 32)) (block : List (BitVec 8)) :
    (sha256A st block 63 + st.getD 4 0#32) +
      sha256T1 (sha256E st block 66) (sha256E st block 65) (sha256E st block 64)
        (sha256E st block 63) (sha256K.getD 63 0#32) (sha256W block 63) =
      st.getD 4 0#32 + sha256E st block 67 := by
  have h67 := sha256E_step st block 63
  simp only [Nat.reduceAdd] at h67; rw [h67]; bv32_add_ac

section HaclW
variable (block : List (BitVec 8))

theorem haclW_step1 (i15 i16 i7 i2 i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide)
    (hi16 : i - 16 = i16 := by decide) (hi15 : i - 15 = i15 := by decide)
    (hi7 : i - 7 = i7 := by decide) (hi2 : i - 2 = i2 := by decide) :
    ((extrSig0 (sha256W block i15) + sha256W block i16 + sha256W block i7) +
      extrSig1 (sha256W block i2)) = sha256W block i := by
  subst hi16 hi15 hi7 hi2
  rw [sha256SmallSigma0_eq_18_3_7, sha256SmallSigma1_eq_19_10_17, sha256W_ge_16 block i h16 hi64]
  bv32_add_ac

theorem haclW_step2 (i15 i16 i7 i2 i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide)
    (hi16 : i - 16 = i16 := by decide) (hi15 : i - 15 = i15 := by decide)
    (hi7 : i - 7 = i7 := by decide) (hi2 : i - 2 = i2 := by decide) :
    ((extrSig0 (sha256W block i15) + (sha256W block i16 + sha256W block i7)) +
      extrSig1 (sha256W block i2)) = sha256W block i := by
  subst hi16 hi15 hi7 hi2
  rw [sha256SmallSigma0_eq_18_3_7, sha256SmallSigma1_eq_19_10_17, sha256W_ge_16 block i h16 hi64]
  bv32_add_ac

theorem haclW_step3 (i16 i15 i7 i2 i : Nat)
    (h16 : 16 ≤ i := by decide) (hi64 : i < 64 := by decide)
    (hi16 : i - 16 = i16 := by decide) (hi15 : i - 15 = i15 := by decide)
    (hi7 : i - 7 = i7 := by decide) (hi2 : i - 2 = i2 := by decide) :
    (((sha256W block i16 + extrSig0 (sha256W block i15)) + sha256W block i7) +
      extrSig1 (sha256W block i2)) = sha256W block i := by
  subst hi16 hi15 hi7 hi2
  rw [sha256SmallSigma0_eq_18_3_7, sha256SmallSigma1_eq_19_10_17, sha256W_ge_16 block i h16 hi64]

end HaclW

section HaclT1
variable (st : List (BitVec 32)) (block : List (BitVec 8))

theorem haclT1_eq1 (i2 i3 i i1 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    (((((sha256E st block i2 &&& sha256E st block i3) + sha256E st block i) +
        (sha256E st block i1 &&& ~~~sha256E st block i3)) + sha256W block i) + k) +
      extrBig1 (sha256E st block i3) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk; unfold sha256T1
  rw [BitVec.and_comm (sha256E st block (i + 2)), sha256BigSigma1_eq_11_25_6, ← sha256Ch_eq_add_bic]
  bv32_add_ac

theorem haclT1_eq2 (i i1 i3 i2 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    ((((sha256E st block i + (sha256E st block i1 &&& ~~~sha256E st block i3)) +
        (sha256E st block i3 &&& sha256E st block i2)) + sha256W block i) + k) +
      extrBig1 (sha256E st block i3) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk; unfold sha256T1; rw [sha256BigSigma1_eq_11_25_6, ← sha256Ch_eq_add_bic]; bv32_add_ac

theorem haclT1_eq3 (i i1 i3 i2 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    ((((sha256E st block i + sha256W block i) + (sha256E st block i1 &&& ~~~sha256E st block i3)) +
        (sha256E st block i3 &&& sha256E st block i2)) + k) +
      extrBig1 (sha256E st block i3) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk; unfold sha256T1; rw [sha256BigSigma1_eq_11_25_6, ← sha256Ch_eq_add_bic]; bv32_add_ac

theorem haclT1_eq4 (i i1 i3 i2 : Nat) (k : BitVec 32)
    (hi1 : i + 1 = i1 := by decide) (hi2 : i + 2 = i2 := by decide)
    (hi3 : i + 3 = i3 := by decide) (hk : k = sha256K.getD i 0#32 := by decide) :
    ((((sha256W block i + sha256E st block i) + (sha256E st block i1 &&& ~~~sha256E st block i3)) +
        (sha256E st block i3 &&& sha256E st block i2)) + k) +
      extrBig1 (sha256E st block i3) =
      sha256T1 (sha256E st block i3) (sha256E st block i2) (sha256E st block i1)
        (sha256E st block i) (sha256K.getD i 0#32) (sha256W block i) := by
  subst hi1 hi2 hi3 hk; unfold sha256T1; rw [sha256BigSigma1_eq_11_25_6, ← sha256Ch_eq_add_bic]; bv32_add_ac

end HaclT1

theorem haclT2_eq1 (a b c : BitVec 32) :
    (((b ^^^ a) &&& c) ^^^ (b &&& a)) + extrBig0 a = sha256T2 a b c := by
  unfold sha256T2
  rw [BitVec.xor_comm b a, BitVec.and_comm b a, sha256Maj_eq_and_xor_comm,
      sha256BigSigma0_eq_13_22_2, BitVec.add_comm]

theorem haclT2_eq2 (a b c : BitVec 32) :
    extrBig0 a + (((a ^^^ b) &&& c) ^^^ (a &&& b)) = sha256T2 a b c := by
  unfold sha256T2; rw [sha256Maj_eq_and_xor_comm, sha256BigSigma0_eq_13_22_2]

section HaclFinal
variable (st : List (BitVec 32)) (block : List (BitVec 8))

theorem haclFinal0 : sha256A st block 67 + sha256A st block 3 = st.getD 0 0#32 + sha256A st block 67 := by
  rw [← sha256A_3, BitVec.add_comm]
theorem haclFinal1 : sha256A st block 66 + sha256A st block 2 = st.getD 1 0#32 + sha256A st block 66 := by
  rw [← sha256A_2, BitVec.add_comm]
theorem haclFinal2 : sha256A st block 65 + sha256A st block 1 = st.getD 2 0#32 + sha256A st block 65 := by
  rw [← sha256A_1, BitVec.add_comm]
theorem haclFinal3 : sha256A st block 64 + sha256A st block 0 = st.getD 3 0#32 + sha256A st block 64 := by
  rw [← sha256A_0, BitVec.add_comm]
theorem haclFinal4 :
    sha256T1 (sha256E st block 66) (sha256E st block 65) (sha256E st block 64)
      (sha256E st block 63) (sha256K.getD 63 0#32) (sha256W block 63) +
      (sha256A st block 63 + sha256E st block 3) = st.getD 4 0#32 + sha256E st block 67 := by
  rw [← sha256E_3, BitVec.add_comm (sha256T1 _ _ _ _ _ _), sha256Final4]
theorem haclFinal5 : sha256E st block 66 + sha256E st block 2 = st.getD 5 0#32 + sha256E st block 66 := by
  rw [← sha256E_2, BitVec.add_comm]
theorem haclFinal6 : sha256E st block 65 + sha256E st block 1 = st.getD 6 0#32 + sha256E st block 65 := by
  rw [← sha256E_1, BitVec.add_comm]
theorem haclFinal7 : sha256E st block 64 + sha256E st block 0 = st.getD 7 0#32 + sha256E st block 64 := by
  rw [← sha256E_0, BitVec.add_comm]

end HaclFinal

end LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs
