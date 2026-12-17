/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref -- proof-setup: allow-public-import

/-!
# Linear Schedule Recurrence & Byte-Reversal Bridge for SHA-512

Provides `rev64_eq_beU64_leBytes64` and the linear ($O(1)$ lookup over the 80-word `foldl`
schedule) `sha512W` recurrence for `sha2::sha512::compress512` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs

open Arm64 (rev64 leBytes64)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref (
  beU64OfBytes sha512SmallSigma0 sha512SmallSigma1 sha512Schedule
)

/-! ## 1. 64-Bit Byte-Reversal Bridge -/

private theorem shl8_or_eq_append64 {w : Nat} (x : BitVec w) (b : BitVec 8) :
    (x.zeroExtend 64 <<< 8) ||| b.zeroExtend 64 = (x ++ b).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 64 by omega, BitVec.getLsbD_of_ge b i (by omega)]

theorem rev64_eq_beU64_leBytes64 (w : BitVec 64) :
    rev64 w = beU64OfBytes (leBytes64 w) := by
  unfold rev64 leBytes64 beU64OfBytes; dsimp only [List.foldl]
  rw [show (0#64 <<< 8 ||| (w.extractLsb' 0 8).zeroExtend 64) =
      (w.extractLsb' 0 8).zeroExtend 64 by simp]
  iterate 7 rw [shl8_or_eq_append64]
  exact (BitVec.setWidth_eq _).symm

/-! ## 2. Linear Message Schedule (`sha512W`) -/

private def sha512ScheduleStep (ws : List (BitVec 64)) (i : Nat) : List (BitVec 64) :=
  let next := ws.getD i 0#64 + sha512SmallSigma0 (ws.getD (i + 1) 0#64) +
    ws.getD (i + 9) 0#64 + sha512SmallSigma1 (ws.getD (i + 14) 0#64)
  ws ++ [next]

private def sha512ScheduleN (n : Nat) (w16 : List (BitVec 64)) : List (BitVec 64) :=
  (List.range n).foldl sha512ScheduleStep (w16.take 16)

/-- Linear ($O(1)$ lookup over the 80-word `foldl` schedule) `i`-th schedule word `W_i`. -/
def sha512W (block : List (BitVec 8)) (i : Nat) : BitVec 64 :=
  (sha512ScheduleN 64
    ((List.range 16).map fun j => beU64OfBytes ((block.drop (8 * j)).take 8))).getD i 0#64

theorem sha512Schedule_getD_eq_sha512W (block : List (BitVec 8)) (i : Nat) :
    (sha512Schedule
      ((List.range 16).map fun j => beU64OfBytes ((block.drop (8 * j)).take 8))).getD i 0#64 =
      sha512W block i := by
  unfold sha512W sha512Schedule sha512ScheduleN sha512ScheduleStep; rfl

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

private theorem sha512ScheduleN_succ (n : Nat) (w16 : List (BitVec 64)) :
    sha512ScheduleN (n + 1) w16 = sha512ScheduleStep (sha512ScheduleN n w16) n := by
  unfold sha512ScheduleN
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

attribute [local irreducible] sha512ScheduleN

private theorem sha512ScheduleN_spec (block : List (BitVec 8)) (n : Nat) :
    let w16 := (List.range 16).map fun j => beU64OfBytes ((block.drop (8 * j)).take 8)
    (sha512ScheduleN n w16).length = 16 + n ∧
      (∀ k < 16, (sha512ScheduleN n w16).getD k 0#64 = beU64OfBytes ((block.drop (8 * k)).take 8)) ∧
      (∀ k, 16 ≤ k → k < 16 + n →
        (sha512ScheduleN n w16).getD k 0#64 =
          (sha512ScheduleN n w16).getD (k - 16) 0#64 +
            sha512SmallSigma0 ((sha512ScheduleN n w16).getD (k - 15) 0#64) +
            (sha512ScheduleN n w16).getD (k - 7) 0#64 +
            sha512SmallSigma1 ((sha512ScheduleN n w16).getD (k - 2) 0#64)) := by
  intro w16
  induction n with
  | zero =>
    have h0 : sha512ScheduleN 0 w16 = w16 := by
      unfold sha512ScheduleN; exact List.take_of_length_le (by simp [w16])
    rw [h0]
    refine ⟨by simp [w16], fun k hk => ?_, fun k h16 hk => by omega⟩
    simp [w16, List.getD_eq_getElem?_getD, hk]
  | succ n ih =>
    rcases ih with ⟨hlen, hlt16, hge16⟩
    rw [sha512ScheduleN_succ]; unfold sha512ScheduleStep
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

theorem sha512W_lt_16 (block : List (BitVec 8)) (i : Nat) (hi : i < 16 := by decide) :
    sha512W block i = beU64OfBytes ((block.drop (8 * i)).take 8) :=
  (sha512ScheduleN_spec block 64).2.1 i hi

theorem sha512W_ge_16 (block : List (BitVec 8)) (i : Nat)
    (h16 : 16 ≤ i := by decide) (hi80 : i < 80 := by decide) :
    sha512W block i =
      sha512W block (i - 16) + sha512SmallSigma0 (sha512W block (i - 15)) +
        sha512W block (i - 7) + sha512SmallSigma1 (sha512W block (i - 2)) :=
  (sha512ScheduleN_spec block 64).2.2 i h16 (by omega)

end LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
