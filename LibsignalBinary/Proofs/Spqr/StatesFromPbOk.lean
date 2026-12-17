/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# SPQR v1.6.0 `States::from_pb` Pure `readSlice` / `writeSlice` Helpers (`StatesFromPbOk`)

Pure byte-slice reduction lemmas for the shared `Ok` epilogue (`0x26d0..0x2804`) in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbOk

open Arm64
open AtomSep.Pure (readSlice readSlice_length)

theorem leBytes64_word64_readSlice8 (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hlen : (readSlice bs off 8).length = 8 := readSlice_length h
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem leBytes128_word128_readSlice16 (bs : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 16) 0) = readSlice bs off 16 := by
  have hlen : (readSlice bs off 16).length = 16 := readSlice_length h
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem readSlice_adj_append (bs : List (BitVec 8)) (off m n : Nat)
    (h : off + m + n ≤ bs.length) :
    readSlice bs off m ++ readSlice bs (off + m) n = readSlice bs off (m + n) := by
  unfold readSlice
  let d := bs.drop off
  have h2 : (d.take m).length = m := by simp [d, List.length_take]; omega
  rw [show bs.drop (off + m) = d.drop m by simp only [d, List.drop_drop]]
  exact (calc d.take (m + n) = (d.take m ++ d.drop m).take (m + n) := by rw [List.take_append_drop]
    _ = d.take m ++ (d.drop m).take n := by
      rw [List.take_append, List.take_of_length_le (by omega), h2, Nat.add_sub_cancel_left]).symm

theorem truncate8_word32_exact4 (b4 : List (BitVec 8)) (h : b4.length = 4) :
    (BitVec.zeroExtend 64 (word32OfBytesLE b4 0)).truncate 8 = b4.getD 0 0#8 := by
  rcases b4 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try simp at h
  have hle : leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0) = [c0, c1, c2, c3] := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [c0, c1, c2, c3]) (by simp)]; rfl
  have h0 : (leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0))[0]? = some c0 := by rw [hle]; rfl
  have hex : (leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0))[0]? =
      some ((word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8) := rfl
  have heq : (word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8 = c0 := Option.some.inj (hex.symm.trans h0)
  rw [show (BitVec.zeroExtend 64 (word32OfBytesLE [c0, c1, c2, c3] 0)).truncate 8 =
    (word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8 by bv_omega, heq]; rfl

theorem x28_bytes7_eq (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes16 ((w >>> 32).truncate 16) ++ [((w >>> 48).truncate 8)] =
      (leBytes64 w).take 7 := by
  simp only [leBytes32, leBytes16, leBytes64, List.take, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi; simp [← Nat.add_assoc, show 8 + i < 16 by omega]; try omega)

end LibsignalBinary.Proofs.Spqr.StatesFromPbOk
