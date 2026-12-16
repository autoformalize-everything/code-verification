/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccak -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccakProof
import ProofLib.Solvers

/-!
# Soundness of Closure-Free Bounded `SampleNTT`

Proves `0 sorry` soundness for `fastSampleNttBounded` (`fastSampleNttBounded_sound`) and exports
`sampleNtt_eq_of_extra` for reuse across Kyber / ML-KEM evaluators.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak

open CryptoGames.SHA3 (
  KeccakState keccakAbsorb keccakExtractRate keccakF1600 keccakPermuteN keccakSqueezeBlocks
  unpackLane64
)
open CryptoGames.MLKEM (
  Shake128SeedTerminates mlkemQ parseRej12Candidates sampleNtt shake128FirstBlocks
)

/-! ## 1. `parseRej12Candidates` Structural Lemmas -/

private def parseRej12Triple (b0 b1 b2 : BitVec 8) : List Nat :=
  let d1 := b0.toNat + 256 * (b1.toNat % 16)
  let d2 := (b1.toNat / 16) + 16 * b2.toNat
  (if d1 < mlkemQ then [d1] else []) ++ (if d2 < mlkemQ then [d2] else [])

private theorem toArray_getD_eq_list_getD {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
  by_cases h : i < xs.length <;> simp [h]

private theorem parseRej12Candidates_cons3 (b0 b1 b2 : BitVec 8) (rest : List (BitVec 8)) :
    parseRej12Candidates (b0 :: b1 :: b2 :: rest) =
      parseRej12Triple b0 b1 b2 ++ parseRej12Candidates rest := by
  unfold parseRej12Candidates parseRej12Triple
  simp only [List.size_toArray, toArray_getD_eq_list_getD]
  have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by simp; omega
  rw [hdiv, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
  congr 1

private theorem parseRej12Candidates_append :
    ∀ (k : Nat) {a b : List (BitVec 8)}, a.length = 3 * k →
      parseRej12Candidates (a ++ b) = parseRej12Candidates a ++ parseRej12Candidates b
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | k + 1, a, b, h => by
    rcases a with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;> simp at h <;> try omega
    rw [List.cons_append, List.cons_append, List.cons_append,
      parseRej12Candidates_cons3, parseRej12Candidates_cons3,
      parseRej12Candidates_append k (by omega), List.append_assoc]

/-! ## 2. Direct 3-Lane Candidate Extraction Equivalences -/

private theorem d1_intra (w : BitVec 64) (s : Nat) :
    ((w >>> s).truncate 8).toNat + 256 * (((w >>> (s + 8)).truncate 8).toNat % 16) =
      Nat.land (Nat.shiftRight w.toNat s) 0xfff := by
  change _ = (w.toNat >>> s) &&& (2 ^ 12 - 1)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [show 2 ^ (s + 8) = 2 ^ s * 256 by rw [Nat.pow_add], ← Nat.div_div_eq_div_mul]
  change (w.toNat / 2 ^ s) % 256 + 256 * (((w.toNat / 2 ^ s / 256) % 256) % 16) =
    (w.toNat / 2 ^ s) % 4096
  generalize w.toNat / 2 ^ s = q; omega

private theorem d2_intra (w : BitVec 64) (s : Nat) :
    ((w >>> s).truncate 8).toNat / 16 + 16 * ((w >>> (s + 8)).truncate 8).toNat =
      Nat.land (Nat.shiftRight w.toNat (s + 4)) 0xfff := by
  change _ = (w.toNat >>> (s + 4)) &&& (2 ^ 12 - 1)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [show 2 ^ (s + 8) = 2 ^ s * 256 by rw [Nat.pow_add],
    show 2 ^ (s + 4) = 2 ^ s * 16 by rw [Nat.pow_add],
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  change (w.toNat / 2 ^ s) % 256 / 16 + 16 * ((w.toNat / 2 ^ s / 256) % 256) =
    (w.toNat / 2 ^ s / 16) % 4096
  generalize w.toNat / 2 ^ s = q; omega

private theorem d_cross_4_8 (w0 w1 : BitVec 64) :
    ((w0 >>> 56).truncate 8).toNat / 16 + 16 * ((w1 >>> 0).truncate 8).toNat =
      Nat.add (Nat.shiftRight w0.toNat 60) (Nat.shiftLeft (Nat.land w1.toNat 0xff) 4) := by
  have hw0 := w0.isLt
  change _ = (w0.toNat >>> 60) + ((w1.toNat &&& (2 ^ 8 - 1)) <<< 4)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  nat_divmod

private theorem d_cross_8_4 (w1 w2 : BitVec 64) :
    ((w1 >>> 56).truncate 8).toNat + 256 * (((w2 >>> 0).truncate 8).toNat % 16) =
      Nat.add (Nat.shiftRight w1.toNat 56) (Nat.shiftLeft (Nat.land w2.toNat 0xf) 8) := by
  have hw1 := w1.isLt
  change _ = (w1.toNat >>> 56) + ((w2.toNat &&& (2 ^ 4 - 1)) <<< 8)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  nat_divmod

private theorem nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) :=
  Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])

private theorem pushRej12C_eq {α : Type} (d : Nat) (acc : List Nat) (cnt : Nat)
    (k : List Nat → Nat → α) :
    pushRej12C d acc cnt k =
      let xs := if d < mlkemQ then [d] else []
      k (xs.reverse ++ acc) (cnt + xs.length) := by
  unfold pushRej12C mlkemQ; rw [forceNat_eq, nat_blt_eq_decide]
  by_cases h : d < 3329 <;> simp [h]

private def rej12Lanes3 (w0 w1 w2 : BitVec 64) : List Nat :=
  let f (d : Nat) := if d < mlkemQ then [d] else []
  f (Nat.land w0.toNat 0xfff) ++ f (Nat.land (Nat.shiftRight w0.toNat 12) 0xfff) ++
  f (Nat.land (Nat.shiftRight w0.toNat 24) 0xfff) ++ f (Nat.land (Nat.shiftRight w0.toNat 36) 0xfff) ++
  f (Nat.land (Nat.shiftRight w0.toNat 48) 0xfff) ++
  f (Nat.add (Nat.shiftRight w0.toNat 60) (Nat.shiftLeft (Nat.land w1.toNat 0xff) 4)) ++
  f (Nat.land (Nat.shiftRight w1.toNat 8) 0xfff) ++ f (Nat.land (Nat.shiftRight w1.toNat 20) 0xfff) ++
  f (Nat.land (Nat.shiftRight w1.toNat 32) 0xfff) ++ f (Nat.land (Nat.shiftRight w1.toNat 44) 0xfff) ++
  f (Nat.add (Nat.shiftRight w1.toNat 56) (Nat.shiftLeft (Nat.land w2.toNat 0xf) 8)) ++
  f (Nat.land (Nat.shiftRight w2.toNat 4) 0xfff) ++ f (Nat.land (Nat.shiftRight w2.toNat 16) 0xfff) ++
  f (Nat.land (Nat.shiftRight w2.toNat 28) 0xfff) ++ f (Nat.land (Nat.shiftRight w2.toNat 40) 0xfff) ++
  f (Nat.land (Nat.shiftRight w2.toNat 52) 0xfff)

private theorem parseRej12Candidates_3lanes (w0 w1 w2 : BitVec 64) :
    parseRej12Candidates (unpackLane64 w0 ++ unpackLane64 w1 ++ unpackLane64 w2) =
      rej12Lanes3 w0 w1 w2 := by
  have h0 : ((w0 >>> 0).truncate 8).toNat + 256 * (((w0 >>> 8).truncate 8).toNat % 16) =
      Nat.land w0.toNat 0xfff := by simpa [Nat.shiftRight_zero] using d1_intra w0 0
  unfold unpackLane64 rej12Lanes3
  simp only [List.cons_append, List.nil_append, parseRej12Candidates_cons3,
    show parseRej12Candidates [] = [] from rfl, List.append_nil, parseRej12Triple, h0,
    d2_intra w0 8, d1_intra w0 24, d2_intra w0 32, d1_intra w0 48, d_cross_4_8 w0 w1,
    d1_intra w1 8, d2_intra w1 16, d1_intra w1 32, d2_intra w1 40, d_cross_8_4 w1 w2,
    d2_intra w2 0, d1_intra w2 16, d2_intra w2 24, d1_intra w2 40, d2_intra w2 48, List.append_assoc]

private theorem parse3LanesRej12C_eq {α : Type} (w0 w1 w2 : BitVec 64)
    (acc : List Nat) (cnt : Nat) (k : List Nat → Nat → α) :
    parse3LanesRej12C w0.toNat w1.toNat w2.toNat acc cnt k =
      let cands := parseRej12Candidates (unpackLane64 w0 ++ unpackLane64 w1 ++ unpackLane64 w2)
      k (cands.reverse ++ acc) (cnt + cands.length) := by
  rw [parseRej12Candidates_3lanes]; unfold parse3LanesRej12C rej12Lanes3
  simp only [pushRej12C_eq, forceNat_eq, List.reverse_append, List.append_assoc,
    List.length_append, Nat.add_assoc]

private theorem parseRej12Candidates_extract21 (s : KeccakState) :
    parseRej12Candidates (keccakExtractRate 21 s) =
      parseRej12Candidates (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64) ++ unpackLane64 (s.getD 2 0#64)) ++
      parseRej12Candidates (unpackLane64 (s.getD 3 0#64) ++ unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64)) ++
      parseRej12Candidates (unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64) ++ unpackLane64 (s.getD 8 0#64)) ++
      parseRej12Candidates (unpackLane64 (s.getD 9 0#64) ++ unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64)) ++
      parseRej12Candidates (unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64) ++ unpackLane64 (s.getD 14 0#64)) ++
      parseRej12Candidates (unpackLane64 (s.getD 15 0#64) ++ unpackLane64 (s.getD 16 0#64) ++ unpackLane64 (s.getD 17 0#64)) ++
      parseRej12Candidates (unpackLane64 (s.getD 18 0#64) ++ unpackLane64 (s.getD 19 0#64) ++ unpackLane64 (s.getD 20 0#64)) := by
  have hlen : ∀ w0 w1 w2, (unpackLane64 w0 ++ unpackLane64 w1 ++ unpackLane64 w2).length = 3 * 8 :=
    fun _ _ _ => rfl
  have hex : keccakExtractRate 21 s =
      (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64) ++ unpackLane64 (s.getD 2 0#64)) ++
      ((unpackLane64 (s.getD 3 0#64) ++ unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64)) ++
      ((unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64) ++ unpackLane64 (s.getD 8 0#64)) ++
      ((unpackLane64 (s.getD 9 0#64) ++ unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64)) ++
      ((unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64) ++ unpackLane64 (s.getD 14 0#64)) ++
      ((unpackLane64 (s.getD 15 0#64) ++ unpackLane64 (s.getD 16 0#64) ++ unpackLane64 (s.getD 17 0#64)) ++
      (unpackLane64 (s.getD 18 0#64) ++ unpackLane64 (s.getD 19 0#64) ++ unpackLane64 (s.getD 20 0#64))))))) := by
    unfold keccakExtractRate
    rw [show List.range 21 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] from rfl]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hex]
  repeat rw [parseRej12Candidates_append 8 (hlen _ _ _)]
  simp only [List.append_assoc]

private theorem parseBlock21Rej12C_ofState {α : Type} (s : KeccakState)
    (acc : List Nat) (cnt : Nat) (k : List Nat → Nat → α) :
    parseBlock21Rej12C (Keccak25.ofState s) acc cnt k =
      let cands := parseRej12Candidates (keccakExtractRate 21 s)
      k (cands.reverse ++ acc) (cnt + cands.length) := by
  unfold parseBlock21Rej12C Keccak25.ofState; dsimp only
  rw [parseRej12Candidates_extract21]
  simp only [parse3LanesRej12C_eq, List.reverse_append, List.append_assoc, List.length_append, Nat.add_assoc]

/-! ## 3. Incremental Squeeze Prefix & `sampleNtt` Soundness -/

private theorem keccakPermuteN_succ_right :
    ∀ (n : Nat) (s : KeccakState), keccakPermuteN (n + 1) s = keccakF1600 (keccakPermuteN n s)
  | 0, _ => rfl
  | n + 1, s => by simp only [keccakPermuteN]; exact keccakPermuteN_succ_right n (keccakF1600 s)

private theorem keccakSqueezeBlocks_21_succ :
    ∀ (m : Nat) (s : KeccakState),
      keccakSqueezeBlocks 21 (m + 1) s =
        keccakSqueezeBlocks 21 m s ++ keccakExtractRate 21 (keccakPermuteN m s)
  | 0, _ | 1, _ => by simp [keccakSqueezeBlocks, keccakPermuteN]
  | m + 2, s => by
    change keccakExtractRate 21 s ++ keccakSqueezeBlocks 21 (m + 2) (keccakF1600 s) = _
    rw [keccakSqueezeBlocks_21_succ (m + 1) (keccakF1600 s), ← List.append_assoc]; rfl

private theorem keccakExtractRate_21_length (s : KeccakState) :
    (keccakExtractRate 21 s).length = 168 := by
  unfold keccakExtractRate
  rw [show List.range 21 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] from rfl]
  rfl

private theorem keccakSqueezeBlocks_21_length :
    ∀ (m : Nat) (s : KeccakState), (keccakSqueezeBlocks 21 m s).length = 168 * m
  | 0, _ => rfl
  | 1, _ => by simp [keccakSqueezeBlocks, keccakExtractRate_21_length]
  | m + 2, _ => by
    simp only [keccakSqueezeBlocks, List.length_append, keccakExtractRate_21_length,
      keccakSqueezeBlocks_21_length (m + 1)]
    omega

private theorem keccakSqueezeBlocks_21_prefix :
    ∀ (m n : Nat) (s : KeccakState), m ≤ n →
      ∃ tail, keccakSqueezeBlocks 21 n s = keccakSqueezeBlocks 21 m s ++ tail
  | 0, n, s, _ => ⟨keccakSqueezeBlocks 21 n s, rfl⟩
  | 1, 0, _, h | _ + 2, 0, _, h | _ + 2, 1, _, h => absurd h (by omega)
  | 1, 1, _, _ => ⟨[], by simp [keccakSqueezeBlocks]⟩
  | 1, n + 2, s, _ => ⟨keccakSqueezeBlocks 21 (n + 1) (keccakF1600 s), rfl⟩
  | m + 2, n + 2, s, h => by
    obtain ⟨tail, htail⟩ :=
      keccakSqueezeBlocks_21_prefix (m + 1) (n + 1) (keccakF1600 s) (by omega)
    exact ⟨tail, by simp only [keccakSqueezeBlocks, htail, List.append_assoc]⟩

private theorem shake128_take_of_le (cap : Nat) {seed34 : List (BitVec 8)} {m n : Nat}
    (hmn : m ≤ n)
    (hge : cap ≤ (parseRej12Candidates (shake128FirstBlocks seed34 m)).length) :
    (parseRej12Candidates (shake128FirstBlocks seed34 n)).take cap =
      (parseRej12Candidates (shake128FirstBlocks seed34 m)).take cap := by
  unfold shake128FirstBlocks at hge ⊢
  set s0 := keccakAbsorb 21 0x1f#8 seed34
  obtain ⟨tail, htail⟩ := keccakSqueezeBlocks_21_prefix m n s0 hmn
  rw [htail, parseRej12Candidates_append (56 * m) (by rw [keccakSqueezeBlocks_21_length]; omega),
    List.take_append_of_le_length hge]

/-- If `extra + 3` SHAKE-128 blocks already yield at least 256 rejection-sampling candidates, then
`Shake128SeedTerminates seed34` holds and `sampleNtt seed34` equals the first 256 candidates. -/
theorem sampleNtt_eq_of_extra {seed34 : List (BitVec 8)} {extra : Nat}
    (hge : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).length) :
    Shake128SeedTerminates seed34 ∧
    sampleNtt seed34 =
      ((parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).take 256).toArray := by
  have hterm : Shake128SeedTerminates seed34 := ⟨extra, hge⟩
  refine ⟨hterm, ?_⟩
  have hdite : sampleNtt seed34 =
      ((parseRej12Candidates
        (shake128FirstBlocks seed34 (Classical.choose hterm + 3))).take 256).toArray := by
    classical exact dite_eq_left_of_eq_true (eq_true hterm)
  rw [hdite]
  apply congrArg List.toArray
  rcases Nat.le_total (Classical.choose hterm + 3) (extra + 3) with hle | hle
  · exact (shake128_take_of_le 256 hle (Classical.choose_spec hterm)).symm
  · exact shake128_take_of_le 256 hle hge

private theorem parseRej12Candidates_squeeze_succ (s0 : KeccakState) (m : Nat) :
    parseRej12Candidates (keccakSqueezeBlocks 21 (m + 1) s0) =
      parseRej12Candidates (keccakSqueezeBlocks 21 m s0) ++
        parseRej12Candidates (keccakExtractRate 21 (keccakPermuteN m s0)) := by
  rw [keccakSqueezeBlocks_21_succ]
  exact parseRej12Candidates_append (56 * m) (by rw [keccakSqueezeBlocks_21_length]; omega)

private theorem shake128_step_cands (seed34 : List (BitVec 8)) (extra : Nat) :
    parseRej12Candidates (shake128FirstBlocks seed34 ((extra + 1) + 3)) =
      parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3)) ++
        parseRej12Candidates (keccakExtractRate 21
          (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed34))) := by
  unfold shake128FirstBlocks
  rw [show (extra + 1) + 3 = (extra + 3) + 1 by omega, parseRej12Candidates_squeeze_succ]

private theorem shake128_first3_cands (seed34 : List (BitVec 8)) :
    let s0 := keccakAbsorb 21 0x1f#8 seed34
    parseRej12Candidates (keccakExtractRate 21 s0) ++
      parseRej12Candidates (keccakExtractRate 21 (keccakF1600 s0)) ++
      parseRej12Candidates (keccakExtractRate 21 (keccakF1600 (keccakF1600 s0))) =
    parseRej12Candidates (shake128FirstBlocks seed34 3) := by
  set s0 := keccakAbsorb 21 0x1f#8 seed34
  have h12 : parseRej12Candidates (keccakExtractRate 21 s0) ++
      parseRej12Candidates (keccakExtractRate 21 (keccakF1600 s0)) =
      parseRej12Candidates (keccakSqueezeBlocks 21 2 s0) := by
    simpa [keccakSqueezeBlocks, keccakPermuteN] using (parseRej12Candidates_squeeze_succ s0 1).symm
  dsimp only; rw [h12]
  simpa [shake128FirstBlocks, keccakPermuteN] using (parseRej12Candidates_squeeze_succ s0 2).symm

private theorem fastSampleNttExtraLoop_sound {seed34 : List (BitVec 8)} :
    ∀ (fuel extra : Nat) {poly : List Nat},
      fastSampleNttExtraLoop fuel
        (Keccak25.ofState (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed34)))
        (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).reverse
        (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).length = some poly →
      Shake128SeedTerminates seed34 ∧ sampleNtt seed34 = poly.toArray ∧ poly.length = 256
  | 0, _, _, h => nomatch h
  | fuel + 1, extra, poly, h => by
    unfold fastSampleNttExtraLoop at h
    rw [fastKeccakF1600_ofState, forceK25_eq, parseBlock21Rej12C_ofState,
      ← keccakPermuteN_succ_right (extra + 2)] at h
    dsimp only at h
    rw [← List.reverse_append, ← List.length_append, ← shake128_step_cands seed34 extra,
      nat_blt_eq_decide] at h
    by_cases hlt : (parseRej12Candidates (shake128FirstBlocks seed34 ((extra + 1) + 3))).length < 256
    · simp only [hlt, decide_true, ↓reduceIte] at h
      exact fastSampleNttExtraLoop_sound fuel (extra + 1) h
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse,
        Option.some.injEq] at h
      subst h; have hge : 256 ≤ _ := Nat.le_of_not_lt hlt
      obtain ⟨hterm, heq⟩ := sampleNtt_eq_of_extra hge
      exact ⟨hterm, heq, by simp [hge]⟩

/-- Full soundness of `fastSampleNttBounded`: returning `some poly` witnesses
`Shake128SeedTerminates seed34`, exact equality `sampleNtt seed34 = poly.toArray`,
and `poly.length = 256`. -/
theorem fastSampleNttBounded_sound {seed34 : List (BitVec 8)} {maxBlocks : Nat} {poly : List Nat}
    (h : fastSampleNttBounded seed34 maxBlocks = some poly) :
    Shake128SeedTerminates seed34 ∧ sampleNtt seed34 = poly.toArray ∧ poly.length = 256 := by
  unfold fastSampleNttBounded at h; rw [nat_blt_eq_decide] at h
  by_cases hm : maxBlocks < 3
  · simp [hm] at h
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, fastAbsorb21_eq, forceK25_eq,
      fastKeccakF1600_ofState, parseBlock21Rej12C_ofState, List.append_nil, Nat.zero_add] at h
    rw [← List.reverse_append, ← List.reverse_append, ← List.length_append, ← List.length_append,
      shake128_first3_cands seed34, nat_blt_eq_decide] at h
    by_cases hlt : (parseRej12Candidates (shake128FirstBlocks seed34 3)).length < 256
    · simp only [hlt, decide_true, ↓reduceIte] at h
      exact fastSampleNttExtraLoop_sound (Nat.sub maxBlocks 3) 0 h
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse,
        Option.some.injEq] at h
      subst h; have hge : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 (0 + 3))).length :=
        by simpa using Nat.le_of_not_lt hlt
      obtain ⟨hterm, heq⟩ := sampleNtt_eq_of_extra hge
      exact ⟨hterm, heq, by simp [hge]⟩

end Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak

end
