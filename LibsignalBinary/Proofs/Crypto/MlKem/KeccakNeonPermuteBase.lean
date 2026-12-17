/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import

/-!
# Shared `Keccak-f[1600]` Division & Multi-Rate Padding Algebra (`KeccakNeonPermuteBase`)

Provides pure, `0-sorry` bridges shared across `KeccakNeon72`, `KeccakNeon72Pad`, and
`KeccakNeon136` (`LibsignalBinary`):
1. `dfracHalve` / `ptsTo_dfracHalve` for single-buffer dual-lane specialization.
2. `UMULH` magic-constant division bridges for `/ 136` (`< 2 ^ 32`) and `/ 72` (`< 72`).
3. FIPS 202 multi-rate `keccakPadBlocks` / `keccakAbsorb` / `keccakSponge` decomposition lemmas.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase

open AtomSep (Dfrac ptsTo)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakZeroState unpackLane64 keccakAbsorbBlock
  keccakPadBlocks keccakAbsorb keccakExtractRate keccakSqueezeBlocks keccakSponge
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakXorBlock keccakAbsorbBlock_eq_f1600_xor
)

/-! ## 1. Fractional Permission Halving & `UMULH` Division Bridges -/

/-- Halve an `.own q` fraction or duplicate `.discarded` for single-buffer dual-lane calls. -/
@[expose] def dfracHalve : Dfrac → Dfrac
  | .own q => .own q.div2
  | .discarded => .discarded

theorem ptsTo_dfracHalve (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = (ptsTo addr (dfracHalve dq) bs ∗ ptsTo addr (dfracHalve dq) bs) := by
  cases dq with
  | own q => exact AtomSep.ptsTo_halve addr q bs
  | discarded => exact AtomSep.pers_dup (ptsTo addr .discarded bs)

private theorem umulh_lsr_toNat (len sh : Nat) (magic : BitVec 64) (hlen : len < 2 ^ 64) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * magic.zeroExtend 128) >>> 64).truncate 64) >>> sh) =
      BitVec.ofNat 64 (len * magic.toNat / (2 ^ 64 * 2 ^ sh)) := by
  have hm := magic.isLt
  have h128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt (show len < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show magic.toNat < 2 ^ 128 by omega)]
  have hprod : len * magic.toNat < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_sub_one_of_lt hlen) (Nat.le_sub_one_of_lt hm)) (by decide)
  have hhi : len * magic.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [h128]; exact hprod)
  rw [Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hhi, Nat.div_div_eq_div_mul]
  exact (Nat.mod_eq_of_lt (by rw [← Nat.div_div_eq_div_mul]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hhi)).symm

theorem umulh_lsr7_eq_div136 {len : Nat} (hlen : len < 2 ^ 32) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * (0xf0f0f0f0f0f0f0f1#64).zeroExtend 128) >>> 64).truncate 64) >>> 7) =
      BitVec.ofNat 64 (len / 136) := by
  rw [umulh_lsr_toNat len 7 0xf0f0f0f0f0f0f0f1#64 (by omega)]; congr 1
  have hc : (0xf0f0f0f0f0f0f0f1#64 : BitVec 64).toNat = 17361641481138401521 := by decide
  have hdiv := Nat.div_add_mod len 136; have hrem := Nat.mod_lt len (show 0 < 136 by decide)
  rw [hc]; omega

theorem umulh_lsr6_eq_zero_of_lt72 {len : Nat} (hlen : len < 72) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * (0xe38e38e38e38e38f#64).zeroExtend 128) >>> 64).truncate 64) >>> 6) =
      0#64 := by
  rw [umulh_lsr_toNat len 6 0xe38e38e38e38e38f#64 (by omega)]
  have hc : (0xe38e38e38e38e38f#64 : BitVec 64).toNat = 16397105843297379215 := by decide
  rw [hc, show len * 16397105843297379215 / (2 ^ 64 * 2 ^ 6) = 0 by omega]

theorem add_lsl4_lsl3_eq_mul136 (k : Nat) :
    ((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3) = BitVec.ofNat 64 (136 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  have h2_4 : (2 : Nat) ^ 4 = 16 := by decide
  have h2_3 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h2_4, h2_3]
  omega

/-! ## 2. FIPS 202 Multi-Rate Padding & Sponge Decomposition -/

/-- Final padded `rateBytes`-byte block of FIPS 202 `keccakPadBlocks`. -/
def keccakLastBlock (rateBytes : Nat) (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    List (BitVec 8) :=
  let fullCount := msg.length / rateBytes
  let remLen := msg.length % rateBytes
  let tailBytes := msg.drop (fullCount * rateBytes)
  (List.range rateBytes).map fun j =>
    let base : BitVec 8 :=
      if j < remLen then tailBytes.getD j 0#8
      else if j == remLen then dsByte
      else 0#8
    if j == rateBytes - 1 then base ^^^ 0x80#8 else base

@[simp] theorem keccakLastBlock_length (rateBytes : Nat) (dsByte : BitVec 8)
    (msg : List (BitVec 8)) :
    (keccakLastBlock rateBytes dsByte msg).length = rateBytes := by
  simp [keccakLastBlock]

/-- Absorb the first `k` full `rateBytes`-byte blocks of `msg`. -/
def keccakAbsorbPrefix (rateLanes : Nat) (msg : List (BitVec 8)) (k : Nat) : KeccakState :=
  ((List.range k).map fun i => (msg.drop (i * (8 * rateLanes))).take (8 * rateLanes)).foldl
    (keccakAbsorbBlock rateLanes) keccakZeroState

@[simp] theorem keccakAbsorbPrefix_zero (rateLanes : Nat) (msg : List (BitVec 8)) :
    keccakAbsorbPrefix rateLanes msg 0 = keccakZeroState := by
  unfold keccakAbsorbPrefix; rfl

theorem keccakAbsorbPrefix_succ (rateLanes : Nat) (msg : List (BitVec 8)) (k : Nat) :
    keccakAbsorbPrefix rateLanes msg (k + 1) =
      keccakF1600 (keccakXorBlock rateLanes (keccakAbsorbPrefix rateLanes msg k)
        ((msg.drop (k * (8 * rateLanes))).take (8 * rateLanes))) := by
  unfold keccakAbsorbPrefix
  rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
    List.foldl_nil, keccakAbsorbBlock_eq_f1600_xor]

theorem keccakAbsorb_eq_final {rateLanes : Nat} (hrate : 0 < rateLanes)
    (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    keccakAbsorb rateLanes dsByte msg =
      keccakF1600 (keccakXorBlock rateLanes
        (keccakAbsorbPrefix rateLanes msg (msg.length / (8 * rateLanes)))
        (keccakLastBlock (8 * rateLanes) dsByte msg)) := by
  unfold keccakAbsorb keccakPadBlocks keccakAbsorbPrefix keccakLastBlock
  have hne : (8 * rateLanes == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, keccakAbsorbBlock_eq_f1600_xor]

/-- Match the exact stack buffer `tail ++ [dsByte] ++ zeros` with last byte OR'd by `0x80#8`
    against `keccakLastBlock rateBytes dsByte msg` whenever `dsByte &&& 0x80#8 = 0#8`. -/
theorem stackPadBlock_eq_keccakLastBlock {rateBytes : Nat} (hrate : 0 < rateBytes)
    {dsByte : BitVec 8} (hds : dsByte &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    let fullCount := msg.length / rateBytes
    let remLen := msg.length % rateBytes
    let tail := msg.drop (fullCount * rateBytes)
    let preLast := tail ++ [dsByte] ++ List.replicate (rateBytes - 1 - remLen) 0#8
    preLast.set (rateBytes - 1) (preLast.getD (rateBytes - 1) 0#8 ||| 0x80#8) =
      keccakLastBlock rateBytes dsByte msg := by
  dsimp only
  set fullCount := msg.length / rateBytes
  set remLen := msg.length % rateBytes
  set tail := msg.drop (fullCount * rateBytes)
  have hrem_lt : remLen < rateBytes := Nat.mod_lt msg.length hrate
  have hdiv : fullCount * rateBytes + remLen = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have htail_len : tail.length = remLen := by
    simp [tail]; omega
  set preLast := tail ++ [dsByte] ++ List.replicate (rateBytes - 1 - remLen) 0#8
  have hpre_len : preLast.length = rateBytes := by
    simp [preLast, htail_len]; omega
  have hget_pre : ∀ j : Nat, j < rateBytes →
      preLast.getD j 0#8 =
        if j < remLen then tail.getD j 0#8
        else if j == remLen then dsByte
        else 0#8 := by
    intro j hj
    dsimp only [preLast]
    rw [List.append_assoc, List.getD_eq_getElem?_getD]
    by_cases hj_lt : j < remLen
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      simp [hj_lt]
    · rw [List.getElem?_append_right (by omega), htail_len]
      by_cases hj_eq : j = remLen
      · subst hj_eq
        simp
      · have hpos : 0 < j - remLen := by omega
        rcases hsub : j - remLen with _ | k
        · omega
        · simp [hj_lt, beq_false_of_ne hj_eq]
  have horr_xor : ∀ b : BitVec 8, b &&& 0x80#8 = 0#8 → b ||| 0x80#8 = b ^^^ 0x80#8 := by decide
  unfold keccakLastBlock
  apply List.ext_getElem
  · simp [hpre_len]
  · intro j hj1 hj2
    have hj_lt : j < rateBytes := by simpa using hj2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hlast : j = rateBytes - 1
    · subst hlast
      rw [List.getElem_set_self (by omega), hget_pre (rateBytes - 1) (by omega)]
      have hnlt : ¬ (rateBytes - 1 < remLen) := by omega
      simp only [beq_self_eq_true, hnlt, ↓reduceIte]
      split
      · exact horr_xor dsByte hds
      · rfl
    · rw [List.getElem_set_ne (Ne.symm hlast)]
      simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte]
      have hgd := hget_pre j hj_lt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hgd

private theorem keccakSponge_eq_extract_prefix (rate n : Nat) (ds : BitVec 8)
    (hpos : 0 < n) (hn : n ≤ rate) (msg : List (BitVec 8)) :
    keccakSponge rate ds (8 * n) msg =
      ((List.range n).map fun idx => unpackLane64 ((keccakAbsorb rate ds msg).getD idx 0#64)).flatten := by
  unfold keccakSponge; dsimp only
  have hblocks : (8 * n + 8 * rate - 1) / (8 * rate) = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hsplit : List.range rate = List.range n ++ (List.range (rate - n)).map (n + ·) := by
    have := @List.range_add n (rate - n); rwa [Nat.add_sub_of_le hn] at this
  have hpfx : (((List.range n).map fun idx =>
      unpackLane64 ((keccakAbsorb rate ds msg).getD idx 0#64)).flatten).length = 8 * n := by
    simp [List.length_flatten, List.map_map, Function.comp_def,
      show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]; omega
  rw [hblocks]; unfold keccakSqueezeBlocks keccakExtractRate
  rw [hsplit, List.map_append, List.flatten_append]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hpfx]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem sha3_256List_eq_extract4 (msg : List (BitVec 8)) :
    sha3_256List msg =
      ((List.range 4).map fun idx => unpackLane64 ((keccakAbsorb 17 0x06#8 msg).getD idx 0#64)).flatten :=
  keccakSponge_eq_extract_prefix 17 4 0x06#8 (by decide) (by decide) msg

theorem shake256List_32_eq_extract4 (msg : List (BitVec 8)) :
    shake256List 32 msg =
      ((List.range 4).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten :=
  keccakSponge_eq_extract_prefix 17 4 0x1f#8 (by decide) (by decide) msg

theorem shake256List_128_eq_extract16 (msg : List (BitVec 8)) :
    shake256List 128 msg =
      ((List.range 16).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten :=
  keccakSponge_eq_extract_prefix 17 16 0x1f#8 (by decide) (by decide) msg

theorem sha3_512List_eq_extract8 (msg : List (BitVec 8)) :
    sha3_512List msg =
      ((List.range 8).map fun idx => unpackLane64 ((keccakAbsorb 9 0x06#8 msg).getD idx 0#64)).flatten :=
  keccakSponge_eq_extract_prefix 9 8 0x06#8 (by decide) (by decide) msg

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
