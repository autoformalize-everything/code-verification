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
import ProofLib.Solvers

/-!
# Exact Equivalence Proofs for `FastKeccak`

Proves `0 sorry` bit-exact equivalences between the closure-free `Keccak25` evaluators in
`FastKeccak.lean` and the trusted specifications in `CryptoGames.SHA3`:
- `fastKeccakRound_ofState`, `fastKeccakF1600_ofState`, `fastKeccakF1600_eq`
- `fastAbsorb{9,17,21}_eq`, `fastAbsorb{9,17,21}_toState`
- `extractRate21Append_ofState`, `fastSqueezeBlocks21_ofState`
- `fastSha3_256_eq`, `fastSha3_512_eq`, `fastShake256_eq`
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak

open CryptoGames.SHA3 (
  KeccakState keccakAbsorb keccakAbsorbBlock keccakExtractRate keccakF1600 keccakF1600Round
  keccakPadBlocks keccakRhoOffset keccakRoundConstants keccakSponge keccakSqueezeBlocks
  keccakZeroState laneGet packLane64 sha3_256List sha3_512List shake256List unpackLane64
)

/-! ## 1. Forcing Combinator Identities -/

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

theorem forceK25_eq {α : Type} (s : Keccak25) (k : Keccak25 → α) : forceK25 s k = k s := by
  cases s; rfl

private theorem forceListBV8Aux_eq {α : Type} :
    ∀ (bs acc : List (BitVec 8)) (k : List (BitVec 8) → α),
      forceListBV8Aux bs acc k = k (acc.reverse ++ bs)
  | [], _, _ => by simp [forceListBV8Aux]
  | b :: bs, acc, k => by
    unfold forceListBV8Aux
    rw [forceNat_eq, forceListBV8Aux_eq bs,
      show BitVec.ofNat 8 b.toNat = b from
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])]
    simp [List.reverse_cons, List.append_assoc]

theorem forceListBV8_eq {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) :
    forceListBV8 bs k = k bs :=
  forceListBV8Aux_eq bs [] k

private theorem forceListNatAux_eq {α : Type} :
    ∀ (xs acc : List Nat) (k : List Nat → α), forceListNatAux xs acc k = k (acc.reverse ++ xs)
  | [], _, _ => by simp [forceListNatAux]
  | x :: xs, acc, k => by
    simp only [forceListNatAux, forceNat_eq, forceListNatAux_eq xs (x :: acc) k,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem forceListNat_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    forceListNat xs k = k xs :=
  forceListNatAux_eq xs [] k

/-! ## 2. `Keccak25` / `KeccakState` Conversion & `Keccak-f[1600]` Equivalence -/

theorem Keccak25.toState_ofState {s : KeccakState} (hsz : s.size = 25) :
    (Keccak25.ofState s).toState = s := by
  rcases s with ⟨ws⟩
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hsz
  simp [Keccak25.ofState, Keccak25.toState, BitVec.ofNat_toNat]

private theorem nat_xor_toNat (x y : BitVec 64) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := by
  rw [BitVec.toNat_xor]; rfl

private theorem nat_and_toNat (x y : BitVec 64) : Nat.land x.toNat y.toNat = (x &&& y).toNat := by
  rw [BitVec.toNat_and]; rfl

private theorem nat_not_toNat (x : BitVec 64) : Nat.xor x.toNat mask64 = (~~~x).toNat := by
  have hm : mask64 = (BitVec.allOnes 64).toNat := rfl
  rw [hm, nat_xor_toNat, BitVec.xor_allOnes]

private theorem rotl64_toNat (x : BitVec 64) (r sr : Nat) (hr : r < 64) (hsr : r + sr = 64) :
    rotl64 x.toNat r sr = (x.rotateLeft r).toNat := by
  unfold rotl64
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hr, show 64 - r = sr by omega]
  change ((x.toNat <<< r) &&& (2 ^ 64 - 1)) ||| (x.toNat >>> sr) =
    (x.toNat <<< r) % 2 ^ 64 ||| (x.toNat >>> sr)
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem rotl64_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_rotateLeft]
  simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt]

private theorem array_ofFn_getD {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α)
    (hi : i < n) : (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

theorem fastKeccakRound_ofState (s : KeccakState) (rc : BitVec 64) :
    fastKeccakRound (Keccak25.ofState s) rc.toNat = Keccak25.ofState (keccakF1600Round s rc) := by
  unfold fastKeccakRound chi5 Keccak25.ofState keccakF1600Round laneGet
  simp (discharger := decide) only [forceNat_eq,
    nat_xor_toNat, nat_not_toNat, nat_and_toNat,
    rotl64_toNat, array_ofFn_getD, keccakRhoOffset, rotl64_zero]
  rfl

private theorem foldl_fastKeccakRound (s : KeccakState) (rcs : List (BitVec 64)) :
    (rcs.map BitVec.toNat).foldl fastKeccakRound (Keccak25.ofState s) =
      Keccak25.ofState (rcs.foldl keccakF1600Round s) := by
  induction rcs generalizing s with
  | nil => rfl
  | cons rc rest ih => simp only [List.map_cons, List.foldl_cons, fastKeccakRound_ofState, ih]

theorem fastKeccakF1600_ofState (s : KeccakState) :
    fastKeccakF1600 (Keccak25.ofState s) = Keccak25.ofState (keccakF1600 s) :=
  foldl_fastKeccakRound s keccakRoundConstants

private theorem keccakF1600_size (s : KeccakState) : (keccakF1600 s).size = 25 := by
  have hlast : keccakRoundConstants =
      keccakRoundConstants.take 23 ++ [0x8000000080008008#64] := rfl
  unfold keccakF1600
  rw [hlast, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [keccakF1600Round]

theorem fastKeccakF1600_eq (s : KeccakState) :
    (fastKeccakF1600 (Keccak25.ofState s)).toState = keccakF1600 s := by
  rw [fastKeccakF1600_ofState, Keccak25.toState_ofState (keccakF1600_size s)]

/-! ## 3. Byte Packing, Padding, and Streaming Absorb Equivalence -/

private theorem byte_shl_toNat (b : BitVec 8) (s : Nat) (hs : s ≤ 56) :
    (b.zeroExtend 64 <<< s).toNat = Nat.shiftLeft b.toNat s := by
  have hb : b.toNat < 2 ^ 8 := b.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  change (b.toNat <<< s) % 2 ^ 64 = b.toNat <<< s
  rw [Nat.shiftLeft_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos s)) ?_)
  have := Nat.mul_le_mul_left (2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  exact Nat.le_trans this (by decide)

private theorem packLane8_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    packLane8 b0 b1 b2 b3 b4 b5 b6 b7 =
      (packLane64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0).toNat := by
  unfold packLane8 packLane64
  have h0 : (b0.zeroExtend 64).toNat = b0.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := b0.isLt; omega)
  simp (discharger := decide) only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_or,
    h0, byte_shl_toNat]
  rfl

private theorem takeLane8_eq {α : Type} {bs : List (BitVec 8)} (hlen : 8 ≤ bs.length)
    (k : Nat → List (BitVec 8) → α) :
    takeLane8 bs k = k (packLane64 bs 0).toNat (bs.drop 8) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  unfold takeLane8; dsimp only
  rw [forceNat_eq, packLane8_eq b0 b1 b2 b3 b4 b5 b6 b7 rest]
  rfl

private theorem takeLane8_drop_eq {α : Type} {bs : List (BitVec 8)} {m : Nat}
    (hlen : m + 8 ≤ bs.length) (k : Nat → List (BitVec 8) → α) :
    takeLane8 (bs.drop m) k = k (packLane64 bs m).toNat (bs.drop (m + 8)) := by
  rw [takeLane8_eq (by list_solve), List.drop_drop]
  congr 1; unfold packLane64
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]

private theorem packLane64_take {bs : List (BitVec 8)} {n off : Nat} (h : off + 8 ≤ n) :
    packLane64 (bs.take n) off = packLane64 bs off := by
  unfold packLane64
  have hget : ∀ k, k < 8 → (bs.take n).getD (off + k) 0#8 = bs.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by omega)]
  have h0 := hget 0 (by decide); simp only [Nat.add_zero] at h0
  simp (discharger := decide) only [h0, hget]

local macro "prove_absorbBlockK" fn:ident : tactic =>
  `(tactic| (
    unfold $fn keccakAbsorbBlock
    rw [← fastKeccakF1600_ofState]
    unfold Keccak25.ofState; dsimp only
    rw [takeLane8_eq (by omega), forceNat_eq]
    repeat (rw [takeLane8_drop_eq (by omega), forceNat_eq])
    refine congrArg₂ _ (congrArg fastKeccakF1600 ?_) (congrArg (List.drop · _) (by decide))
    simp (discharger := decide) only [array_ofFn_getD, nat_xor_toNat, packLane64_take]
    rfl))

private theorem absorbBlock9K_ofState {α : Type} (s : KeccakState) {bs : List (BitVec 8)}
    (hlen : 72 ≤ bs.length) (k : Keccak25 → List (BitVec 8) → α) :
    absorbBlock9K (Keccak25.ofState s) bs k =
      k (Keccak25.ofState (keccakAbsorbBlock 9 s (bs.take 72))) (bs.drop 72) := by
  prove_absorbBlockK absorbBlock9K

private theorem absorbBlock17K_ofState {α : Type} (s : KeccakState) {bs : List (BitVec 8)}
    (hlen : 136 ≤ bs.length) (k : Keccak25 → List (BitVec 8) → α) :
    absorbBlock17K (Keccak25.ofState s) bs k =
      k (Keccak25.ofState (keccakAbsorbBlock 17 s (bs.take 136))) (bs.drop 136) := by
  prove_absorbBlockK absorbBlock17K

private theorem absorbBlock21K_ofState {α : Type} (s : KeccakState) {bs : List (BitVec 8)}
    (hlen : 168 ≤ bs.length) (k : Keccak25 → List (BitVec 8) → α) :
    absorbBlock21K (Keccak25.ofState s) bs k =
      k (Keccak25.ofState (keccakAbsorbBlock 21 s (bs.take 168))) (bs.drop 168) := by
  prove_absorbBlockK absorbBlock21K

private theorem zeroPadWith80_length : ∀ n, (zeroPadWith80 n).length = n
  | 0 | 1 => rfl
  | n + 2 => by simp [zeroPadWith80, zeroPadWith80_length (n + 1)]

private theorem zeroPadWith80_getElem :
    ∀ (n j : Nat) (hj : j < n),
      (zeroPadWith80 n)[j]'(by rw [zeroPadWith80_length]; exact hj) =
        if j == n - 1 then 0x80#8 else 0#8
  | 0, _, hj | 1, _ + 1, hj => absurd hj (by omega)
  | 1, 0, _ | _ + 2, 0, _ => rfl
  | n + 2, j + 1, hj => by
    simp only [zeroPadWith80, List.getElem_cons_succ, zeroPadWith80_getElem (n + 1) j (by omega)]
    by_cases h : j = n <;> simp [h]

private theorem padTailBytes_length (dsByte : BitVec 8) :
    ∀ (rem : Nat) (bs : List (BitVec 8)), (padTailBytes rem dsByte bs).length = rem
  | 0, [] | 0, _ :: _ | 1, [] | 1, _ :: _ => rfl
  | n + 2, [] => by simp [padTailBytes, zeroPadWith80_length]
  | n + 2, _ :: bs => by simp [padTailBytes, padTailBytes_length dsByte (n + 1) bs]

private theorem padTailBytes_getElem (dsByte : BitVec 8) :
    ∀ (rem : Nat) (bs : List (BitVec 8)), bs.length < rem →
      ∀ (j : Nat) (hj : j < rem),
        (padTailBytes rem dsByte bs)[j]'(by rw [padTailBytes_length]; exact hj) =
          let base : BitVec 8 :=
            if j < bs.length then bs.getD j 0#8
            else if j == bs.length then dsByte else 0#8
          if j == rem - 1 then base ^^^ 0x80#8 else base
  | 0, _, hlt, _, _ | 1, _ :: _, hlt, _, _ => absurd hlt (by simp)
  | 1, [], _, _ + 1, hj => absurd hj (by omega)
  | 1, [], _, 0, _ | _ + 2, [], _, 0, _ | _ + 2, _ :: _, _, 0, _ => by simp [padTailBytes]
  | n + 2, [], _, j + 1, hj => by
    simp only [padTailBytes, List.getElem_cons_succ, zeroPadWith80_getElem (n + 1) j (by omega)]
    by_cases h : j = n <;> simp [h]
  | n + 2, b :: bs, hlt, j + 1, hj => by
    simp only [padTailBytes, List.getElem_cons_succ,
      padTailBytes_getElem dsByte (n + 1) bs (by simp at hlt; omega) j (by omega),
      List.length_cons, List.getD_cons_succ]
    by_cases h1 : j = n <;> by_cases h2 : j < bs.length <;> by_cases h3 : j = bs.length <;>
      simp [h1, h2, h3]

private theorem keccakPadBlocks_spec (rateBytes : Nat) (hr : 0 < rateBytes) (dsByte : BitVec 8)
    (msg : List (BitVec 8)) :
    keccakPadBlocks rateBytes dsByte msg =
      ((List.range (msg.length / rateBytes)).map fun i =>
        (msg.drop (i * rateBytes)).take rateBytes) ++
      [padTailBytes rateBytes dsByte (msg.drop ((msg.length / rateBytes) * rateBytes))] := by
  unfold keccakPadBlocks
  simp only [beq_false_of_ne (by omega : rateBytes ≠ 0), Bool.false_eq_true, ↓reduceIte]
  congr 2
  have htail_len : (msg.drop ((msg.length / rateBytes) * rateBytes)).length =
      msg.length % rateBytes := by
    rw [List.length_drop, Nat.mul_comm]; have := Nat.div_add_mod msg.length rateBytes; omega
  have hlt : (msg.drop ((msg.length / rateBytes) * rateBytes)).length < rateBytes := by
    rw [htail_len]; exact Nat.mod_lt msg.length hr
  apply List.ext_getElem
  · simp [padTailBytes_length]
  · intro j h1 _
    simp only [List.getElem_map, List.getElem_range]
    rw [padTailBytes_getElem dsByte rateBytes _ hlt j (by simpa using h1), htail_len]

private theorem keccakAbsorb_size {r : Nat} (hr : 0 < 8 * r) (dsByte : BitVec 8)
    (msg : List (BitVec 8)) : (keccakAbsorb r dsByte msg).size = 25 := by
  unfold keccakAbsorb
  rw [keccakPadBlocks_spec (8 * r) hr, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact keccakF1600_size _

private theorem absorbLoop_ofState {r : Nat} (dsByte : BitVec 8)
    {step : Keccak25 → List (BitVec 8) → (Keccak25 → List (BitVec 8) → Keccak25) → Keccak25}
    {loop : Nat → Keccak25 → List (BitVec 8) → Keccak25}
    (hstep : ∀ (s : KeccakState) {bs : List (BitVec 8)}, 8 * r ≤ bs.length →
      ∀ (k : Keccak25 → List (BitVec 8) → Keccak25),
        step (Keccak25.ofState s) bs k =
          k (Keccak25.ofState (keccakAbsorbBlock r s (bs.take (8 * r)))) (bs.drop (8 * r)))
    (h0 : ∀ s tail, loop 0 s tail = step s (padTailBytes (8 * r) dsByte tail) fun s' _ => s')
    (hsucc : ∀ n s bs, loop (n + 1) s bs = step s bs fun s' rest => loop n s' rest) :
    ∀ (n : Nat) (s : KeccakState) (bs : List (BitVec 8)),
      n * (8 * r) ≤ bs.length → bs.length < (n + 1) * (8 * r) →
      loop n (Keccak25.ofState s) bs =
        Keccak25.ofState
          ((((List.range n).map fun i => (bs.drop (i * (8 * r))).take (8 * r)) ++
            [padTailBytes (8 * r) dsByte (bs.drop (n * (8 * r)))]).foldl
              (keccakAbsorbBlock r) s)
  | 0, s, bs, _, _ => by
    have hplen := padTailBytes_length dsByte (8 * r) bs
    rw [h0, hstep s (by omega), List.take_of_length_le (by omega)]; simp
  | n + 1, s, bs, hge, hlt => by
    rw [hsucc, hstep s (by rw [Nat.add_mul, Nat.one_mul] at hge; omega)]
    have hge' : n * (8 * r) ≤ (bs.drop (8 * r)).length := by
      rw [List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hge; omega
    have hlt' : (bs.drop (8 * r)).length < (n + 1) * (8 * r) := by
      rw [List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hge hlt; omega
    rw [absorbLoop_ofState dsByte hstep h0 hsucc n _ (bs.drop (8 * r)) hge' hlt',
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, List.foldl_cons,
      Nat.zero_mul, List.drop_zero, List.drop_drop,
      show 8 * r + n * (8 * r) = (n + 1) * (8 * r) by nat_ring]
    congr 3; apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, List.drop_drop,
      show (i + 1) * (8 * r) = 8 * r + i * (8 * r) by nat_ring]

private theorem fastAbsorb_eq {r : Nat} (hr : 0 < 8 * r) (dsByte : BitVec 8)
    (msg : List (BitVec 8))
    {step : Keccak25 → List (BitVec 8) → (Keccak25 → List (BitVec 8) → Keccak25) → Keccak25}
    {loop : Nat → Keccak25 → List (BitVec 8) → Keccak25}
    (hstep : ∀ (s : KeccakState) {bs : List (BitVec 8)}, 8 * r ≤ bs.length →
      ∀ (k : Keccak25 → List (BitVec 8) → Keccak25),
        step (Keccak25.ofState s) bs k =
          k (Keccak25.ofState (keccakAbsorbBlock r s (bs.take (8 * r)))) (bs.drop (8 * r)))
    (h0 : ∀ s tail, loop 0 s tail = step s (padTailBytes (8 * r) dsByte tail) fun s' _ => s')
    (hsucc : ∀ n s bs, loop (n + 1) s bs = step s bs fun s' rest => loop n s' rest) :
    loop (msg.length / (8 * r)) zeroK25 msg = Keccak25.ofState (keccakAbsorb r dsByte msg) := by
  unfold keccakAbsorb
  rw [show zeroK25 = Keccak25.ofState keccakZeroState from rfl, keccakPadBlocks_spec (8 * r) hr]
  have hdm := Nat.div_add_mod msg.length (8 * r)
  have hlt := Nat.mod_lt msg.length hr
  have hmul : msg.length / (8 * r) * (8 * r) = 8 * r * (msg.length / (8 * r)) := Nat.mul_comm _ _
  exact absorbLoop_ofState dsByte hstep h0 hsucc (msg.length / (8 * r)) keccakZeroState msg
    (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem fastAbsorb9_eq (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    fastAbsorb9 dsByte msg = Keccak25.ofState (keccakAbsorb 9 dsByte msg) :=
  fastAbsorb_eq (r := 9) (by decide) dsByte msg
    (fun s {_} h k => absorbBlock9K_ofState s h k) (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem fastAbsorb17_eq (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    fastAbsorb17 dsByte msg = Keccak25.ofState (keccakAbsorb 17 dsByte msg) :=
  fastAbsorb_eq (r := 17) (by decide) dsByte msg
    (fun s {_} h k => absorbBlock17K_ofState s h k) (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem fastAbsorb21_eq (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    fastAbsorb21 dsByte msg = Keccak25.ofState (keccakAbsorb 21 dsByte msg) :=
  fastAbsorb_eq (r := 21) (by decide) dsByte msg
    (fun s {_} h k => absorbBlock21K_ofState s h k) (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem fastAbsorb9_toState (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    (fastAbsorb9 dsByte msg).toState = keccakAbsorb 9 dsByte msg := by
  rw [fastAbsorb9_eq, Keccak25.toState_ofState (keccakAbsorb_size (by decide) dsByte msg)]

theorem fastAbsorb17_toState (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    (fastAbsorb17 dsByte msg).toState = keccakAbsorb 17 dsByte msg := by
  rw [fastAbsorb17_eq, Keccak25.toState_ofState (keccakAbsorb_size (by decide) dsByte msg)]

theorem fastAbsorb21_toState (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    (fastAbsorb21 dsByte msg).toState = keccakAbsorb 21 dsByte msg := by
  rw [fastAbsorb21_eq, Keccak25.toState_ofState (keccakAbsorb_size (by decide) dsByte msg)]

/-! ## 4. Unpacking, Squeezing, and Top-Level SHA-3 / SHAKE Equivalences -/

private theorem nat_byte_eq (w : BitVec 64) (k : Nat) :
    BitVec.ofNat 8 (Nat.land (Nat.shiftRight w.toNat k) 0xff) = (w >>> k).truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  change ((w.toNat >>> k) &&& (2 ^ 8 - 1)) % 2 ^ 8 = (w.toNat >>> k) % 2 ^ 8
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem unpackLane8Append_eq (w : BitVec 64) (tail : List (BitVec 8)) :
    unpackLane8Append w.toNat tail = unpackLane64 w ++ tail := by
  unfold unpackLane8Append unpackLane64
  have h0 : BitVec.ofNat 8 (Nat.land w.toNat 0xff) = (w >>> 0).truncate 8 := by
    simpa [Nat.shiftRight_zero] using nat_byte_eq w 0
  simp only [forceNat_eq, h0, nat_byte_eq, List.cons_append, List.nil_append]

local macro "prove_extract" fn:ident : tactic =>
  `(tactic| (
    unfold $fn Keccak25.ofState keccakExtractRate
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      unpackLane8Append_eq, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]))

private theorem extractRate17Append_ofState (s : KeccakState) (tail : List (BitVec 8)) :
    extractRate17Append (Keccak25.ofState s) tail = keccakExtractRate 17 s ++ tail := by
  prove_extract extractRate17Append

theorem extractRate21Append_ofState (s : KeccakState) (tail : List (BitVec 8)) :
    extractRate21Append (Keccak25.ofState s) tail = keccakExtractRate 21 s ++ tail := by
  prove_extract extractRate21Append

private theorem keccakExtractRate_length (r : Nat) (s : KeccakState) :
    (keccakExtractRate r s).length = 8 * r := by
  unfold keccakExtractRate
  rw [List.length_flatten, List.map_map]
  have hmap : (List.range r).map (List.length ∘ fun x => unpackLane64 (s.getD x 0#64)) =
      List.replicate r 8 := by
    apply List.ext_getElem <;> simp [unpackLane64]
  rw [hmap]; list_sum_solve

private theorem keccakSqueezeBlocks_length (r : Nat) :
    ∀ (n : Nat) (s : KeccakState), (keccakSqueezeBlocks r n s).length = 8 * r * n
  | 0, _ => by simp [keccakSqueezeBlocks]
  | 1, _ => by simp [keccakSqueezeBlocks, keccakExtractRate_length]
  | n + 2, _ => by
    simp only [keccakSqueezeBlocks, List.length_append, keccakExtractRate_length,
      keccakSqueezeBlocks_length r (n + 1)]
    nat_ring

private theorem keccakExtractRate_take (k r : Nat) (hk : k ≤ r) (s : KeccakState) :
    (keccakExtractRate r s).take (8 * k) = keccakExtractRate k s := by
  unfold keccakExtractRate
  have hr : List.range r = List.range k ++ (List.range (r - k)).map (k + ·) := by
    rw [← List.range_add]; congr 1; omega
  have hlen : ((List.range k).map (fun i => unpackLane64 (s.getD i 0#64))).flatten.length = 8 * k :=
    keccakExtractRate_length k s
  rw [hr, List.map_append, List.flatten_append, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

private theorem extract4Lanes_ofState (s : KeccakState) :
    extract4Lanes (Keccak25.ofState s) = (keccakExtractRate 17 s).take 32 := by
  rw [keccakExtractRate_take 4 17 (by decide)]; prove_extract extract4Lanes

private theorem extract8Lanes_ofState (s : KeccakState) :
    extract8Lanes (Keccak25.ofState s) = (keccakExtractRate 9 s).take 64 := by
  rw [keccakExtractRate_take 8 9 (by decide)]; prove_extract extract8Lanes

private theorem extract16Lanes_ofState (s : KeccakState) :
    extract16Lanes (Keccak25.ofState s) = (keccakExtractRate 17 s).take 128 := by
  rw [keccakExtractRate_take 16 17 (by decide)]; prove_extract extract16Lanes

theorem fastSqueezeBlocks21_ofState :
    ∀ (n : Nat) (s : KeccakState),
      fastSqueezeBlocks21 n (Keccak25.ofState s) = keccakSqueezeBlocks 21 n s
  | 0, _ => rfl
  | 1, s => by
    unfold fastSqueezeBlocks21 keccakSqueezeBlocks
    rw [extractRate21Append_ofState, List.append_nil]
  | n + 2, s => by
    unfold fastSqueezeBlocks21 keccakSqueezeBlocks
    rw [forceK25_eq, fastKeccakF1600_ofState, fastSqueezeBlocks21_ofState (n + 1),
      extractRate21Append_ofState]

private theorem fastSqueezeBytes17Loop_ofState (rem : Nat) (hrem : rem < 136) :
    ∀ (full : Nat) (s : KeccakState),
      fastSqueezeBytes17Loop rem full (Keccak25.ofState s) =
        (keccakSqueezeBlocks 17 ((full * 136 + rem + 135) / 136) s).take (full * 136 + rem)
  | 0, s => by
    cases rem with
    | zero => simp [fastSqueezeBytes17Loop, keccakSqueezeBlocks]
    | succ k =>
      have hnb : (k + 1 + 135) / 136 = 1 := by omega
      simp [fastSqueezeBytes17Loop, extractRate17Append_ofState, hnb, keccakSqueezeBlocks]
  | full + 1, s => by
    unfold fastSqueezeBytes17Loop
    by_cases h0 : full = 0 ∧ rem = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have hlen := keccakExtractRate_length 17 s
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, extractRate17Append_ofState,
        List.append_nil, Nat.add_zero, show (136 + 135) / 136 = 1 by decide, keccakSqueezeBlocks]
      exact (List.take_of_length_le (by omega)).symm
    · have hcond : (full == 0 && rem == 0) = false := by
        cases full <;> simp at h0 ⊢; exact h0
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, forceK25_eq, fastKeccakF1600_ofState,
        fastSqueezeBytes17Loop_ofState rem hrem full (keccakF1600 s), extractRate17Append_ofState]
      have hnb1 : ((full + 1) * 136 + rem + 135) / 136 = (full * 136 + rem + 135) / 136 + 1 := by
        omega
      have hpos : 0 < (full * 136 + rem + 135) / 136 := by
        cases full <;> simp at h0 <;> omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hnb1, hm]
      simp only [keccakSqueezeBlocks]
      have hlen := keccakExtractRate_length 17 s
      rw [List.take_append, hlen, show (full + 1) * 136 + rem - 136 = full * 136 + rem by omega,
        List.take_of_length_le (l := keccakExtractRate 17 s) (by omega)]

private theorem keccakSponge_eq_take (r : Nat) (hr : 0 < 8 * r) (dsByte : BitVec 8)
    (outLen : Nat) (msg : List (BitVec 8)) :
    keccakSponge r dsByte outLen msg =
      (keccakSqueezeBlocks r ((outLen + 8 * r - 1) / (8 * r))
        (keccakAbsorb r dsByte msg)).take outLen := by
  unfold keccakSponge
  have hle : outLen ≤ (keccakSqueezeBlocks r ((outLen + 8 * r - 1) / (8 * r))
      (keccakAbsorb r dsByte msg)).length := by
    rw [keccakSqueezeBlocks_length]
    by_cases h0 : outLen = 0
    · subst h0; omega
    · have hq := Nat.div_add_mod (outLen + 8 * r - 1) (8 * r)
      have hlt := Nat.mod_lt (outLen + 8 * r - 1) hr; omega
  apply List.ext_getElem
  · simp [hle]
  · intro i h1 _
    have hi : i < outLen := by simpa using h1
    have hlt : i < (keccakSqueezeBlocks r ((outLen + 8 * r - 1) / (8 * r))
        (keccakAbsorb r dsByte msg)).length := by omega
    simp [List.getD_eq_getElem?_getD, hlt]

/-- Exact equivalence: `fastSha3_256 msg = CryptoGames.SHA3.sha3_256List msg`. -/
theorem fastSha3_256_eq (msg : List (BitVec 8)) :
    fastSha3_256 msg = sha3_256List msg := by
  unfold fastSha3_256 sha3_256List
  rw [keccakSponge_eq_take 17 (by decide), fastAbsorb17_eq, extract4Lanes_ofState]; rfl

/-- Exact equivalence: `fastSha3_512 msg = CryptoGames.SHA3.sha3_512List msg`. -/
theorem fastSha3_512_eq (msg : List (BitVec 8)) :
    fastSha3_512 msg = sha3_512List msg := by
  unfold fastSha3_512 sha3_512List
  rw [keccakSponge_eq_take 9 (by decide), fastAbsorb9_eq, extract8Lanes_ofState]; rfl

/-- Exact equivalence: `fastShake256 msg outLen = CryptoGames.SHA3.shake256List outLen msg`. -/
theorem fastShake256_eq (msg : List (BitVec 8)) (outLen : Nat) :
    fastShake256 msg outLen = shake256List outLen msg := by
  unfold fastShake256 shake256List
  split
  · simp [keccakSponge]
  · rw [keccakSponge_eq_take 17 (by decide), fastAbsorb17_eq, extract4Lanes_ofState]; rfl
  · rw [keccakSponge_eq_take 17 (by decide), fastAbsorb17_eq, extract16Lanes_ofState]; rfl
  · rw [fastAbsorb17_eq, fastSqueezeBytes17Loop_ofState (outLen % 136) (Nat.mod_lt outLen (by decide)),
      keccakSponge_eq_take 17 (by decide),
      show outLen / 136 * 136 + outLen % 136 = outLen by omega,
      show outLen + 135 = outLen + 136 - 1 by omega]

end Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak

end
