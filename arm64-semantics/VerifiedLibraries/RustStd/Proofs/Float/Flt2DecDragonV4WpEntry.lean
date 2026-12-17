/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonLoops
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonScale

/-!
# `dragon::format_shortest` V4 Entry, Stack Init, & Power-of-2/10 Setup (`Blk0..Blk10 -> Blk11`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpEntry`)

Internal proof module (privately imported by `Flt2DecDragon`) covering:
- `dragon_blk8_10_to_11_ok`: `Blk8` (`k0 ≥ 0`) and `Blk10` (`k0 < 0`, 2× `dragon::mul_pow10`) into `Blk11`.
- `dragon_blk7_9_to_11_ok`: `Blk7` (`exp ≥ 0`, 3× `Big32x40::mul_pow2`) and `Blk9` (`exp < 0`,
  1× `Big32x40::mul_pow2`) into `Blk8`/`Blk10`.
- `dragon_blk6_to_11_ok`: `Blk6` stack initialization (`sv, sml, smh, sc`), `k0` estimation, and `exp` dispatch.
- `dragon_blk0_to_49_ok`: `Blk0..Blk5` entry guards and handoff to `Blk6`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

private theorem ab_add_sum (base a b c : BitVec 64) (h : a + b = c := by decide) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

private theorem ite_val_int64 (c : Bool) (a b : BitVec 64) :
    (if c = true then Val.int .w64 a else Val.int .w64 b) = Val.int .w64 (if c = true then a else b) := by
  cases c <;> rfl

/-! ## 1. Pure Helpers -/

private theorem bvClz_go_eq_loop {n : Nat} (v : BitVec n) (k : Nat) :
    bvClz.go v k = AsmCore.countLeadingZeros.loop v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold bvClz.go AsmCore.countLeadingZeros.loop
    split <;> simp_all

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    bvClz v = Arm64.countLeadingZeros v :=
  bvClz_go_eq_loop v n

private theorem bvInsertBits32_reconstruct (x : BitVec 64) :
    bvInsertBits 32 32 ((x.truncate 32).zeroExtend 64) (((x >>> 32).truncate 32).zeroExtend 64) = x := by
  unfold bvInsertBits; bv_solve

private theorem dragon_decoded_split5 {ptr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} :
    ptsTo ptr dq (dragonDecodedBytes mant minus plus exp inclusive) =
      ptsTo ptr dq (Arm64.leBytes64 mant) ∗
      ptsTo (ptr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
      ptsTo (ptr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
      ptsTo (ptr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
      ptsTo (ptr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] := by
  unfold dragonDecodedBytes
  have hlen64 : ∀ x : BitVec 64, (Arm64.leBytes64 x).length = 8 := fun _ => by simp [Arm64.leBytes64]
  have hlen16 : (Arm64.leBytes16 exp).length = 2 := by simp [Arm64.leBytes16]
  have h1 := ptsTo_append (addr := ptr) (dq := dq) (bs1 := Arm64.leBytes64 mant)
    (bs2 := Arm64.leBytes64 minus ++ Arm64.leBytes64 plus ++ Arm64.leBytes16 exp ++ [if inclusive then 1#8 else 0#8])
    (by simp [hlen64, hlen16])
  have h2 := ptsTo_append (addr := ptr + 0x8#64) (dq := dq) (bs1 := Arm64.leBytes64 minus)
    (bs2 := Arm64.leBytes64 plus ++ Arm64.leBytes16 exp ++ [if inclusive then 1#8 else 0#8])
    (by simp [hlen64, hlen16])
  have h3 := ptsTo_append (addr := ptr + 0x10#64) (dq := dq) (bs1 := Arm64.leBytes64 plus)
    (bs2 := Arm64.leBytes16 exp ++ [if inclusive then 1#8 else 0#8])
    (by simp [hlen64, hlen16])
  have h4 := ptsTo_append (addr := ptr + 0x18#64) (dq := dq) (bs1 := Arm64.leBytes16 exp)
    (bs2 := [if inclusive then 1#8 else 0#8])
    (by simp [hlen16])
  simp only [List.append_assoc, hlen64, hlen16] at h1 h2 h3 h4
  have a2 : ptr + 0x8#64 + BitVec.ofNat 64 8 = ptr + 0x10#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : ptr + 0x10#64 + BitVec.ofNat 64 8 = ptr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : ptr + 0x18#64 + BitVec.ofNat 64 2 = ptr + 0x1a#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2] at h2; rw [a3] at h3; rw [a4] at h4
  have h0 : BitVec.ofNat 64 8 = 0x8#64 := rfl
  rw [h0] at h1
  simp only [List.append_assoc]
  rw [h1, h2, h3, h4]

private theorem dragon_u64_leBytes_split32 (x : BitVec 64) :
    Arm64.leBytes32 (x.truncate 32) ++ Arm64.leBytes32 ((x >>> 32).truncate 32) = Arm64.leBytes64 x := by
  simp only [Arm64.leBytes32, Arm64.leBytes64, List.cons_append, List.nil_append,
             List.cons.injEq, and_true]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve,
          by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem list_replicate_add {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

private theorem u32ListBytes_replicate_zero (k : Nat) :
    u32ListBytes (List.replicate k 0#32) = List.replicate (4 * k) 0#8 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show u32ListBytes (0#32 :: List.replicate k 0#32) =
        Arm64.leBytes32 0#32 ++ u32ListBytes (List.replicate k 0#32) from rfl, ih]
    have h4 : Arm64.leBytes32 0#32 = List.replicate 4 0#8 := rfl
    rw [h4, ← list_replicate_add]
    congr 1; omega

private theorem dragon_bigOfNat_u64 {x : BitVec 64} (hx : x ≠ 0#64) :
    (if x >>> 32 == 0#64 then 0x1#64 else 0x2#64) = BitVec.ofNat 64 (bigOfNat x.toNat).length ∧
    u32ListBytes (bigOfNat x.toNat ++ List.replicate (40 - (bigOfNat x.toNat).length) 0#32) =
      Arm64.leBytes64 x ++ List.replicate 152 0#8 := by
  have hxpos : 0 < x.toNat := by
    have : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have hhi_nat : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo_nat : (x.truncate 32).toNat = x.toNat % 2 ^ 32 := by
    simp [BitVec.truncate_eq_setWidth]
  have hhi32_nat : ((x >>> 32).truncate 32).toNat = x.toNat / 2 ^ 32 := by
    have hlt : x.toNat / 2 ^ 32 < 2 ^ 32 := by have := x.isLt; omega
    simp [BitVec.truncate_eq_setWidth, hhi_nat, Nat.mod_eq_of_lt hlt]
  have hu2 : ∀ a b : BitVec 32, u32ListBytes [a, b] = Arm64.leBytes32 a ++ Arm64.leBytes32 b := by
    intro a b; simp [u32ListBytes]
  by_cases hhi0 : x >>> 32 = 0#64
  · have hdiv0 : x.toNat / 2 ^ 32 = 0 := by
      have := congrArg BitVec.toNat hhi0; simp at this; omega
    have hlt32 : x.toNat < 2 ^ 32 := by omega
    have hcanon : BigCanon [x.truncate 32] := by
      unfold BigCanon; simp only [List.getLast?_singleton]
      intro h0
      have h0' := congrArg BitVec.toNat (Option.some.inj h0)
      simp [hlo_nat, Nat.mod_eq_of_lt hlt32] at h0'; omega
    have hval : bigVal [x.truncate 32] = x.toNat := by
      simp [bigVal, hlo_nat, Nat.mod_eq_of_lt hlt32]
    have hbig : bigOfNat x.toNat = [x.truncate 32] := by
      have := (bigOfNat_eq_of_bigCanon hcanon).symm; rwa [hval] at this
    have hhi32_zero : (x >>> 32).truncate 32 = 0#32 := by rw [hhi0]; rfl
    refine ⟨by simp [hhi0, hbig], ?_⟩
    rw [hbig]; simp only [List.length_singleton]
    have hr39 : List.replicate (40 - 1) 0#32 = 0#32 :: List.replicate 38 0#32 := rfl
    rw [hr39, show [x.truncate 32] ++ (0#32 :: List.replicate 38 0#32) =
        [x.truncate 32, (x >>> 32).truncate 32] ++ List.replicate 38 0#32 by rw [hhi32_zero]; rfl]
    rw [u32ListBytes_append, hu2, dragon_u64_leBytes_split32, u32ListBytes_replicate_zero]
  · have hbeq : (x >>> 32 == 0#64) = false := beq_false_of_ne hhi0
    have hdiv_pos : 0 < x.toNat / 2 ^ 32 := by
      by_cases h1 : x.toNat / 2 ^ 32 = 0
      · exact False.elim (hhi0 (BitVec.eq_of_toNat_eq (by rw [hhi_nat, h1]; rfl)))
      · omega
    have hcanon : BigCanon [x.truncate 32, (x >>> 32).truncate 32] := by
      unfold BigCanon; simp only [List.getLast?_cons_cons, List.getLast?_singleton]
      intro h0
      have h0' := congrArg BitVec.toNat (Option.some.inj h0)
      rw [hhi32_nat] at h0'; simp at h0'; omega
    have hval : bigVal [x.truncate 32, (x >>> 32).truncate 32] = x.toNat := by
      simp [bigVal, hlo_nat, hhi32_nat]; omega
    have hbig : bigOfNat x.toNat = [x.truncate 32, (x >>> 32).truncate 32] := by
      have := (bigOfNat_eq_of_bigCanon hcanon).symm; rwa [hval] at this
    refine ⟨by simp [hbeq, hbig], ?_⟩
    rw [hbig]; simp only [List.length_cons, List.length_nil]
    rw [u32ListBytes_append, hu2, dragon_u64_leBytes_split32, u32ListBytes_replicate_zero]

set_option exponentiation.threshold 2048 in
private theorem dragon_bigOfNat_u64_len_le40 (x : BitVec 64) : (bigOfNat x.toNat).length ≤ 40 :=
  bigOfNat_length_le_iff.mpr (Nat.lt_trans x.isLt (Nat.pow_lt_pow_right (by omega) (by omega)))

private theorem dragon_bigOfNat_1 :
    bigOfNat 1 = [1#32] ∧
    u32ListBytes (bigOfNat 1 ++ List.replicate (40 - (bigOfNat 1).length) 0#32) =
      Arm64.leBytes32 1#32 ++ List.replicate 156 0#8 := by
  have hcanon : BigCanon [1#32] := by unfold BigCanon; decide
  have h1 : bigOfNat 1 = [1#32] := by
    have := (bigOfNat_eq_of_bigCanon hcanon).symm
    simpa [bigVal] using this
  refine ⟨h1, ?_⟩
  rw [h1]; simp only [List.length_singleton]
  rw [u32ListBytes_append, show u32ListBytes [1#32] = Arm64.leBytes32 1#32 by simp [u32ListBytes],
      u32ListBytes_replicate_zero]

private theorem dragon_exp_sign_bits_v4 (exp : BitVec 16)
    (hlo : (-1279 : Int) ≤ exp.toInt) (hhi : exp.toInt ≤ 1279) :
    let exp64 : BitVec 64 := exp.signExtend 64
    ((exp64 &&& 0x8000000000000000#64) != 0#64) = decide (exp.toInt < 0) ∧
    (0 ≤ exp.toInt → exp64 = BitVec.ofNat 64 exp.toInt.toNat) ∧
    (exp.toInt < 0 →
      BitVec.sshiftRight ((0x0#32 - exp64.truncate 32).zeroExtend 64 <<< 48) 48 =
        BitVec.ofNat 64 (-exp.toInt).toNat) := by
  intro exp64
  have he64_int : exp64.toInt = exp.toInt := by
    dsimp only [exp64]; rw [BitVec.toInt_signExtend_of_le (by omega)]
  have hmask : ((exp64 &&& 0x8000000000000000#64) != 0#64) = exp64.msb := by bv_solve
  have hlsb : ((exp64 &&& 0x8000000000000000#64) != 0#64) = decide (exp.toInt < 0) := by
    rw [hmask, BitVec.msb_eq_decide]
    have hcond := BitVec.toInt_eq_toNat_cond exp64
    rw [he64_int] at hcond
    split at hcond <;> simp <;> omega
  refine ⟨hlsb, ?_, ?_⟩
  · intro hge
    apply BitVec.eq_of_toNat_eq
    have hcond := BitVec.toInt_eq_toNat_cond exp64
    rw [he64_int] at hcond
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show exp.toInt.toNat < 2 ^ 64 by omega)]
    split at hcond <;> omega
  · intro hlt
    have hsx : BitVec.sshiftRight ((0x0#32 - exp64.truncate 32).zeroExtend 64 <<< 48) 48 =
        (0#16 - exp).signExtend 64 := by
      dsimp only [exp64]; bv_solve
    rw [hsx]
    have hsub : (0#16 - exp).toInt = -exp.toInt := by
      rw [BitVec.toInt_sub, BitVec.toInt_zero, Int.zero_sub]
      simp only [Int.bmod]
      split <;> omega
    have hse : ((0#16 - exp).signExtend 64).toInt = -exp.toInt := by
      rw [BitVec.toInt_signExtend_of_le (by omega), hsub]
    apply BitVec.eq_of_toNat_eq
    have hcond := BitVec.toInt_eq_toNat_cond ((0#16 - exp).signExtend 64)
    rw [hse] at hcond
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (-exp.toInt).toNat < 2 ^ 64 by omega)]
    split at hcond <;> omega

private theorem dragon_k0_sign_bits_v4 (v107 : BitVec 64)
    (hlo : (-511 : Int) ≤ ((v107 >>> 32).truncate 16).toInt)
    (hhi : ((v107 >>> 32).truncate 16).toInt ≤ 511) :
    let k0 : Int := ((v107 >>> 32).truncate 16).toInt
    let kBv0 : BitVec 64 := v107 >>> 32
    (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0 ∧
    ((v107 &&& 0x0000800000000000#64) != 0#64) = decide (k0 < 0) ∧
    ((v107 &&& 0x0000800000000000#64) == 0#64) = decide (0 ≤ k0) ∧
    (0 ≤ k0 → ((v107 >>> 32) &&& 0x7fff#64) = BitVec.ofNat 64 k0.toNat) ∧
    (k0 < 0 → ((0x0#32 - kBv0.truncate 32).zeroExtend 64 &&& 0xffff#64) = BitVec.ofNat 64 (-k0).toNat) := by
  intro k0 kBv0
  have hk_trunc : (kBv0.truncate 32).truncate 16 = (v107 >>> 32).truncate 16 := by
    dsimp only [kBv0]; bv_solve
  have hk_ofInt : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0 := by
    rw [hk_trunc]; exact BitVec.ofInt_toInt.symm
  have hbit47 : ((v107 &&& 0x0000800000000000#64) != 0#64) = ((v107 >>> 32).truncate 16).msb := by
    bv_solve
  have hne : ((v107 &&& 0x0000800000000000#64) != 0#64) = decide (k0 < 0) := by
    rw [hbit47, BitVec.msb_eq_decide]
    have hcond := BitVec.toInt_eq_toNat_cond ((v107 >>> 32).truncate 16)
    change k0 = _ at hcond
    split at hcond
    · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  have heq : ((v107 &&& 0x0000800000000000#64) == 0#64) = decide (0 ≤ k0) := by
    have hnot : ((v107 &&& 0x0000800000000000#64) == 0#64) =
        !((v107 &&& 0x0000800000000000#64) != 0#64) := by
      simp [bne]
    rw [hnot, hne]
    by_cases h : k0 < 0
    · simp [h, show ¬ (0 ≤ k0) by omega]
    · simp [h, show 0 ≤ k0 by omega]
  refine ⟨hk_ofInt, hne, heq, ?_, ?_⟩
  · intro hge
    have hmsbf : ((v107 >>> 32).truncate 16).msb = false := by
      rw [← hbit47, hne, decide_eq_false (by omega)]
    have hsub : ((v107 >>> 32) &&& 0x7fff#64) = ((v107 >>> 32).truncate 16).zeroExtend 64 := by
      have h1 : ((v107 >>> 32) &&& 0x7fff#64) = ((v107 >>> 32).truncate 16 &&& 0x7fff#16).zeroExtend 64 := by
        bv_solve
      rw [h1]; congr 1
      have hbit15 : ((v107 >>> 32).truncate 16).getLsbD 15 = false := hmsbf
      bv_solve
    rw [hsub]
    apply BitVec.eq_of_toNat_eq
    have ht16 : ((v107 >>> 32).truncate 16).toNat = k0.toNat := by
      have h1 := BitVec.toInt_eq_toNat_cond ((v107 >>> 32).truncate 16)
      split at h1 <;> omega
    have hlt64 : k0.toNat < 2 ^ 64 := by omega
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ht16,
               Nat.mod_eq_of_lt hlt64]
  · intro hlt
    have heq1 : ((0x0#32 - kBv0.truncate 32).zeroExtend 64 &&& 0xffff#64) =
        (0#16 - (v107 >>> 32).truncate 16).zeroExtend 64 := by
      dsimp only [kBv0]; bv_solve
    rw [heq1]
    have hsub_int : (0#16 - (v107 >>> 32).truncate 16).toInt = -k0 := by
      rw [BitVec.toInt_sub, BitVec.toInt_zero, Int.zero_sub]
      simp only [Int.bmod]; split <;> omega
    have hsub_nat : (0#16 - (v107 >>> 32).truncate 16).toNat = (-k0).toNat := by
      have h1 := BitVec.toInt_eq_toNat_cond (0#16 - (v107 >>> 32).truncate 16)
      split at h1 <;> omega
    apply BitVec.eq_of_toNat_eq
    have hlt64 : (-k0).toNat < 2 ^ 64 := by omega
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsub_nat,
               Nat.mod_eq_of_lt hlt64]

private theorem dragon_valid_entry_bounds {mant minus plus : BitVec 64} {exp : BitVec 16}
    {inclusive : Bool} {bufLen : Nat} {svA smlA smhA scA : Nat} {k0 : Int}
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    mant ≠ 0#64 ∧ minus ≠ 0#64 ∧ plus ≠ 0#64 ∧
    mant.toNat + plus.toNat < 2 ^ 64 ∧ minus.toNat ≤ mant.toNat ∧
    17 ≤ bufLen ∧ bufLen < 2 ^ 64 ∧
    (-1279 : Int) ≤ exp.toInt ∧ exp.toInt ≤ 1279 ∧
    (-511 : Int) ≤ k0 ∧ k0 ≤ 511 ∧
    svA < 2 ^ 1280 ∧ smlA < 2 ^ 1280 ∧ smhA < 2 ^ 1280 ∧ scA < 2 ^ 1280 ∧
    (k0 < 0 → svA * 10 ^ (-k0).toNat < 2 ^ 1280 ∧ smlA * 10 ^ (-k0).toNat < 2 ^ 1280) := by
  have hval := hvalid
  unfold DragonValid at hval
  rw [← hk0_init, ← hsvA_eq] at hval
  dsimp only at hval
  rcases hval with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  intro hlt
  have hnot : ¬ (0 ≤ k0) := by omega
  simp only [hnot, ↓reduceIte] at h16 h17
  exact ⟨h16, h17⟩

/-! ## 2. O(1) Zero-Chunk Store & `Big32x40Own` Packing Helpers -/

private theorem wp_store_zero16_fwd {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {n rem : Nat} {R : SepProp}
    (hbnd : p.toNat + (n + 16 + rem) ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 n)
    (hVal : envGet env valVar = .v128 0#128)
    (hRest : (ptsTo p .full (List.replicate (n + 16) 0#8) ∗
              ptsToUninit (p + BitVec.ofNat 64 (n + 16)) rem ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (ptsTo p .full (List.replicate n 0#8) ∗
     ptsToUninit (p + BitVec.ofNat 64 n) (16 + rem) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.store .w128 addrVar valVar :: rest) env k := by
  have hsp : ptsToUninit (p + BitVec.ofNat 64 n) (16 + rem) =
      ptsToUninit (p + BitVec.ofNat 64 n) 16 ∗ ptsToUninit (p + BitVec.ofNat 64 (n + 16)) rem := by
    have h := ptsToUninit_add (addr := p + BitVec.ofNat 64 n) (m := 16) (n := rem) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  refine wpOps_conseq (Q := ptsToUninit (p + BitVec.ofNat 64 n) 16 ∗
      (ptsTo p .full (List.replicate n 0#8) ∗ ptsToUninit (p + BitVec.ofNat 64 (n + 16)) rem ∗ R))
    (by rw [hsp]; sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 addrVar valVar rest env k _
    (p + BitVec.ofNat 64 n) hAddr ?_
  rw [hVal]
  have hmerge : ptsTo p .full (List.replicate n 0#8) ∗
      ptsTo (p + BitVec.ofNat 64 n) .full (Val.encodeLE .w128 (.v128 0#128)) =
      ptsTo p .full (List.replicate (n + 16) 0#8) := by
    have h0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := rfl
    rw [h0, list_replicate_add]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := List.replicate n 0#8) (bs2 := List.replicate 16 0#8) (by simp; omega)
    rw [List.length_replicate] at h
    exact h.symm
  exact wpOps_conseq (by rw [← hmerge]; sep_perm) hRest

private theorem wp_store_zero16_fwd_last {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {n : Nat} {R : SepProp}
    (hbnd : p.toNat + (n + 16) ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 n)
    (hVal : envGet env valVar = .v128 0#128)
    (hRest : (ptsTo p .full (List.replicate (n + 16) 0#8) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (ptsTo p .full (List.replicate n 0#8) ∗
     ptsToUninit (p + BitVec.ofNat 64 n) 16 ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.store .w128 addrVar valVar :: rest) env k := by
  refine wpOps_conseq (Q := ptsToUninit (p + BitVec.ofNat 64 n) 16 ∗
      (ptsTo p .full (List.replicate n 0#8) ∗ R)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 addrVar valVar rest env k _
    (p + BitVec.ofNat 64 n) hAddr ?_
  rw [hVal]
  have hmerge : ptsTo p .full (List.replicate n 0#8) ∗
      ptsTo (p + BitVec.ofNat 64 n) .full (Val.encodeLE .w128 (.v128 0#128)) =
      ptsTo p .full (List.replicate (n + 16) 0#8) := by
    have h0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := rfl
    rw [h0, list_replicate_add]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := List.replicate n 0#8) (bs2 := List.replicate 16 0#8) (by simp; omega)
    rw [List.length_replicate] at h
    exact h.symm
  exact wpOps_conseq (by rw [← hmerge]; sep_perm) hRest

private theorem wp_store_zero16_bwd {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {rem n : Nat} {R : SepProp}
    (hbnd : p.toNat + (rem + 16 + n) ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 rem)
    (hVal : envGet env valVar = .v128 0#128)
    (hRest : (ptsToUninit p rem ∗
              ptsTo (p + BitVec.ofNat 64 rem) .full (List.replicate (16 + n) 0#8) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (ptsToUninit p (rem + 16) ∗
     ptsTo (p + BitVec.ofNat 64 (rem + 16)) .full (List.replicate n 0#8) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.store .w128 addrVar valVar :: rest) env k := by
  have hsp : ptsToUninit p (rem + 16) =
      ptsToUninit p rem ∗ ptsToUninit (p + BitVec.ofNat 64 rem) 16 :=
    ptsToUninit_add (addr := p) (m := rem) (n := 16) (by omega)
  refine wpOps_conseq (Q := ptsToUninit (p + BitVec.ofNat 64 rem) 16 ∗
      (ptsToUninit p rem ∗ ptsTo (p + BitVec.ofNat 64 (rem + 16)) .full (List.replicate n 0#8) ∗ R))
    (by rw [hsp]; sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 addrVar valVar rest env k _
    (p + BitVec.ofNat 64 rem) hAddr ?_
  rw [hVal]
  have hmerge : ptsTo (p + BitVec.ofNat 64 rem) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (p + BitVec.ofNat 64 (rem + 16)) .full (List.replicate n 0#8) =
      ptsTo (p + BitVec.ofNat 64 rem) .full (List.replicate (16 + n) 0#8) := by
    have h0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := rfl
    rw [h0, list_replicate_add]
    have h := ptsTo_append (addr := p + BitVec.ofNat 64 rem) (dq := .full)
      (bs1 := List.replicate 16 0#8) (bs2 := List.replicate n 0#8) (by simp; omega)
    rw [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact h.symm
  exact wpOps_conseq (by rw [← hmerge]; sep_perm) hRest

private theorem dragon_pack_u64_big {p x : BitVec 64}
    (hp_bnd : p.toNat + 168 ≤ 2 ^ 64) (hx : x ≠ 0#64) :
    (ptsTo p .full (Arm64.leBytes64 x) ∗
     ptsTo (p + 8#64) .full (List.replicate 144 0#8) ∗
     ptsTo (p + 152#64) .full (Arm64.leBytes64 0#64) ∗
     ptsTo (p + 160#64) .full (Arm64.leBytes64 (if x >>> 32 == 0#64 then 0x1#64 else 0x2#64))) ⊢
      Big32x40Own p x.toNat := by
  have h152 : ptsTo (p + 8#64) .full (List.replicate 144 0#8) ∗
      ptsTo (p + 152#64) .full (Arm64.leBytes64 0#64) =
      ptsTo (p + 8#64) .full (List.replicate 152 0#8) := by
    rw [show Arm64.leBytes64 0#64 = List.replicate 8 0#8 from rfl,
        show List.replicate 152 0#8 = List.replicate 144 0#8 ++ List.replicate 8 0#8 from rfl]
    have h := ptsTo_append (addr := p + 8#64) (dq := .full)
      (bs1 := List.replicate 144 0#8) (bs2 := List.replicate 8 0#8) (by simp)
    rw [show (List.replicate 144 0#8).length = 144 from rfl,
        show p + 8#64 + BitVec.ofNat 64 144 = p + 152#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h.symm
  have h160 : ptsTo p .full (Arm64.leBytes64 x) ∗
      ptsTo (p + 8#64) .full (List.replicate 152 0#8) =
      ptsTo p .full (u32ListBytes (bigOfNat x.toNat ++ List.replicate (40 - (bigOfNat x.toNat).length) 0#32)) := by
    rw [(dragon_bigOfNat_u64 hx).2]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := Arm64.leBytes64 x) (bs2 := List.replicate 152 0#8) (by simp [Arm64.leBytes64])
    rw [show (Arm64.leBytes64 x).length = 8 from rfl,
        show BitVec.ofNat 64 8 = 8#64 from rfl] at h
    exact h.symm
  have hsz_eq := (dragon_bigOfNat_u64 hx).1
  have hlen := dragon_bigOfNat_u64_len_le40 x
  have hpure : p.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat x.toNat).length ≤ 40 := ⟨hp_bnd, hlen⟩
  unfold Big32x40Own ptsToU64
  rw [show (0xa0#64 : BitVec 64) = 160#64 from rfl, hsz_eq]
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono (pure_intro (P := emp) hpure) Entails.rfl) ?_)
  rw [← h160, ← h152]; sep_perm

private theorem dragon_pack_1_big {p : BitVec 64} (hp_bnd : p.toNat + 168 ≤ 2 ^ 64) :
    (ptsTo p .full (Arm64.leBytes32 1#32) ∗
     ptsTo (p + 4#64) .full (List.replicate 156 0#8) ∗
     ptsTo (p + 160#64) .full (Arm64.leBytes64 1#64)) ⊢
      Big32x40Own p 1 := by
  have ⟨h1, hbytes⟩ := dragon_bigOfNat_1
  have h160 : ptsTo p .full (Arm64.leBytes32 1#32) ∗
      ptsTo (p + 4#64) .full (List.replicate 156 0#8) =
      ptsTo p .full (u32ListBytes (bigOfNat 1 ++ List.replicate (40 - (bigOfNat 1).length) 0#32)) := by
    rw [hbytes]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := Arm64.leBytes32 1#32) (bs2 := List.replicate 156 0#8) (by simp [Arm64.leBytes32])
    rw [show (Arm64.leBytes32 1#32).length = 4 from rfl,
        show BitVec.ofNat 64 4 = 4#64 from rfl] at h
    exact h.symm
  have hlen : (bigOfNat 1).length = 1 := by rw [h1]; rfl
  have hpure : p.toNat + 168 ≤ 2 ^ 64 ∧ 1 ≤ 40 := ⟨hp_bnd, by omega⟩
  unfold Big32x40Own ptsToU64
  rw [show (0xa0#64 : BitVec 64) = 160#64 from rfl, ← h160, hlen]
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono (pure_intro (P := emp) hpure) Entails.rfl) (by sep_perm))

/-! ## 3. `Blk8` & `Blk10 -> Blk11` (`k0 ≥ 0` vs `k0 < 0`) -/

private theorem dragon_blk8_to_11_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {svA smlA smhA scA : Nat} {k0 : Int} {v107 : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsvA_pos : 0 < svA) (hsmlA_pos : 0 < smlA) (hsmhA_pos : 0 < smhA) (hscA_pos : 0 < scA)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511) (hk0_nn : 0 ≤ k0)
    (hv107_k0 : ((v107 >>> 32).truncate 16).toInt = k0)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40Own (ab 0 + 16#64) svA ∗
     Big32x40Own (ab 0 + 184#64) smlA ∗
     Big32x40Own (ab 0 + 352#64) smhA ∗
     Big32x40Own (ab 0 + 520#64) scA ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        8 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
           .int .w64 (v107 >>> 32), .int .w64 (ab 0 + 520#64),
           .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
           .int .w64 v107, .int .w64 (ab 0 + 1408#64)] := by
  have ⟨hk0_eq, _, _, hk0_pos, _⟩ :=
    dragon_k0_sign_bits_v4 v107 (by rw [hv107_k0]; exact hk0_lo) (by rw [hv107_k0]; exact hk0_hi)
  refine dragonWp_step (blkId := 8) rfl rfl ?_
  iterate 5 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_lshr_32_norm, hk0_pos (by rw [hv107_k0]; exact hk0_nn), hv107_k0]
  have h11 := dragon_blk11_to_49_ok (onExit := onExit) (ab := ab)
    (sretPtr := sretPtr) (decodedPtr := decodedPtr) (bufPtr := bufPtr) (dq := dq)
    (svA := svA) (smlA := smlA) (smhA := smhA) (scA := scA) (k0 := k0) (kBv0 := v107 >>> 32)
    hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsvA_pos hsmlA_pos hsmhA_pos hscA_pos
    hk0_lo hk0_hi (by rw [hk0_eq, hv107_k0]) hk0_init hsvA_eq hvalid
  simp only [hk0_nn, ↓reduceIte] at h11
  refine dragonWp_conseq ?_ h11
  sep_perm

private theorem dragon_blk10_to_11_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {svA smlA smhA scA : Nat} {k0 : Int} {v107 : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsvA_pos : 0 < svA) (hsmlA_pos : 0 < smlA) (hsmhA_pos : 0 < smhA) (hscA_pos : 0 < scA)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511) (hk0_lt : k0 < 0)
    (hsv0_lt : svA * 10 ^ (-k0).toNat < 2 ^ 1280)
    (hsml0_lt : smlA * 10 ^ (-k0).toNat < 2 ^ 1280)
    (hv107_k0 : ((v107 >>> 32).truncate 16).toInt = k0)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40Own (ab 0 + 16#64) svA ∗
     Big32x40Own (ab 0 + 184#64) smlA ∗
     Big32x40Own (ab 0 + 352#64) smhA ∗
     Big32x40Own (ab 0 + 520#64) scA ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        10 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
            .int .w64 (v107 >>> 32), .int .w64 (ab 0 + 520#64),
            .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
            .int .w64 (ab 0 + 1408#64)] := by
  have ⟨hk0_eq, _, _, _, hk0_neg⟩ :=
    dragon_k0_sign_bits_v4 v107 (by rw [hv107_k0]; exact hk0_lo) (by rw [hv107_k0]; exact hk0_hi)
  have hneg_eq : ((0x0#32 - (v107 >>> 32).truncate 32).zeroExtend 64 &&& 0xffff#64) =
      BitVec.ofNat 64 (-k0).toNat := by
    simpa only [hv107_k0] using hk0_neg (by rw [hv107_k0]; exact hk0_lt)
  have hkn : (-k0).toNat < 512 := by clear hk0_init hsvA_eq hvalid; omega
  have hnot_nn : ¬ (0 ≤ k0) := by clear hk0_init hsvA_eq hvalid; omega
  let Rbase : SepProp :=
    ptsToU64 (ab 0) .full 0#64 ∗
    dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
    ptsToUninit bufPtr bufLen ∗
    Big32x40Own (ab 0 + 352#64) smhA ∗
    Big32x40Own (ab 0 + 520#64) scA ∗
    ptsToUninit (ab 0 + 688#64) 168 ∗
    ptsToUninit (ab 0 + 864#64) 168 ∗
    ptsToUninit (ab 0 + 1040#64) 168 ∗
    ptsToUninit (ab 0 + 1216#64) 168
  refine dragonWp_step (blkId := 10) rfl rfl ?_
  iterate 7 d_pure
  refine wpOps_conseq ?_
    (wp_dragon_mulPow10 (ptr := ab 0 + 16#64) (v := svA) (n := (-k0).toNat)
      (R := Big32x40Own (ab 0 + 184#64) smlA ∗ Rbase)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ, hneg_eq]; rfl)
      hkn (Or.inl hsvA_pos) hsv0_lt ?_)
  · dsimp only [Rbase]; sep_perm
  iterate 3 d_pure
  refine wpOps_conseq ?_
    (wp_dragon_mulPow10 (ptr := ab 0 + 184#64) (v := smlA) (n := (-k0).toNat)
      (R := Big32x40Own (ab 0 + 16#64) (svA * 10 ^ (-k0).toNat) ∗ Rbase)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ, hneg_eq]; rfl)
      hkn (Or.inl hsmlA_pos) hsml0_lt ?_)
  · sep_perm
  iterate 3 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [hneg_eq]
  have h11 := dragon_blk11_to_49_ok (onExit := onExit) (ab := ab)
    (sretPtr := sretPtr) (decodedPtr := decodedPtr) (bufPtr := bufPtr) (dq := dq)
    (svA := svA) (smlA := smlA) (smhA := smhA) (scA := scA) (k0 := k0) (kBv0 := v107 >>> 32)
    hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsvA_pos hsmlA_pos hsmhA_pos hscA_pos
    hk0_lo hk0_hi (by rw [hk0_eq, hv107_k0]) hk0_init hsvA_eq hvalid
  simp only [hnot_nn, ↓reduceIte] at h11
  refine dragonWp_conseq ?_ h11
  dsimp only [Rbase]; sep_perm

/-! ## 4. `Blk7` & `Blk9 -> Blk8/Blk10` (`exp ≥ 0` vs `exp < 0`) -/

private theorem dragon_blk7_to_11_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {svA smlA smhA scA : Nat} {k0 : Int} {v107 : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hmant_pos : 0 < mant.toNat) (hminus_pos : 0 < minus.toNat) (hplus_pos : 0 < plus.toNat)
    (hexp_lo : (-1279 : Int) ≤ exp.toInt) (hexp_hi : exp.toInt ≤ 1279) (hexp_nn : 0 ≤ exp.toInt)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511)
    (hsvA_lt : svA < 2 ^ 1280) (hsmlA_lt : smlA < 2 ^ 1280) (hsmhA_lt : smhA < 2 ^ 1280)
    (hk0_neg_lt : k0 < 0 → svA * 10 ^ (-k0).toNat < 2 ^ 1280 ∧ smlA * 10 ^ (-k0).toNat < 2 ^ 1280)
    (hv107_k0 : ((v107 >>> 32).truncate 16).toInt = k0)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40Own (ab 0 + 16#64) mant.toNat ∗
     Big32x40Own (ab 0 + 184#64) minus.toNat ∗
     Big32x40Own (ab 0 + 352#64) plus.toNat ∗
     Big32x40Own (ab 0 + 520#64) 1 ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        7 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
           .int .w64 (exp.signExtend 64), .int .w64 (ab 0 + 520#64),
           .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
           .int .w64 v107, .int .w64 (ab 0 + 1408#64)] := by
  have ⟨_, hexp_ge, _⟩ := dragon_exp_sign_bits_v4 exp hexp_lo hexp_hi
  have ⟨_, hk0_ne, _, _, _⟩ :=
    dragon_k0_sign_bits_v4 v107 (by rw [hv107_k0]; exact hk0_lo) (by rw [hv107_k0]; exact hk0_hi)
  let e := exp.toInt.toNat
  have he_lt : e < 1280 := by clear hk0_init hsvA_eq hvalid; omega
  have he_bv : exp.signExtend 64 = BitVec.ofNat 64 e := hexp_ge hexp_nn
  have hpow2_eq : (svA, smlA, smhA, scA) =
      (mant.toNat * 2 ^ e, minus.toNat * 2 ^ e, plus.toNat * 2 ^ e, 1) := by
    rw [hsvA_eq]; unfold dragonInitPow2; simp only [hexp_nn, ↓reduceIte]; rfl
  have hsvA_v : svA = mant.toNat * 2 ^ e := (Prod.mk.inj hpow2_eq).1
  have hsmlA_v : smlA = minus.toNat * 2 ^ e := (Prod.mk.inj (Prod.mk.inj hpow2_eq).2).1
  have hsmhA_v : smhA = plus.toNat * 2 ^ e := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hpow2_eq).2).2).1
  have hscA_v : scA = 1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hpow2_eq).2).2).2
  have hsvA_p : 0 < svA := by rw [hsvA_v]; exact Nat.mul_pos hmant_pos (Nat.pow_pos (by decide))
  have hsmlA_p : 0 < smlA := by rw [hsmlA_v]; exact Nat.mul_pos hminus_pos (Nat.pow_pos (by decide))
  have hsmhA_p : 0 < smhA := by rw [hsmhA_v]; exact Nat.mul_pos hplus_pos (Nat.pow_pos (by decide))
  have hscA_p : 0 < scA := by clear hk0_init hsvA_eq hvalid; omega
  let Rbase : SepProp :=
    ptsToU64 (ab 0) .full 0#64 ∗
    dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
    ptsToUninit bufPtr bufLen ∗
    Big32x40Own (ab 0 + 520#64) 1 ∗
    ptsToUninit (ab 0 + 688#64) 168 ∗
    ptsToUninit (ab 0 + 864#64) 168 ∗
    ptsToUninit (ab 0 + 1040#64) 168 ∗
    ptsToUninit (ab 0 + 1216#64) 168
  refine dragonWp_step (blkId := 7) rfl rfl ?_
  iterate 3 d_pure
  refine wpOps_conseq ?_
    (wp_dragon_mulPow2 (ptr := ab 0 + 16#64) (v := mant.toNat) (n := e)
      (R := Big32x40Own (ab 0 + 184#64) minus.toNat ∗ Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rbase)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
            BitVec.zero_or, he_bv]; rfl)
      he_lt (Or.inl hmant_pos) (by rwa [← hsvA_v]) ?_)
  · dsimp only [Rbase]; sep_perm
  iterate 3 d_pure
  refine wpOps_conseq ?_
    (wp_dragon_mulPow2 (ptr := ab 0 + 184#64) (v := minus.toNat) (n := e)
      (R := Big32x40Own (ab 0 + 16#64) (mant.toNat * 2 ^ e) ∗ Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rbase)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
            BitVec.zero_or, he_bv]; rfl)
      he_lt (Or.inl hminus_pos) (by rwa [← hsmlA_v]) ?_)
  · sep_perm
  iterate 3 d_pure
  refine wpOps_conseq ?_
    (wp_dragon_mulPow2 (ptr := ab 0 + 352#64) (v := plus.toNat) (n := e)
      (R := Big32x40Own (ab 0 + 16#64) (mant.toNat * 2 ^ e) ∗ Big32x40Own (ab 0 + 184#64) (minus.toNat * 2 ^ e) ∗ Rbase)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
            BitVec.zero_or, he_bv]; rfl)
      he_lt (Or.inl hplus_pos) (by rwa [← hsmhA_v]) ?_)
  · sep_perm
  iterate 6 d_pure
  apply wpOps_nil_erased
  by_cases hk0_lt : k0 < 0
  · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp only [envGet, List.getD_cons_zero, Val.asBool, hk0_ne, hv107_k0, decide_eq_true hk0_lt]) rfl ?_
    d_env
    rw [bv64_lshr_32_norm]
    have ⟨h1, h2⟩ := hk0_neg_lt hk0_lt
    refine dragonWp_conseq ?_
      (dragon_blk10_to_11_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
        hsvA_p hsmlA_p hsmhA_p hscA_p hk0_lo hk0_hi hk0_lt h1 h2 hv107_k0 hk0_init hsvA_eq hvalid)
    dsimp only [Rbase]; rw [hsvA_v, hsmlA_v, hsmhA_v, hscA_v]; sep_perm
  · have hk0_nn : 0 ≤ k0 := by clear hk0_init hsvA_eq hvalid; omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp only [envGet, List.getD_cons_zero, Val.asBool, hk0_ne, hv107_k0, decide_eq_false hk0_lt]) rfl ?_
    d_env
    rw [bv64_lshr_32_norm]
    refine dragonWp_conseq ?_
      (dragon_blk8_to_11_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
        hsvA_p hsmlA_p hsmhA_p hscA_p hk0_lo hk0_hi hk0_nn hv107_k0 hk0_init hsvA_eq hvalid)
    dsimp only [Rbase]; rw [hsvA_v, hsmlA_v, hsmhA_v, hscA_v]; sep_perm

private theorem dragon_blk9_to_11_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {svA smlA smhA scA : Nat} {k0 : Int} {v107 : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hmant_pos : 0 < mant.toNat) (hminus_pos : 0 < minus.toNat) (hplus_pos : 0 < plus.toNat)
    (hexp_lo : (-1279 : Int) ≤ exp.toInt) (hexp_hi : exp.toInt ≤ 1279) (hexp_lt : exp.toInt < 0)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511)
    (hscA_lt : scA < 2 ^ 1280)
    (hk0_neg_lt : k0 < 0 → svA * 10 ^ (-k0).toNat < 2 ^ 1280 ∧ smlA * 10 ^ (-k0).toNat < 2 ^ 1280)
    (hv107_k0 : ((v107 >>> 32).truncate 16).toInt = k0)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40Own (ab 0 + 16#64) mant.toNat ∗
     Big32x40Own (ab 0 + 184#64) minus.toNat ∗
     Big32x40Own (ab 0 + 352#64) plus.toNat ∗
     Big32x40Own (ab 0 + 520#64) 1 ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        9 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
           .int .w64 (exp.signExtend 64), .int .w64 (ab 0 + 520#64),
           .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
           .int .w64 v107, .int .w64 (ab 0 + 1408#64)] := by
  have ⟨_, _, hexp_neg⟩ := dragon_exp_sign_bits_v4 exp hexp_lo hexp_hi
  have ⟨_, _, hk0_eq0, _, _⟩ :=
    dragon_k0_sign_bits_v4 v107 (by rw [hv107_k0]; exact hk0_lo) (by rw [hv107_k0]; exact hk0_hi)
  let e := (-exp.toInt).toNat
  have he_lt : e < 1280 := by clear hk0_init hsvA_eq hvalid; omega
  have he_bv : BitVec.sshiftRight ((0x0#32 - (exp.signExtend 64).truncate 32).zeroExtend 64 <<< 48) 48 =
      BitVec.ofNat 64 e := hexp_neg hexp_lt
  have hnot_nn : ¬ (0 ≤ exp.toInt) := by clear hk0_init hsvA_eq hvalid; omega
  have hpow2_eq : (svA, smlA, smhA, scA) = (mant.toNat, minus.toNat, plus.toNat, 2 ^ e) := by
    rw [hsvA_eq]; unfold dragonInitPow2; simp only [hnot_nn, ↓reduceIte]; rfl
  have hsvA_v : svA = mant.toNat := (Prod.mk.inj hpow2_eq).1
  have hsmlA_v : smlA = minus.toNat := (Prod.mk.inj (Prod.mk.inj hpow2_eq).2).1
  have hsmhA_v : smhA = plus.toNat := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hpow2_eq).2).2).1
  have hscA_v : scA = 2 ^ e := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hpow2_eq).2).2).2
  have hsvA_p : 0 < svA := by clear hk0_init hsvA_eq hvalid; omega
  have hsmlA_p : 0 < smlA := by clear hk0_init hsvA_eq hvalid; omega
  have hsmhA_p : 0 < smhA := by clear hk0_init hsvA_eq hvalid; omega
  have hscA_p : 0 < scA := by rw [hscA_v]; exact Nat.pow_pos (by decide)
  let Rbase : SepProp :=
    ptsToU64 (ab 0) .full 0#64 ∗
    dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
    ptsToUninit bufPtr bufLen ∗
    Big32x40Own (ab 0 + 16#64) mant.toNat ∗
    Big32x40Own (ab 0 + 184#64) minus.toNat ∗
    Big32x40Own (ab 0 + 352#64) plus.toNat ∗
    ptsToUninit (ab 0 + 688#64) 168 ∗
    ptsToUninit (ab 0 + 864#64) 168 ∗
    ptsToUninit (ab 0 + 1040#64) 168 ∗
    ptsToUninit (ab 0 + 1216#64) 168
  refine dragonWp_step (blkId := 9) rfl rfl ?_
  iterate 9 d_pure
  refine wpOps_conseq ?_
    (wp_dragon_mulPow2 (ptr := ab 0 + 520#64) (v := 1) (n := e) (R := Rbase)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
            show (0x30#64 : BitVec 64).toNat % 64 = 48 from rfl, he_bv]; rfl)
      he_lt (Or.inl (by decide)) (by rw [Nat.one_mul, ← hscA_v]; exact hscA_lt) ?_)
  · dsimp only [Rbase]; sep_perm
  iterate 6 d_pure
  apply wpOps_nil_erased
  by_cases hk0_nn : 0 ≤ k0
  · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp only [envGet, List.getD_cons_zero, Val.asBool, hk0_eq0, hv107_k0, decide_eq_true hk0_nn]) rfl ?_
    d_env
    rw [bv64_lshr_32_norm]
    refine dragonWp_conseq ?_
      (dragon_blk8_to_11_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
        hsvA_p hsmlA_p hsmhA_p hscA_p hk0_lo hk0_hi hk0_nn hv107_k0 hk0_init hsvA_eq hvalid)
    dsimp only [Rbase]; rw [Nat.one_mul, hsvA_v, hsmlA_v, hsmhA_v, hscA_v]; sep_perm
  · have hk0_lt : k0 < 0 := by clear hk0_init hsvA_eq hvalid; omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp only [envGet, List.getD_cons_zero, Val.asBool, hk0_eq0, hv107_k0, decide_eq_false hk0_nn]) rfl ?_
    d_env
    rw [bv64_lshr_32_norm]
    have ⟨h1, h2⟩ := hk0_neg_lt hk0_lt
    refine dragonWp_conseq ?_
      (dragon_blk10_to_11_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
        hsvA_p hsmlA_p hsmhA_p hscA_p hk0_lo hk0_hi hk0_lt h1 h2 hv107_k0 hk0_init hsvA_eq hvalid)
    dsimp only [Rbase]; rw [Nat.one_mul, hsvA_v, hsmlA_v, hsmhA_v, hscA_v]; sep_perm

/-! ## 5. `Blk6`: Stack Slot Initialization & `k0` Computation -/

set_option maxRecDepth 8000 in
private theorem dragon_blk6_to_11_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {svA smlA smhA scA : Nat} {k0 : Int}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hdec_bnd : decodedPtr.toNat + 27 ≤ 2 ^ 64)
    (hmant_ne : mant ≠ 0#64) (hminus_ne : minus ≠ 0#64) (hplus_ne : plus ≠ 0#64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hexp_lo : (-1279 : Int) ≤ exp.toInt) (hexp_hi : exp.toInt ≤ 1279)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511)
    (hsvA_lt : svA < 2 ^ 1280) (hsmlA_lt : smlA < 2 ^ 1280)
    (hsmhA_lt : smhA < 2 ^ 1280) (hscA_lt : scA < 2 ^ 1280)
    (hk0_neg_lt : k0 < 0 → svA * 10 ^ (-k0).toNat < 2 ^ 1280 ∧ smlA * 10 ^ (-k0).toNat < 2 ^ 1280)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToUninit (ab 0 + 16#64) 168 ∗
     ptsToUninit (ab 0 + 184#64) 168 ∗
     ptsToUninit (ab 0 + 352#64) 168 ∗
     ptsToUninit (ab 0 + 520#64) 168 ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168 ∗
     dragonPads (ab 0) ∗
     ptsToUninit sretPtr 18 ∗
     ptsToUninit bufPtr bufLen ∗
     ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
     ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
     ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
     ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
     ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8]) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        6 [.int .w64 decodedPtr, .int .w64 bufPtr, .int .w64 sretPtr,
           .int .w64 plus, .int .w64 minus, .int .w64 mant,
           .int .w64 (plus + mant), .int .w64 (BitVec.ofNat 64 bufLen),
           .int .w64 (ab 0 + 1408#64)] := by
  have hmant_pos : 0 < mant.toNat := by
    have : mant.toNat ≠ 0 := fun h => hmant_ne (BitVec.eq_of_toNat_eq (by simpa using h)); clear hk0_init hsvA_eq hvalid; omega
  have hminus_pos : 0 < minus.toNat := by
    have : minus.toNat ≠ 0 := fun h => hminus_ne (BitVec.eq_of_toNat_eq (by simpa using h)); clear hk0_init hsvA_eq hvalid; omega
  have hplus_pos : 0 < plus.toNat := by
    have : plus.toNat ≠ 0 := fun h => hplus_ne (BitVec.eq_of_toNat_eq (by simpa using h)); clear hk0_init hsvA_eq hvalid; omega
  have hb_sv : (ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  have hb_sml : (ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  have hb_smh : (ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  have hb_sc : (ab 0 + 520#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  -- Pre-split the 4 Big32x40 uninit slots into coarse pieces
  have hsp_sv : ptsToUninit (ab 0 + 16#64) 168 =
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 128 ∗
      ptsToUninit (ab 0 + 152#64) 16 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
      ptsToUninit (ab 0 + 176#64) 8 := by
    have s1 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 160) (by decide)
    have s2 := ptsToUninit_add (addr := ab 0 + 24#64) (m := 128) (n := 32) (by decide)
    have s3 := ptsToUninit_add (addr := ab 0 + 152#64) (m := 16) (n := 16) (by decide)
    have s4 := ptsToUninit_add (addr := ab 0 + 168#64) (m := 8) (n := 8) (by decide)
    rw [ab_add_sum (ab 0) 16#64 8#64 24#64] at s1
    rw [ab_add_sum (ab 0) 24#64 128#64 152#64] at s2
    rw [ab_add_sum (ab 0) 152#64 16#64 168#64] at s3
    rw [ab_add_sum (ab 0) 168#64 8#64 176#64] at s4
    rw [s1, s2, s3, s4]
  have hsp_sml : ptsToUninit (ab 0 + 184#64) 168 =
      ptsToUninit (ab 0 + 184#64) 8 ∗ ptsToUninit (ab 0 + 192#64) 80 ∗
      ptsToUninit (ab 0 + 272#64) 64 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
      ptsToUninit (ab 0 + 344#64) 8 := by
    have s1 := ptsToUninit_add (addr := ab 0 + 184#64) (m := 8) (n := 160) (by decide)
    have s2 := ptsToUninit_add (addr := ab 0 + 192#64) (m := 80) (n := 80) (by decide)
    have s3 := ptsToUninit_add (addr := ab 0 + 272#64) (m := 64) (n := 16) (by decide)
    have s4 := ptsToUninit_add (addr := ab 0 + 336#64) (m := 8) (n := 8) (by decide)
    rw [ab_add_sum (ab 0) 184#64 8#64 192#64] at s1
    rw [ab_add_sum (ab 0) 192#64 80#64 272#64] at s2
    rw [ab_add_sum (ab 0) 272#64 64#64 336#64] at s3
    rw [ab_add_sum (ab 0) 336#64 8#64 344#64] at s4
    rw [s1, s2, s3, s4]
  have hsp_smh : ptsToUninit (ab 0 + 352#64) 168 =
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 ∗
      ptsToUninit (ab 0 + 360#64) 144 ∗ ptsToUninit (ab 0 + 504#64) 8 ∗
      ptsToUninit (ab 0 + 512#64) 8 := by
    have s1 := ptsToUninit_add (addr := ab 0 + 352#64) (m := 4) (n := 164) (by decide)
    have s2 := ptsToUninit_add (addr := ab 0 + 356#64) (m := 4) (n := 160) (by decide)
    have s3 := ptsToUninit_add (addr := ab 0 + 360#64) (m := 144) (n := 16) (by decide)
    have s4 := ptsToUninit_add (addr := ab 0 + 504#64) (m := 8) (n := 8) (by decide)
    rw [ab_add_sum (ab 0) 352#64 4#64 356#64] at s1
    rw [ab_add_sum (ab 0) 356#64 4#64 360#64] at s2
    rw [ab_add_sum (ab 0) 360#64 144#64 504#64] at s3
    rw [ab_add_sum (ab 0) 504#64 8#64 512#64] at s4
    rw [s1, s2, s3, s4]
  have hsp_sc : ptsToUninit (ab 0 + 520#64) 168 =
      ptsToUninit (ab 0 + 520#64) 4 ∗ ptsToUninit (ab 0 + 524#64) 128 ∗
      ptsToUninit (ab 0 + 652#64) 12 ∗ ptsToUninit (ab 0 + 664#64) 16 ∗
      ptsToUninit (ab 0 + 680#64) 8 := by
    have s1 := ptsToUninit_add (addr := ab 0 + 520#64) (m := 4) (n := 164) (by decide)
    have s2 := ptsToUninit_add (addr := ab 0 + 524#64) (m := 128) (n := 36) (by decide)
    have s3 := ptsToUninit_add (addr := ab 0 + 652#64) (m := 12) (n := 24) (by decide)
    have s4 := ptsToUninit_add (addr := ab 0 + 664#64) (m := 16) (n := 8) (by decide)
    rw [ab_add_sum (ab 0) 520#64 4#64 524#64] at s1
    rw [ab_add_sum (ab 0) 524#64 128#64 652#64] at s2
    rw [ab_add_sum (ab 0) 652#64 12#64 664#64] at s3
    rw [ab_add_sum (ab 0) 664#64 16#64 680#64] at s4
    rw [s1, s2, s3, s4]
  refine dragonWp_step (blkId := 6) rfl rfl ?_
  -- Ops 0..7
  iterate 8 d_pure
  -- Group untouched slots across ops 8..43 into a single opaque frame R6_rest
  let R6_rest : SepProp :=
    ptsToU64 (ab 0) .full 0#64 ∗
    ptsToUninit (ab 0 + 184#64) 168 ∗
    ptsToUninit (ab 0 + 356#64) 4 ∗
    ptsToUninit (ab 0 + 360#64) 144 ∗
    ptsToUninit (ab 0 + 504#64) 8 ∗
    ptsToUninit (ab 0 + 512#64) 8 ∗
    ptsToUninit (ab 0 + 24#64) 128 ∗
    ptsToUninit (ab 0 + 520#64) 168 ∗
    ptsToUninit (ab 0 + 688#64) 168 ∗
    ptsToUninit (ab 0 + 864#64) 168 ∗
    ptsToUninit (ab 0 + 1040#64) 168 ∗
    ptsToUninit (ab 0 + 1216#64) 168 ∗
    dragonPads (ab 0) ∗
    ptsToUninit sretPtr 18 ∗
    ptsToUninit bufPtr bufLen ∗
    ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
    ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
    ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus)
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 8#64) 8 ∗
      (ptsToUninit (ab 0 + 352#64) 4 ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 168#64) 8 ∗
       ptsToUninit (ab 0 + 176#64) 8 ∗
       ptsToUninit (ab 0 + 152#64) 16 ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest))
    (by dsimp only [R6_rest]; rw [hsp_smh, hsp_sv]; sep_perm) ?_
  -- Op 8: store sretPtr at ab 0 + 8
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 4 14 _ _ _ _ (ab 0 + 8#64)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl) ?_
  -- Op 9: store plus.truncate 32 at ab 0 + 352
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 352#64) 4 ∗
      (ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 168#64) 8 ∗
       ptsToUninit (ab 0 + 176#64) 8 ∗
       ptsToUninit (ab 0 + 152#64) 16 ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w32 3 2 _ _ _ _ (ab 0 + 352#64)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl) ?_
  -- Op 10: load exp from decodedPtr + 0x18
  refine wpOps_conseq (Q :=
      ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
      (ptsTo (ab 0 + 352#64) .full (Val.encodeLE .w32 (.int .w32 (plus.truncate 32))) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 168#64) 8 ∗
       ptsToUninit (ab 0 + 176#64) 8 ∗
       ptsToUninit (ab 0 + 152#64) 16 ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_load_erased _ _ _ _ .w16 0 _ _ _ _ (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp)
    (by simp only [envGet, List.getD_cons_zero, Val.as64])
    (by simp [Arm64.leBytes16]) ?_
  rw [decodeLE_w16_leBytes16]
  -- Ops 11..23 (up to clz)
  iterate 13 d_pure
  -- Generalize clz immediately so kernel never unfolds bvClz / countLeadingZeros!
  generalize hclz : bvClz (plus + mant - 0x1#64) = clzVal
  -- Ops 24..38
  iterate 15 d_pure
  -- Op 39: store mant at ab 0 + 16
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 16#64) 8 ∗
      (ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (ab 0 + 352#64) .full (Val.encodeLE .w32 (.int .w32 (plus.truncate 32))) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       ptsToUninit (ab 0 + 168#64) 8 ∗
       ptsToUninit (ab 0 + 176#64) 8 ∗
       ptsToUninit (ab 0 + 152#64) 16 ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 24 0 _ _ _ _ (ab 0 + 16#64)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl) ?_
  -- Op 40: store 0#64 at ab 0 + 168
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 168#64) 8 ∗
      (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 (bvInsertBits 32 32 ((mant.truncate 32).zeroExtend 64) (((mant >>> ((0x20#64 : BitVec 64).toNat % 64)).truncate 32).zeroExtend 64)))) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (ab 0 + 352#64) .full (Val.encodeLE .w32 (.int .w32 (plus.truncate 32))) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       ptsToUninit (ab 0 + 176#64) 8 ∗
       ptsToUninit (ab 0 + 152#64) 16 ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 13 12 _ _ _ _ (ab 0 + 168#64)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl) ?_
  -- Op 41: store svLen at ab 0 + 176
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 176#64) 8 ∗
      (ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 (bvInsertBits 32 32 ((mant.truncate 32).zeroExtend 64) (((mant >>> ((0x20#64 : BitVec 64).toNat % 64)).truncate 32).zeroExtend 64)))) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (ab 0 + 352#64) .full (Val.encodeLE .w32 (.int .w32 (plus.truncate 32))) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       ptsToUninit (ab 0 + 152#64) 16 ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 10 16 _ _ _ _ (ab 0 + 176#64)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact ab_add_sum (ab 0) _ _ _) ?_
  simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]
  have hsel_sv : ∀ c : Bool,
      (if Val.ty (if c = true then Val.int .w64 1#64 else Val.int .w64 2#64) = Ty.int .w64 then
        (if c = true then Val.int .w64 1#64 else Val.int .w64 2#64)
       else Val.default (Ty.int .w64)) = Val.int .w64 (if c = true then 1#64 else 2#64) := fun c => by
    cases c <;> simp
  unfold Val.ty at hsel_sv
  rw [hsel_sv]
  -- Op 42: store 0#128 at ab 0 + 152
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 152#64) 16 ∗
      (ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w64 (.int .w64 (if mant >>> ((0x20#64 : BitVec 64).toNat % 64) == 0#64 then 0x1#64 else 0x2#64))) ∗
       ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 (bvInsertBits 32 32 ((mant.truncate 32).zeroExtend 64) (((mant >>> ((0x20#64 : BitVec 64).toNat % 64)).truncate 32).zeroExtend 64)))) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (ab 0 + 352#64) .full (Val.encodeLE .w32 (.int .w32 (plus.truncate 32))) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 5 34 _ _ _ _ (ab 0 + 152#64)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact ab_add_sum (ab 0) _ _ _) ?_
  -- Op 43: load inclusive byte from decodedPtr + 0x1a
  refine wpOps_conseq (Q :=
      ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
      (ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w64 (.int .w64 (if mant >>> ((0x20#64 : BitVec 64).toNat % 64) == 0#64 then 0x1#64 else 0x2#64))) ∗
       ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 (bvInsertBits 32 32 ((mant.truncate 32).zeroExtend 64) (((mant >>> ((0x20#64 : BitVec 64).toNat % 64)).truncate 32).zeroExtend 64)))) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (ab 0 + 352#64) .full (Val.encodeLE .w32 (.int .w32 (plus.truncate 32))) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       R6_rest)) (by sep_perm) ?_
  refine wpOps_cons_load_erased _ _ _ _ .w8 3 _ _ _ _ (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8]
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]) rfl ?_
  rw [decodeLE_w8_singleton]
  -- Repack dragonExitCtx right now to keep SepProp small!
  let Rexit : SepProp :=
    ptsToU64 (ab 0) .full 0#64 ∗
    dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
    ptsToUninit bufPtr bufLen ∗
    ptsToUninit (ab 0 + 688#64) 168 ∗
    ptsToUninit (ab 0 + 864#64) 168 ∗
    ptsToUninit (ab 0 + 1040#64) 168 ∗
    ptsToUninit (ab 0 + 1216#64) 168
  have hrepack_exit :
      (ptsToU64 (ab 0) .full 0#64 ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 sretPtr)) ∗
       dragonPads (ab 0) ∗
       ptsToUninit sretPtr 18 ∗
       ptsToUninit bufPtr bufLen ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToUninit (ab 0 + 1216#64) 168 ∗
       ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
       ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
       ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8]) ⊢ Rexit := by
    dsimp only [Rexit, dragonExitCtx]
    unfold DragonDecodedOwn ptsToU64
    rw [dragon_decoded_split5, encodeLE_w64_int64]
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (pure_intro (P := emp) hdec_bnd) Entails.rfl) (by sep_perm))
  -- Also stash sv/smh/sc pieces into compact lets
  let RsvPart : SepProp :=
    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 mant) ∗
    ptsToUninit (ab 0 + 24#64) 128 ∗
    ptsTo (ab 0 + 152#64) .full (List.replicate 16 0#8) ∗
    ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 0#64) ∗
    ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 (if mant >>> 32 == 0#64 then 0x1#64 else 0x2#64))
  have hrsv_eq :
      (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 (bvInsertBits 32 32 ((mant.truncate 32).zeroExtend 64) (((mant >>> ((0x20#64 : BitVec 64).toNat % 64)).truncate 32).zeroExtend 64)))) ∗
       ptsToUninit (ab 0 + 24#64) 128 ∗
       ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w64 (.int .w64 (if mant >>> ((0x20#64 : BitVec 64).toNat % 64) == 0#64 then 0x1#64 else 0x2#64)))) ⊢ RsvPart := by
    dsimp only [RsvPart]
    rw [bv64_lshr_32_norm, bvInsertBits32_reconstruct]
    exact Entails.rfl
  -- Ops 44..159 (116 pure ops) in ONE step via wpOps_skipPure_bind!
  refine wpOps_skipPure_bind fun env160 rest160 h160 => ?_
  simp only [ProofLib.V4.Tactics.stepPurePrefix, evalCorePureOp, envGetList, envGet, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.asBool,
    argAt, evalBinOp, evalCmpPred, W.bits, ↓reduceDIte, ↓reduceIte,
    ite_val_int64] at h160
  injection h160 with henv160 hrest160
  rw [hrest160]; clear hrest160 rest160
  have hv151 : envGet env160 151 = .v128 0#128 := by rw [henv160]; rfl
  have hv0 : envGet env160 0 = .int .w64 minus := by
    rw [henv160]; simp only [envGet, List.getD_cons_zero, bv64_lshr_32_norm, bvInsertBits32_reconstruct]
  have hv47 : envGet env160 47 = .int .w64 0#64 := by rw [henv160]; rfl
  have hv51 : envGet env160 51 = .int .w64 (if minus >>> 32 == 0#64 then 0x1#64 else 0x2#64) := by
    rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, bv64_lshr_32_norm]
  have hv33 : envGet env160 33 = .int .w64 0#64 := by rw [henv160]; rfl
  have hv43 : envGet env160 43 = .int .w64 (if plus >>> 32 == 0#64 then 0x1#64 else 0x2#64) := by
    rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, bv64_lshr_32_norm]
  have hv29 : envGet env160 29 = .int .w32 ((plus >>> 32).truncate 32) := by
    rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, bv64_lshr_32_norm]
  have hv135 : envGet env160 135 = .int .w64 1#64 := by rw [henv160]; rfl
  have hv136 : envGet env160 136 = .int .w32 1#32 := by rw [henv160]; rfl
  -- Ops 160..203: initialize sml, smh, sv, sc
  -- First repack exit + svPart and split sml
  let R160_tail : SepProp :=
    ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
    ptsToUninit (ab 0 + 356#64) 4 ∗
    ptsToUninit (ab 0 + 504#64) 8 ∗
    ptsToUninit (ab 0 + 512#64) 8 ∗
    RsvPart ∗ ptsToUninit (ab 0 + 520#64) 168 ∗ Rexit
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 184#64) 8 ∗
      (ptsToUninit (ab 0 + 192#64) 80 ∗
       ptsToUninit (ab 0 + 272#64) 64 ∗
       ptsToUninit (ab 0 + 336#64) 8 ∗
       ptsToUninit (ab 0 + 344#64) 8 ∗
       ptsToUninit (ab 0 + 360#64) 144 ∗
       R160_tail)) ?_ ?_
  · dsimp only [R6_rest, R160_tail]
    rw [hsp_sml, show Val.encodeLE .w32 (.int .w32 (plus.truncate 32)) = Arm64.leBytes32 (plus.truncate 32) from rfl]
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hrepack_exit (sepConj_mono hrsv_eq Entails.rfl)) (by sep_perm))
  -- Op 160: store minus at ab 0 + 184
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 111 0 _ _ _ _ (ab 0 + 184#64)
    (by rw [henv160]; rfl) ?_
  rw [hv0]
  -- Ops 161..164: 4× zero16 at ab 0 + 272, 288, 304, 320 (sml upper half)
  have h161_base : (ab 0 + 272#64).toNat + 64 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  refine wpOps_conseq (Q := ptsTo (ab 0 + 272#64) .full (List.replicate 0 0#8) ∗
      ptsToUninit (ab 0 + 272#64 + BitVec.ofNat 64 0) (16 + 48) ∗
      (ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 minus)) ∗
       ptsToUninit (ab 0 + 192#64) 80 ∗
       ptsToUninit (ab 0 + 336#64) 8 ∗
       ptsToUninit (ab 0 + 344#64) 8 ∗
       ptsToUninit (ab 0 + 360#64) 144 ∗
       R160_tail))
    (by rw [BitVec.add_zero]; exact Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq (ptsTo_nil _ _).symm) Entails.rfl)) ?_
  refine wp_store_zero16_fwd (p := ab 0 + 272#64) (n := 0) (rem := 48) h161_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 272#64) (n := 16) (rem := 32) h161_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 272#64) (n := 32) (rem := 16) h161_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd_last (p := ab 0 + 272#64) (n := 48) h161_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  -- Ops 165..173: 9× zero16 at ab 0 + 360..488 (smh 144B)
  have h165_base : (ab 0 + 360#64).toNat + 144 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  refine wpOps_conseq (Q := ptsTo (ab 0 + 360#64) .full (List.replicate 0 0#8) ∗
      ptsToUninit (ab 0 + 360#64 + BitVec.ofNat 64 0) (16 + 128) ∗
      (ptsTo (ab 0 + 272#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 minus)) ∗
       ptsToUninit (ab 0 + 192#64) 80 ∗
       ptsToUninit (ab 0 + 336#64) 8 ∗
       ptsToUninit (ab 0 + 344#64) 8 ∗
       R160_tail))
    (by rw [BitVec.add_zero]; exact Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq (ptsTo_nil _ _).symm) Entails.rfl)) ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 0) (rem := 128) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 16) (rem := 112) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 32) (rem := 96) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 48) (rem := 80) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 64) (rem := 64) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 80) (rem := 48) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 96) (rem := 32) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 360#64) (n := 112) (rem := 16) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd_last (p := ab 0 + 360#64) (n := 128) h165_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  -- Ops 174..178: 5× zero16 at ab 0 + 192..256 (sml lower 80B)
  have h174_base : (ab 0 + 192#64).toNat + 80 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  refine wpOps_conseq (Q := ptsTo (ab 0 + 192#64) .full (List.replicate 0 0#8) ∗
      ptsToUninit (ab 0 + 192#64 + BitVec.ofNat 64 0) (16 + 64) ∗
      (ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsTo (ab 0 + 272#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 minus)) ∗
       ptsToUninit (ab 0 + 336#64) 8 ∗
       ptsToUninit (ab 0 + 344#64) 8 ∗
       R160_tail))
    (by rw [BitVec.add_zero]; exact Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq (ptsTo_nil _ _).symm) Entails.rfl)) ?_
  refine wp_store_zero16_fwd (p := ab 0 + 192#64) (n := 0) (rem := 64) h174_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 192#64) (n := 16) (rem := 48) h174_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 192#64) (n := 32) (rem := 32) h174_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 192#64) (n := 48) (rem := 16) h174_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd_last (p := ab 0 + 192#64) (n := 64) h174_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  -- Op 179: store 0#64 at ab 0 + 336
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 336#64) 8 ∗
      (ptsTo (ab 0 + 192#64) .full (List.replicate 80 0#8) ∗
       ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsTo (ab 0 + 272#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 minus)) ∗
       ptsToUninit (ab 0 + 344#64) 8 ∗
       R160_tail)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 48 47 _ _ _ _ (ab 0 + 336#64)
    (by rw [henv160]; rfl) ?_
  rw [hv47]
  -- Op 180: store smlLen at ab 0 + 344
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 344#64) 8 ∗
      (ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 192#64) .full (List.replicate 80 0#8) ∗
       ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsTo (ab 0 + 272#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 minus)) ∗
       R160_tail)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 45 51 _ _ _ _ (ab 0 + 344#64)
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) ?_
  rw [hv51]
  -- Pack Big32x40Own (ab 0 + 184) minus.toNat!
  have hsml_join144 : ptsTo (ab 0 + 192#64) .full (List.replicate 80 0#8) ∗
      ptsTo (ab 0 + 272#64) .full (List.replicate 64 0#8) =
      ptsTo (ab 0 + 192#64) .full (List.replicate 144 0#8) := by
    rw [show List.replicate 144 0#8 = List.replicate 80 0#8 ++ List.replicate 64 0#8 from rfl]
    have h := ptsTo_append (addr := ab 0 + 192#64) (dq := .full)
      (bs1 := List.replicate 80 0#8) (bs2 := List.replicate 64 0#8) (by simp)
    rw [show (List.replicate 80 0#8).length = 80 from rfl, ab_add_sum (ab 0) 192#64 80#64 272#64] at h
    exact h.symm
  have hsml_pack :
      (ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 minus)) ∗
       ptsTo (ab 0 + 192#64) .full (List.replicate 80 0#8) ∗
       ptsTo (ab 0 + 272#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 344#64) .full (Val.encodeLE .w64 (.int .w64 (if minus >>> 32 == 0#64 then 0x1#64 else 0x2#64)))) ⊢
        Big32x40Own (ab 0 + 184#64) minus.toNat := by
    have h1 := dragon_pack_u64_big (p := ab 0 + 184#64) (x := minus) hb_sml hminus_ne
    rw [ab_add_sum (ab 0) 184#64 8#64 192#64, ab_add_sum (ab 0) 184#64 152#64 336#64,
        ab_add_sum (ab 0) 184#64 160#64 344#64] at h1
    exact Entails.trans (by rw [← hsml_join144]; sep_perm) h1
  -- Ops 181..188: 8× zero16 at ab 0 + 24..136 (sv 128B)
  have h181_base : (ab 0 + 24#64).toNat + 128 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  refine wpOps_conseq (Q := ptsTo (ab 0 + 24#64) .full (List.replicate 0 0#8) ∗
      ptsToUninit (ab 0 + 24#64 + BitVec.ofNat 64 0) (16 + 112) ∗
      Big32x40Own (ab 0 + 184#64) minus.toNat ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 mant) ∗
      ptsTo (ab 0 + 152#64) .full (List.replicate 16 0#8) ∗
      ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 0#64) ∗
      ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 (if mant >>> 32 == 0#64 then 0x1#64 else 0x2#64)) ∗
      ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
      ptsToUninit (ab 0 + 356#64) 4 ∗
      ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
      ptsToUninit (ab 0 + 504#64) 8 ∗
      ptsToUninit (ab 0 + 512#64) 8 ∗
      ptsToUninit (ab 0 + 520#64) 168 ∗ Rexit) ?_ ?_
  · dsimp only [R160_tail, RsvPart]
    rw [BitVec.add_zero]
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hsml_pack (sepConj_mono (Entails.of_eq (ptsTo_nil (ab 0 + 24#64) .full).symm) Entails.rfl)) (by sep_perm))
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 0) (rem := 112) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 16) (rem := 96) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 32) (rem := 80) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 48) (rem := 64) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 64) (rem := 48) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 80) (rem := 32) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd (p := ab 0 + 24#64) (n := 96) (rem := 16) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_fwd_last (p := ab 0 + 24#64) (n := 112) h181_base
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  -- Pack Big32x40Own (ab 0 + 16) mant.toNat!
  have hsv_join144 : ptsTo (ab 0 + 24#64) .full (List.replicate 128 0#8) ∗
      ptsTo (ab 0 + 152#64) .full (List.replicate 16 0#8) =
      ptsTo (ab 0 + 24#64) .full (List.replicate 144 0#8) := by
    rw [show List.replicate 144 0#8 = List.replicate 128 0#8 ++ List.replicate 16 0#8 from rfl]
    have h := ptsTo_append (addr := ab 0 + 24#64) (dq := .full)
      (bs1 := List.replicate 128 0#8) (bs2 := List.replicate 16 0#8) (by simp)
    rw [show (List.replicate 128 0#8).length = 128 from rfl, ab_add_sum (ab 0) 24#64 128#64 152#64] at h
    exact h.symm
  have hsv_pack :
      (ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 mant) ∗
       ptsTo (ab 0 + 24#64) .full (List.replicate 128 0#8) ∗
       ptsTo (ab 0 + 152#64) .full (List.replicate 16 0#8) ∗
       ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 0#64) ∗
       ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 (if mant >>> 32 == 0#64 then 0x1#64 else 0x2#64))) ⊢
        Big32x40Own (ab 0 + 16#64) mant.toNat := by
    have h1 := dragon_pack_u64_big (p := ab 0 + 16#64) (x := mant) hb_sv hmant_ne
    rw [ab_add_sum (ab 0) 16#64 8#64 24#64, ab_add_sum (ab 0) 16#64 152#64 168#64,
        ab_add_sum (ab 0) 16#64 160#64 176#64] at h1
    exact Entails.trans (by rw [← hsv_join144]; sep_perm) h1
  -- Ops 189..191: finish smh (+504, +512, +356)
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 504#64) 8 ∗
      (Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
       ptsToUninit (ab 0 + 356#64) 4 ∗
       ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsToUninit (ab 0 + 512#64) 8 ∗
       ptsToUninit (ab 0 + 520#64) 168 ∗ Rexit)) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsv_pack Entails.rfl) (by sep_perm))
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 34 33 _ _ _ _ (ab 0 + 504#64)
    (by rw [henv160]; rfl) ?_
  rw [hv33]
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 512#64) 8 ∗
      (ptsTo (ab 0 + 504#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
       ptsToUninit (ab 0 + 356#64) 4 ∗
       ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsToUninit (ab 0 + 520#64) 168 ∗ Rexit)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 31 43 _ _ _ _ (ab 0 + 512#64)
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) ?_
  rw [hv43]
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 356#64) 4 ∗
      (ptsTo (ab 0 + 512#64) .full (Val.encodeLE .w64 (.int .w64 (if plus >>> 32 == 0#64 then 0x1#64 else 0x2#64))) ∗
       ptsTo (ab 0 + 504#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
       ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsToUninit (ab 0 + 520#64) 168 ∗ Rexit)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w32 30 29 _ _ _ _ (ab 0 + 356#64)
    (by rw [henv160]; rfl) ?_
  rw [hv29]
  -- Pack Big32x40Own (ab 0 + 352) plus.toNat!
  have hsmh_join8 : ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
      ptsTo (ab 0 + 356#64) .full (Arm64.leBytes32 ((plus >>> 32).truncate 32)) =
      ptsTo (ab 0 + 352#64) .full (Arm64.leBytes64 plus) := by
    rw [← dragon_u64_leBytes_split32 plus]
    have h := ptsTo_append (addr := ab 0 + 352#64) (dq := .full)
      (bs1 := Arm64.leBytes32 (plus.truncate 32)) (bs2 := Arm64.leBytes32 ((plus >>> 32).truncate 32))
      (by simp [Arm64.leBytes32])
    rw [show (Arm64.leBytes32 (plus.truncate 32)).length = 4 from rfl,
        ab_add_sum (ab 0) 352#64 4#64 356#64] at h
    exact h.symm
  have hsmh_pack :
      (ptsTo (ab 0 + 352#64) .full (Arm64.leBytes32 (plus.truncate 32)) ∗
       ptsTo (ab 0 + 356#64) .full (Val.encodeLE .w32 (.int .w32 ((plus >>> 32).truncate 32))) ∗
       ptsTo (ab 0 + 360#64) .full (List.replicate 144 0#8) ∗
       ptsTo (ab 0 + 504#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (ab 0 + 512#64) .full (Val.encodeLE .w64 (.int .w64 (if plus >>> 32 == 0#64 then 0x1#64 else 0x2#64)))) ⊢
        Big32x40Own (ab 0 + 352#64) plus.toNat := by
    have h1 := dragon_pack_u64_big (p := ab 0 + 352#64) (x := plus) hb_smh hplus_ne
    rw [ab_add_sum (ab 0) 352#64 8#64 360#64, ab_add_sum (ab 0) 352#64 152#64 504#64,
        ab_add_sum (ab 0) 352#64 160#64 512#64] at h1
    exact Entails.trans (by rw [← hsmh_join8]; dsimp only [Val.encodeLE]; sep_perm) h1
  -- Ops 192..203: initialize sc (ab 0 + 520, 168B, with 4B overlap at 664/652)
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 664#64) 16 ∗
      (ptsToUninit (ab 0 + 520#64) 4 ∗
       ptsToUninit (ab 0 + 524#64) 128 ∗
       ptsToUninit (ab 0 + 652#64) 12 ∗
       ptsToUninit (ab 0 + 680#64) 8 ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rexit)) ?_ ?_
  · rw [hsp_sc]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsmh_pack Entails.rfl) (by sep_perm))
  -- Op 192: store 0#128 at ab 0 + 664
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 27 151 _ _ _ _ (ab 0 + 664#64)
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) ?_
  rw [hv151]
  -- Handle 4B overlap: split [664..680) -> [664..668) + [668..680), uninit [664..668), merge with [652..664) -> [652..668)
  have hov : ptsTo (ab 0 + 664#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsToUninit (ab 0 + 652#64) 12 ⊢
      |==> (ptsToUninit (ab 0 + 652#64) 16 ∗ ptsTo (ab 0 + 668#64) .full (List.replicate 12 0#8)) := by
    have hsp16 : ptsTo (ab 0 + 664#64) .full (Val.encodeLE .w128 (.v128 0#128)) =
        ptsTo (ab 0 + 664#64) .full (List.replicate 4 0#8) ∗
        ptsTo (ab 0 + 668#64) .full (List.replicate 12 0#8) := by
      have h0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 4 0#8 ++ List.replicate 12 0#8 := rfl
      rw [h0]
      have h := ptsTo_append (addr := ab 0 + 664#64) (dq := .full)
        (bs1 := List.replicate 4 0#8) (bs2 := List.replicate 12 0#8) (by simp)
      rw [show (List.replicate 4 0#8).length = 4 from rfl, ab_add_sum (ab 0) 664#64 4#64 668#64] at h
      exact h
    rw [hsp16]
    have hu4 := ptsTo_uninit_of_full (ab 0 + 664#64) (List.replicate 4 0#8)
    have hmerge : ptsToUninit (ab 0 + 652#64) 12 ∗ ptsToUninit (ab 0 + 664#64) 4 =
        ptsToUninit (ab 0 + 652#64) 16 := by
      have h := ptsToUninit_add (addr := ab 0 + 652#64) (m := 12) (n := 4) (by decide)
      rw [ab_add_sum (ab 0) 652#64 12#64 664#64] at h
      exact h.symm
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hu4 Entails.rfl)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [← hmerge]; sep_perm))))
  refine wpOps_bupd_before_store (Q := ptsToUninit (ab 0 + 652#64) 16 ∗
      (ptsTo (ab 0 + 668#64) .full (List.replicate 12 0#8) ∗
       ptsToUninit (ab 0 + 520#64) 4 ∗
       ptsToUninit (ab 0 + 524#64) 128 ∗
       ptsToUninit (ab 0 + 680#64) 8 ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rexit)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hov (bupd_intro _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
  -- Op 193: store 0#128 at ab 0 + 652
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 25 151 _ _ _ _ (ab 0 + 652#64)
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) ?_
  rw [hv151]
  have h28 : ptsTo (ab 0 + 652#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 668#64) .full (List.replicate 12 0#8) =
      ptsTo (ab 0 + 524#64 + BitVec.ofNat 64 (112 + 16)) .full (List.replicate 28 0#8) := by
    have h0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := rfl
    rw [h0, show List.replicate 28 0#8 = List.replicate 16 0#8 ++ List.replicate 12 0#8 from rfl]
    have h := ptsTo_append (addr := ab 0 + 652#64) (dq := .full)
      (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 12 0#8) (by simp)
    rw [show (List.replicate 16 0#8).length = 16 from rfl, ab_add_sum (ab 0) 652#64 16#64 668#64] at h
    rw [show BitVec.ofNat 64 (112 + 16) = 128#64 from rfl, ab_add_sum (ab 0) 524#64 128#64 652#64]
    exact h.symm
  -- Ops 194..201: 8× zero16 backwards at ab 0 + 636, 620, ..., 524
  have hsc_524 : (ab 0 + 524#64).toNat + 156 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by decide)
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 524#64) (112 + 16) ∗
      ptsTo (ab 0 + 524#64 + BitVec.ofNat 64 (112 + 16)) .full (List.replicate 28 0#8) ∗
      (ptsToUninit (ab 0 + 520#64) 4 ∗
       ptsToUninit (ab 0 + 680#64) 8 ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rexit))
    (by rw [← h28]; sep_perm) ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 112) (n := 28) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 96) (n := 44) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 80) (n := 60) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 64) (n := 76) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 48) (n := 92) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 32) (n := 108) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 16) (n := 124) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  refine wp_store_zero16_bwd (p := ab 0 + 524#64) (rem := 0) (n := 140) hsc_524
    (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; (repeat rw [BitVec.add_assoc]); congr 1) hv151 ?_
  -- Op 202: store 1#64 at ab 0 + 680
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 680#64) 8 ∗
      (ptsToUninit (ab 0 + 524#64) 0 ∗
       ptsTo (ab 0 + 524#64 + BitVec.ofNat 64 0) .full (List.replicate 156 0#8) ∗
       ptsToUninit (ab 0 + 520#64) 4 ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rexit)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 8 135 _ _ _ _ (ab 0 + 680#64)
    (by rw [henv160]; rfl) ?_
  rw [hv135]
  -- Op 203: store 1#32 at ab 0 + 520
  refine wpOps_conseq (Q := ptsToUninit (ab 0 + 520#64) 4 ∗
      (ptsTo (ab 0 + 680#64) .full (Val.encodeLE .w64 (.int .w64 1#64)) ∗
       ptsToUninit (ab 0 + 524#64) 0 ∗
       ptsTo (ab 0 + 524#64 + BitVec.ofNat 64 0) .full (List.replicate 156 0#8) ∗
       Big32x40Own (ab 0 + 16#64) mant.toNat ∗
       Big32x40Own (ab 0 + 184#64) minus.toNat ∗
       Big32x40Own (ab 0 + 352#64) plus.toNat ∗ Rexit)) (by sep_perm) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w32 7 136 _ _ _ _ (ab 0 + 520#64)
    (by rw [henv160]; rfl) ?_
  rw [hv136]
  apply wpOps_nil_erased
  -- Pack Big32x40Own (ab 0 + 520) 1!
  have hsc_pack :
      (ptsTo (ab 0 + 520#64) .full (Val.encodeLE .w32 (.int .w32 1#32)) ∗
       ptsTo (ab 0 + 524#64 + BitVec.ofNat 64 0) .full (List.replicate 156 0#8) ∗
       ptsTo (ab 0 + 680#64) .full (Val.encodeLE .w64 (.int .w64 1#64)) ∗
       ptsToUninit (ab 0 + 524#64) 0) ⊢
        Big32x40Own (ab 0 + 520#64) 1 := by
    rw [BitVec.add_zero]
    have h0 : ptsToUninit (ab 0 + 524#64) 0 = emp := ptsToUninit_zero _
    have h1 := dragon_pack_1_big (p := ab 0 + 520#64) hb_sc
    rw [ab_add_sum (ab 0) 520#64 4#64 524#64, ab_add_sum (ab 0) 520#64 160#64 680#64] at h1
    exact Entails.trans (by rw [h0]; sep_perm) h1
  -- Establish algebraic identities for v107 and incl
  have hconst1 : bvInsertBits 32 16 (bvInsertBits 16 16 0x5080#64 0x4413#64) 0x13#64 = 0x1344135080#64 := by decide
  have hconst2 : bvInsertBits 16 16 0x4d42#32 0x4d10#32 = 0x4d104d42#32 := by decide
  have hincl_bv : (((if inclusive then 1#8 else 0#8).signExtend 32).zeroExtend 64) =
      BitVec.ofNat 64 (if inclusive then 1 else 0) := by cases inclusive <;> decide
  let v107 : BitVec 64 :=
    0x1344135080#64 +
      ((exp.signExtend 64 - BitVec.ofNat 64 clzVal).truncate 32).signExtend 64 *
      (0x4d104d42#32).signExtend 64
  have hv107_k0 : ((v107 >>> 32).truncate 16).toInt = k0 := by
    rw [hk0_init]; unfold dragonInitK
    dsimp only [v107]
    rw [← hclz, bvClz_eq_countLeadingZeros, BitVec.add_comm plus mant]
  have ⟨hexp_ne, _, _⟩ := dragon_exp_sign_bits_v4 exp hexp_lo hexp_hi
  have hterm_args : envGetList env160 [155, 112, 144, 98, 114, 59, 154] =
      [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
       .int .w64 (exp.signExtend 64), .int .w64 (ab 0 + 520#64),
       .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
       .int .w64 v107, .int .w64 (ab 0 + 1408#64)] := by
    rw [henv160]
    simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
      BitVec.zero_or, hincl_bv, hconst1, hconst2, v107]; rfl
  by_cases hexp_lt : exp.toInt < 0
  · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.asBool,
            hexp_ne, decide_eq_true hexp_lt]) hterm_args ?_
    refine dragonWp_conseq ?_
      (dragon_blk9_to_11_ok (v107 := v107) hbase_bnd hsret_bnd hbuf_bnd hbufLen64
        hmant_pos hminus_pos hplus_pos hexp_lo hexp_hi hexp_lt hk0_lo hk0_hi hscA_lt hk0_neg_lt
        hv107_k0 hk0_init hsvA_eq hvalid)
    dsimp only [Rexit]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsc_pack Entails.rfl) (by sep_perm))
  · have hexp_nn : 0 ≤ exp.toInt := by clear hk0_init hsvA_eq hvalid; omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [henv160]; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.asBool,
            hexp_ne, decide_eq_false hexp_lt]) hterm_args ?_
    refine dragonWp_conseq ?_
      (dragon_blk7_to_11_ok (v107 := v107) hbase_bnd hsret_bnd hbuf_bnd hbufLen64
        hmant_pos hminus_pos hplus_pos hexp_lo hexp_hi hexp_nn hk0_lo hk0_hi
        hsvA_lt hsmlA_lt hsmhA_lt hk0_neg_lt hv107_k0 hk0_init hsvA_eq hvalid)
    dsimp only [Rexit]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsc_pack Entails.rfl) (by sep_perm))

/-! ## 6. Entry (`Blk0..Blk5 -> Blk6`) -/

/-- Complete V4 WP proof of `dragon::format_shortest` from `Blk0` to exit (`dragonPost`). -/
theorem dragon_blk0_to_49_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit sretPtr 18 ∗
     ptsToUninit bufPtr bufLen ∗
     ptsToUninit (ab 0) 1408) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        0 [.int .w64 decodedPtr, .int .w64 bufPtr,
           .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 sretPtr] := by
  obtain ⟨k0, hk0_init⟩ : ∃ k0, k0 = dragonInitK mant plus exp := ⟨_, rfl⟩
  obtain ⟨⟨svA, smlA, smhA, scA⟩, hsvA_eq⟩ :
      ∃ t, t = dragonInitPow2 mant minus plus exp := ⟨_, rfl⟩
  have ⟨hmant_ne, hminus_ne, hplus_ne, hmp_lt, hminus_le, hbuf17, hbufLen64,
      hexp_lo, hexp_hi, hk0_lo, hk0_hi, hsvA_lt, hsmlA_lt, hsmhA_lt, hscA_lt, hk0_neg_lt⟩ :=
    dragon_valid_entry_bounds hk0_init hsvA_eq hvalid
  refine dragonWp_conseq (Q :=
      ⌜decodedPtr.toNat + 27 ≤ 2 ^ 64⌝ ∗
      (ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
       ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
       ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
       ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
       ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
       ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr bufLen ∗
       ptsToUninit (ab 0) 8 ∗
       ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 16#64) 168 ∗
       ptsToUninit (ab 0 + 184#64) 168 ∗
       ptsToUninit (ab 0 + 352#64) 168 ∗
       ptsToUninit (ab 0 + 520#64) 168 ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToUninit (ab 0 + 1216#64) 168 ∗
       dragonPads (ab 0))) ?_ ?_
  · unfold DragonDecodedOwn dragonPads
    rw [dragon_decoded_split5]
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_alloca_split (ab 0) hbase_bnd) Entails.rfl) (by sep_perm))
  refine dragonWp_pure_left ?_; intro hdec_bnd
  let R0_rest : SepProp :=
    ptsTo (decodedPtr + 0x18#64) dq (Arm64.leBytes16 exp) ∗
    ptsTo (decodedPtr + 0x1a#64) dq [if inclusive then 1#8 else 0#8] ∗
    ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr bufLen ∗
    ptsToUninit (ab 0 + 8#64) 8 ∗
    ptsToUninit (ab 0 + 16#64) 168 ∗
    ptsToUninit (ab 0 + 184#64) 168 ∗
    ptsToUninit (ab 0 + 352#64) 168 ∗
    ptsToUninit (ab 0 + 520#64) 168 ∗
    ptsToUninit (ab 0 + 688#64) 168 ∗
    ptsToUninit (ab 0 + 864#64) 168 ∗
    ptsToUninit (ab 0 + 1040#64) 168 ∗
    ptsToUninit (ab 0 + 1216#64) 168 ∗
    dragonPads (ab 0)
  refine dragonWp_conseq (Q :=
      ptsToUninit (ab 0) 8 ∗
      (ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
       ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
       ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
       R0_rest)) (by dsimp only [R0_rest]; sep_perm) ?_
  -- Blk0: store 0#64 at ab 0, load mant, check mant != 0
  refine dragonWp_step (blkId := 0) rfl rfl ?_
  iterate 3 d_pure
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 1 0 _ _ _ _ (ab 0)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact BitVec.add_zero _) ?_
  refine wpOps_conseq (Q :=
      ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
      (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
       ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
       R0_rest)) (by sep_perm) ?_
  refine wpOps_cons_load_erased _ _ _ _ .w64 6 _ _ _ _ decodedPtr dq (Arm64.leBytes64 mant)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64])
    (by simp [Arm64.leBytes64]) ?_
  rw [decodeLE_w64_leBytes64]
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]; exact hmant_ne) rfl ?_
  d_env
  -- Blk1: load minus, check minus != 0
  refine dragonWp_step (blkId := 1) rfl rfl ?_
  d_pure; d_pure
  refine wpOps_conseq (Q :=
      ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
      (ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
       ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
       R0_rest)) (by sep_perm) ?_
  refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ _ _ _ (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus)
    (by simp only [envGet, List.getD_cons_zero, Val.as64])
    (by simp [Arm64.leBytes64]) ?_
  rw [decodeLE_w64_leBytes64]
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]; exact hminus_ne) rfl ?_
  d_env
  -- Blk2: load plus, check plus != 0
  refine dragonWp_step (blkId := 2) rfl rfl ?_
  d_pure; d_pure
  refine wpOps_conseq (Q :=
      ptsTo (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus) ∗
      (ptsTo (decodedPtr + 0x8#64) dq (Arm64.leBytes64 minus) ∗
       ptsTo decodedPtr dq (Arm64.leBytes64 mant) ∗
       ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       R0_rest)) (by sep_perm) ?_
  refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ _ _ _ (decodedPtr + 0x10#64) dq (Arm64.leBytes64 plus)
    (by simp only [envGet, List.getD_cons_zero, Val.as64])
    (by simp [Arm64.leBytes64]) ?_
  rw [decodeLE_w64_leBytes64]
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]; exact hplus_ne) rfl ?_
  d_env
  -- Blk3: check plus + mant does not overflow u64
  refine dragonWp_step (blkId := 3) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, evalOvfPred, W.bits, decide_eq_false_iff_not]; clear hk0_init hsvA_eq hvalid; omega) rfl ?_
  d_env
  -- Blk4: check !(mant < minus)
  refine dragonWp_step (blkId := 4) rfl rfl ?_
  d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ult, decide_eq_false_iff_not]; clear hk0_init hsvA_eq hvalid; omega) rfl ?_
  d_env
  -- Blk5: check !(bufLen ≤ 16)
  refine dragonWp_step (blkId := 5) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbufLen64,
          Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]; clear hk0_init hsvA_eq hvalid; omega) rfl ?_
  d_env
  rw [BitVec.zero_or]
  refine dragonWp_conseq ?_
    (dragon_blk6_to_11_ok hbase_bnd hsret_bnd hbuf_bnd hdec_bnd hmant_ne hminus_ne hplus_ne
      hbufLen64 hexp_lo hexp_hi hk0_lo hk0_hi hsvA_lt hsmlA_lt hsmhA_lt hscA_lt hk0_neg_lt
      hk0_init hsvA_eq hvalid)
  dsimp only [R0_rest]; unfold ptsToU64; sep_perm

end VerifiedLibraries.RustStd

end
