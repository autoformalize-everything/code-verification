/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.CryptoGames.RealParams
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhCorrectModel
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
public import BugInjection.Proofs.Computational.Tier1a.CryptoFast
public import BugInjection.Proofs.Computational.Tier1a.KyberFacts
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Fast Certified `PEParams` & `modelPrims` Evaluator (`FastPEParams`)

Pure `Symbolic`-free forced-`Nat` evaluators for SHA-256, SHA-512, and Ed25519
combined into `fastPEParams = realPEParams` and
`fastModelPrims X fastPEParams = modelPrims X realPEParams`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.FastPEParams

open BugInjection.Proofs.Computational.Tier1a.CryptoFast (
  fpInvFast modPowLoopFast x25519PubFast x25519PubFast_eq x25519RefFast x25519RefFast_eq
)
open CryptoGames.HMAC (ShaState)
open CryptoGames.SHA512
open CryptoVerification.E2E (
  PEParams PqxdhPrims Sha512State UnreachedPqxdhPrimitives blockLevelPrims modelPrims u8Vec
)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open CryptoVerification.SignalSession (realCrypto realPEParams realPqxdhPrims)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressBlock_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (
  sha256CompressState_eq_spqrSha256Compress
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  add64Fast add64Fast_eq and64Fast and64Fast_eq forceListBV64 forceListBV64_eq
  not64Fast not64Fast_eq rotr64Fast rotr64Fast_eq shr64Fast shr64Fast_eq
  withForcedBV64 withForcedBV64_eq withForcedNat withForcedNat_eq xor64Fast xor64Fast_eq
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts (
  kyberDecapsHybrid kyberDecapsHybrid_eq kyberEncapsHybrid kyberEncapsHybrid_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open VerifiedLibraries.Common

/-! ## 1. CPS-`Nat` Forced SHA-256 Compression -/

def rotr32N (a p q : Nat) : Nat :=
  Nat.add (Nat.div a p) (Nat.mul (Nat.mod a p) q)

def s256SmallS0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 128 33554432) (rotr32N x 262144 16384)) (Nat.shiftRight x 3)

def s256SmallS1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 131072 32768) (rotr32N x 524288 8192)) (Nat.shiftRight x 10)

def s256BigS0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 4 1073741824) (rotr32N x 8192 524288)) (rotr32N x 4194304 1024)

def s256BigS1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (rotr32N x 64 67108864) (rotr32N x 2048 2097152)) (rotr32N x 33554432 128)

def s256ChN (x y z : Nat) : Nat :=
  Nat.xor (Nat.land x y) (Nat.land (Nat.sub 4294967295 x) z)

def s256MajN (x y z : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)

def sha256KNats : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def parseW16Loop : Nat → List (BitVec 8) → List Nat → Option (List Nat)
  | 0, [], acc => some acc
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
    withForcedNat
      (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul b0.toNat 256)
        b1.toNat) 256) b2.toNat) 256) b3.toNat)
      fun w => parseW16Loop n rest (w :: acc)
  | _, _, _ => none

def sha256SchedLoop : Nat → List Nat → List Nat
  | 0, ws => ws
  | n + 1, ws@(_ :: w2 :: _ :: _ :: _ :: _ :: w7 :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: w15 :: w16 :: _) =>
    withForcedNat
      (Nat.mod (Nat.add (Nat.add (Nat.add w16 (s256SmallS0N w15)) w7) (s256SmallS1N w2)) 4294967296)
      fun wn => sha256SchedLoop n (wn :: ws)
  | _ + 1, ws => ws

def sha256RoundsN {α : Type} :
    List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) → α
  | [], _, a, b, c, d, e, f, g, h, cont => cont a b c d e f g h
  | _, [], a, b, c, d, e, f, g, h, cont => cont a b c d e f g h
  | k :: ks, w :: ws, a, b, c, d, e, f, g, h, cont =>
    withForcedNat
      (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add h (s256BigS1N e)) (s256ChN e f g)) k) w)
        4294967296) fun t1 =>
    let t2 := Nat.mod (Nat.add (s256BigS0N a) (s256MajN a b c)) 4294967296
    withForcedNat (Nat.mod (Nat.add t1 t2) 4294967296) fun a' =>
    withForcedNat (Nat.mod (Nat.add d t1) 4294967296) fun e' =>
    sha256RoundsN ks ws a' a b c e' e f g cont

def sha256CompressBlockFast (st : List (BitVec 32)) (block : List (BitVec 8)) :
    List (BitVec 32) :=
  match st with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    match parseW16Loop 16 block [] with
    | some ws16Rev =>
      withForcedNat b0.toNat fun h0 => withForcedNat b1.toNat fun h1 =>
      withForcedNat b2.toNat fun h2 => withForcedNat b3.toNat fun h3 =>
      withForcedNat b4.toNat fun h4 => withForcedNat b5.toNat fun h5 =>
      withForcedNat b6.toNat fun h6 => withForcedNat b7.toNat fun h7 =>
      sha256RoundsN sha256KNats (sha256SchedLoop 48 ws16Rev).reverse
        h0 h1 h2 h3 h4 h5 h6 h7 fun a b c d e f g h =>
      withForcedNat (Nat.mod (Nat.add h0 a) 4294967296) fun r0 =>
      withForcedNat (Nat.mod (Nat.add h1 b) 4294967296) fun r1 =>
      withForcedNat (Nat.mod (Nat.add h2 c) 4294967296) fun r2 =>
      withForcedNat (Nat.mod (Nat.add h3 d) 4294967296) fun r3 =>
      withForcedNat (Nat.mod (Nat.add h4 e) 4294967296) fun r4 =>
      withForcedNat (Nat.mod (Nat.add h5 f) 4294967296) fun r5 =>
      withForcedNat (Nat.mod (Nat.add h6 g) 4294967296) fun r6 =>
      withForcedNat (Nat.mod (Nat.add h7 h) 4294967296) fun r7 =>
      [BitVec.ofNat 32 r0, BitVec.ofNat 32 r1, BitVec.ofNat 32 r2, BitVec.ofNat 32 r3,
       BitVec.ofNat 32 r4, BitVec.ofNat 32 r5, BitVec.ofNat 32 r6, BitVec.ofNat 32 r7]
    | none => sha256CompressBlock st block
  | _ => sha256CompressBlock st block

private theorem bv_or_eq_add_of_disj {w : Nat} (a b : Nat)
    (hdisj : a &&& b = 0) (hlt : a + b < 2 ^ w) : a + b = a ||| b := by
  have ha : a < 2 ^ w := by omega
  have hb : b < 2 ^ w := by omega
  have hand : (BitVec.ofNat w a &&& BitVec.ofNat w b) = 0#w := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hdisj]
    rfl
  simpa [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt] using
    congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hand)

private theorem rotr32N_eq (x : BitVec 32) (s : Nat) (hs : 0 < s ∧ s < 32) :
    rotr32N x.toNat (2 ^ s) (2 ^ (32 - s)) = (x.rotateRight s).toNat := by
  change x.toNat / 2 ^ s + x.toNat % 2 ^ s * 2 ^ (32 - s) = (x.rotateRight s).toNat
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt hs.2, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs.2)]
  have h1 : x.toNat / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hpow]; exact x.isLt
  have hlt : x.toNat / 2 ^ s + x.toNat % 2 ^ s * 2 ^ (32 - s) < 2 ^ 32 := by
    have h2 := Nat.le_sub_one_of_lt (Nat.mod_lt x.toNat (Nat.two_pow_pos s))
    calc x.toNat / 2 ^ s + x.toNat % 2 ^ s * 2 ^ (32 - s)
      _ < 2 ^ (32 - s) + (2 ^ s - 1) * 2 ^ (32 - s) :=
        Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      _ = (1 + (2 ^ s - 1)) * 2 ^ (32 - s) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ 32 := by rw [Nat.add_sub_cancel' (Nat.two_pow_pos s), ← hpow]
  have hm2 : (x.toNat * 2 ^ (32 - s)) % 2 ^ 32 = x.toNat % 2 ^ s * 2 ^ (32 - s) := by
    conv_lhs =>
      rw [(Nat.div_add_mod x.toNat (2 ^ s)).symm, Nat.add_mul, Nat.mul_right_comm (2 ^ s), ← hpow,
        Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
  rw [hm2]
  refine bv_or_eq_add_of_disj (w := 32) _ _ ?_ hlt
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 32 - s
  · rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le_of_lt hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))),
      Bool.false_and]

private theorem s256Xor3_eq {a b c : Nat} {u v w : BitVec 32}
    (ha : a = u.toNat) (hb : b = v.toNat) (hc : c = w.toNat) :
    Nat.xor (Nat.xor a b) c = (u ^^^ v ^^^ w).toNat := by
  change (a ^^^ b) ^^^ c = _; rw [ha, hb, hc, ← BitVec.toNat_xor, ← BitVec.toNat_xor]

private theorem s256SmallS0N_eq (x : BitVec 32) : s256SmallS0N x.toNat = (sha256SmallSigma0 x).toNat :=
  s256Xor3_eq (rotr32N_eq x 7 (by decide)) (rotr32N_eq x 18 (by decide)) (BitVec.toNat_ushiftRight x 3).symm

private theorem s256SmallS1N_eq (x : BitVec 32) : s256SmallS1N x.toNat = (sha256SmallSigma1 x).toNat :=
  s256Xor3_eq (rotr32N_eq x 17 (by decide)) (rotr32N_eq x 19 (by decide)) (BitVec.toNat_ushiftRight x 10).symm

private theorem s256BigS0N_eq (x : BitVec 32) : s256BigS0N x.toNat = (sha256BigSigma0 x).toNat :=
  s256Xor3_eq (rotr32N_eq x 2 (by decide)) (rotr32N_eq x 13 (by decide)) (rotr32N_eq x 22 (by decide))

private theorem s256BigS1N_eq (x : BitVec 32) : s256BigS1N x.toNat = (sha256BigSigma1 x).toNat :=
  s256Xor3_eq (rotr32N_eq x 6 (by decide)) (rotr32N_eq x 11 (by decide)) (rotr32N_eq x 25 (by decide))

private theorem s256ChN_eq (x y z : BitVec 32) :
    s256ChN x.toNat y.toNat z.toNat = (sha256Ch x y z).toNat := by
  have hnot : 4294967295 - x.toNat = (~~~x).toNat := by
    have ht := congrArg BitVec.toNat (show BitVec.ofNat 32 (4294967295 - x.toNat) = ~~~x by bv_omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  unfold s256ChN sha256Ch
  change (x.toNat &&& y.toNat) ^^^ ((4294967295 - x.toNat) &&& z.toNat) = _
  rw [hnot, ← BitVec.toNat_and, ← BitVec.toNat_and, ← BitVec.toNat_xor]

private theorem s256MajN_eq (x y z : BitVec 32) :
    s256MajN x.toNat y.toNat z.toNat = (sha256Maj x y z).toNat :=
  s256Xor3_eq (BitVec.toNat_and x y).symm (BitVec.toNat_and x z).symm (BitVec.toNat_and y z).symm

private theorem foldl_be_toNat {w : Nat} (hw : 8 ≤ w) :
    ∀ (bs : List (BitVec 8)) (acc : BitVec w),
      8 * bs.length ≤ w → acc.toNat < 2 ^ (w - 8 * bs.length) →
      (bs.foldl (fun (a : BitVec w) (b : BitVec 8) => a <<< 8 ||| b.zeroExtend w) acc).toNat =
        bs.foldl (fun a b => a * 256 + b.toNat) acc.toNat
  | [], _, _, _ => rfl
  | b :: rest, acc, hlen, hacc => by
    simp only [List.length_cons] at hlen hacc
    have hpow : 2 ^ w = 2 ^ (w - 8) * 256 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hw]
    have ha1 : acc.toNat < 2 ^ (w - 8) :=
      Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
    have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by rw [hpow]; exact Nat.mul_lt_mul_of_pos_right ha1 (by decide))
    have hze : (b.zeroExtend w).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hw))
    have hstep : (acc <<< 8 ||| b.zeroExtend w).toNat = acc.toNat * 256 + b.toNat := by
      rw [BitVec.toNat_or, hsh, hze]
      refine (bv_or_eq_add_of_disj (w := w) _ _ ?_ (by
        have hb := b.isLt; rw [hpow]
        have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt ha1); omega)).symm
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 8
      · rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [Nat.not_le_of_lt hi]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt
          (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
    rw [List.foldl_cons, List.foldl_cons, foldl_be_toNat hw rest _ (by omega) (by
      rw [hstep]; have hb := b.isLt
      have hp : 2 ^ (w - 8 * rest.length) = 2 ^ (w - 8 * (rest.length + 1)) * 256 := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
      rw [hp]; have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hacc); omega), hstep]

private theorem parseW16Loop_spec :
    ∀ (n : Nat) (bs : List (BitVec 8)) (acc res : List Nat),
      parseW16Loop n bs acc = some res →
      res =
        (((List.range n).map fun i =>
            beU32OfBytes ((bs.drop (4 * i)).take 4)).map BitVec.toNat).reverse ++ acc
  | 0, [], acc, res, h => by simp only [parseW16Loop, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, _, _, h => by cases h
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc, res, h => by
    unfold parseW16Loop at h; rw [withForcedNat_eq] at h
    rw [parseW16Loop_spec n rest _ res h]
    have hw : Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul b0.toNat 256)
        b1.toNat) 256) b2.toNat) 256) b3.toNat = (beU32OfBytes [b0, b1, b2, b3]).toNat := by
      rw [beU32OfBytes, foldl_be_toNat (by decide) [b0, b1, b2, b3] 0#32 (by simp) (by simp)]
      simp [List.foldl]
    rw [hw, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    change _ = _ ++ (beU32OfBytes [b0, b1, b2, b3]).toNat :: acc; congr 2
  | _ + 1, [], _, _, h | _ + 1, [_], _, _, h | _ + 1, [_, _], _, _, h | _ + 1, [_, _, _], _, _, h =>
    by cases h

private theorem sha256SchedLoop_spec :
    ∀ (m k : Nat) (ws : List (BitVec 32)), ws.length = 16 + k →
      sha256SchedLoop m (ws.map BitVec.toNat).reverse =
        (((List.range' k m).foldl (fun acc i =>
          acc ++ [acc.getD i 0#32 + sha256SmallSigma0 (acc.getD (i + 1) 0#32) +
            acc.getD (i + 9) 0#32 + sha256SmallSigma1 (acc.getD (i + 14) 0#32)])
          ws).map BitVec.toNat).reverse
  | 0, _, _, _ => rfl
  | m + 1, k, ws, hlen => by
    have hdl : (ws.drop k).length = 16 := by simp [hlen]
    rcases hdrop : ws.drop k with
      _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
      _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _ | ⟨u15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hdrop] at hdl)
    have hsplit : ws = ws.take k ++
        [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15] := by
      rw [← hdrop, List.take_append_drop]
    have hget : ∀ j (u : BitVec 32),
        ([u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15].getD j 0#32) = u →
        ws.getD (k + j) 0#32 = u := fun j u hu => by
      conv_lhs => rw [hsplit]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [hlen]),
        show (ws.take k).length = k by simp [hlen], Nat.add_sub_cancel_left]
      simpa only [List.getD_eq_getElem?_getD] using hu
    have hrev : (ws.map BitVec.toNat).reverse =
        u15.toNat :: u14.toNat :: u13.toNat :: u12.toNat :: u11.toNat :: u10.toNat ::
        u9.toNat :: u8.toNat :: u7.toNat :: u6.toNat :: u5.toNat :: u4.toNat ::
        u3.toNat :: u2.toNat :: u1.toNat :: u0.toNat :: ((ws.take k).map BitVec.toNat).reverse := by
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.reverse_append]
    let next : BitVec 32 := u0 + sha256SmallSigma0 u1 + u9 + sha256SmallSigma1 u14
    have hnext : Nat.mod (Nat.add (Nat.add (Nat.add u0.toNat (s256SmallS0N u1.toNat))
        u9.toNat) (s256SmallS1N u14.toNat)) 4294967296 = next.toNat := by
      rw [s256SmallS0N_eq, s256SmallS1N_eq]
      change ((u0.toNat + (sha256SmallSigma0 u1).toNat + u9.toNat +
        (sha256SmallSigma1 u14).toNat) % 2 ^ 32) = next.toNat
      simp only [next, BitVec.toNat_add, Nat.mod_add_mod]
    have hstep : sha256SchedLoop (m + 1) (ws.map BitVec.toNat).reverse =
        sha256SchedLoop m (((ws ++ [next]).map BitVec.toNat).reverse) := by
      conv_lhs => rw [hrev]; unfold sha256SchedLoop
      rw [withForcedNat_eq, hnext, ← hrev]; simp [List.map_append, List.reverse_append]
    rw [hstep, sha256SchedLoop_spec m (k + 1) (ws ++ [next]) (by simp [hlen]; omega)]
    simp only [List.range'_succ, List.foldl_cons,
      show ws.getD k 0#32 = u0 by simpa using hget 0 u0 rfl,
      hget 1 u1 rfl, hget 9 u9 rfl, hget 14 u14 rfl, next]

private theorem sha256RoundsN_spec :
    ∀ (m i : Nat) (ks ws : List (BitVec 32)) (a b c d e f g h : BitVec 32)
      {α : Type} (cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α),
      ks.length = i + m → ws.length = i + m →
      sha256RoundsN ((ks.drop i).map BitVec.toNat) ((ws.drop i).map BitVec.toNat)
        a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat cont =
      match (List.range' i m).foldl (fun cur j =>
          sha256Round cur (ks.getD j 0#32) (ws.getD j 0#32)) [a, b, c, d, e, f, g, h] with
      | [a', b', c', d', e', f', g', h'] =>
        cont a'.toNat b'.toNat c'.toNat d'.toNat e'.toNat f'.toNat g'.toNat h'.toNat
      | _ => cont 0 0 0 0 0 0 0 0
  | 0, i, ks, ws, _, _, _, _, _, _, _, _, _, _, hk, hw => by
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]; rfl
  | m + 1, i, ks, ws, a, b, c, d, e, f, g, h, _, cont, hk, hw => by
    have hik : i < ks.length := by omega
    have hiw : i < ws.length := by omega
    rw [List.drop_eq_getElem_cons hik, List.drop_eq_getElem_cons hiw, List.map_cons, List.map_cons]
    unfold sha256RoundsN; rw [withForcedNat_eq, withForcedNat_eq, withForcedNat_eq]
    let t1 : BitVec 32 := h + sha256BigSigma1 e + sha256Ch e f g + ks[i] + ws[i]
    let t2 : BitVec 32 := sha256BigSigma0 a + sha256Maj a b c
    let a' : BitVec 32 := t1 + t2
    let e' : BitVec 32 := d + t1
    have ht1 : Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add h.toNat (s256BigS1N e.toNat))
        (s256ChN e.toNat f.toNat g.toNat)) ks[i].toNat) ws[i].toNat) 4294967296 = t1.toNat := by
      rw [s256BigS1N_eq, s256ChN_eq]
      change ((h.toNat + (sha256BigSigma1 e).toNat + (sha256Ch e f g).toNat +
        ks[i].toNat + ws[i].toNat) % 2 ^ 32) = t1.toNat
      simp only [t1, BitVec.toNat_add, Nat.mod_add_mod]
    have ht2 : Nat.mod (Nat.add (s256BigS0N a.toNat) (s256MajN a.toNat b.toNat c.toNat))
        4294967296 = t2.toNat := by
      rw [s256BigS0N_eq, s256MajN_eq]
      change (((sha256BigSigma0 a).toNat + (sha256Maj a b c).toNat) % 2 ^ 32) = t2.toNat
      simp only [t2, BitVec.toNat_add]
    rw [ht1, ht2,
      show Nat.mod (Nat.add t1.toNat t2.toNat) 4294967296 = a'.toNat by simp only [a', BitVec.toNat_add]; rfl,
      show Nat.mod (Nat.add d.toNat t1.toNat) 4294967296 = e'.toNat by simp only [e', BitVec.toNat_add]; rfl,
      sha256RoundsN_spec m (i + 1) ks ws a' a b c e' e f g cont (by omega) (by omega)]
    simp only [List.range'_succ, List.foldl_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hik, List.getElem?_eq_getElem hiw, Option.getD_some]
    rfl

private theorem sha256CompressBlockFast_eq (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256CompressBlockFast st block = sha256CompressBlock st block := by
  unfold sha256CompressBlockFast; split
  · next b0 b1 b2 b3 b4 b5 b6 b7 =>
    cases hp : parseW16Loop 16 block [] with
    | none => rfl
    | some ws16Rev =>
      simp only [withForcedNat_eq]
      let w16 := (List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)
      have hw16Len : w16.length = 16 := by simp [w16]
      have hsched : (sha256SchedLoop 48 ws16Rev).reverse = (sha256Schedule w16).map BitVec.toNat := by
        rw [show ws16Rev = (w16.map BitVec.toNat).reverse by
              simpa [w16] using parseW16Loop_spec 16 block [] ws16Rev hp,
          sha256SchedLoop_spec 48 0 w16 hw16Len, List.reverse_reverse]; rfl
      have hwsLen : (sha256Schedule w16).length = 64 := by
        unfold sha256Schedule
        have hfold : ∀ (l : List Nat) (acc : List (BitVec 32)),
            (l.foldl (fun ws i =>
              ws ++ [ws.getD i 0#32 + sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
                ws.getD (i + 9) 0#32 + sha256SmallSigma1 (ws.getD (i + 14) 0#32)]) acc).length =
              acc.length + l.length := fun l => by
          induction l with | nil => intro _; simp | cons _ _ ih => intro _; rw [List.foldl_cons, ih]; simp; omega
        rw [hfold, List.length_take, hw16Len]; decide
      rw [hsched, show sha256KNats = sha256K.map BitVec.toNat by decide]
      let addM := fun x y => BitVec.ofNat 32 (Nat.mod (Nat.add x y) 4294967296)
      have haddM : ∀ x y : BitVec 32, addM x.toNat y.toNat = x + y := fun x y => by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.ofNat 32 ((x.toNat + y.toNat) % 2 ^ 32)).toNat = (x + y).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_add]
      let mkOut := fun a b c d e f g h =>
        [addM b0.toNat a, addM b1.toNat b, addM b2.toNat c, addM b3.toNat d,
         addM b4.toNat e, addM b5.toNat f, addM b6.toNat g, addM b7.toNat h]
      have hrounds := sha256RoundsN_spec 64 0 sha256K (sha256Schedule w16)
        b0 b1 b2 b3 b4 b5 b6 b7 mkOut (by decide) hwsLen
      simp only [List.drop_zero] at hrounds; rw [hrounds]
      have hfl : ∀ (js : List Nat) (s : List (BitVec 32)), s.length = 8 →
          (js.foldl (fun cur j => sha256Round cur (sha256K.getD j 0#32)
            ((sha256Schedule w16).getD j 0#32)) s).length = 8 := fun js => by
        induction js with | nil => exact fun _ h => h | cons _ _ ih => exact fun _ _ => ih _ rfl
      let final := (List.range 64).foldl (fun cur j =>
        sha256Round cur (sha256K.getD j 0#32) ((sha256Schedule w16).getD j 0#32))
        [b0, b1, b2, b3, b4, b5, b6, b7]
      have h8 : final.length = 8 := hfl (List.range 64) [b0, b1, b2, b3, b4, b5, b6, b7] rfl
      unfold sha256CompressBlock
      rw [show List.range' 0 64 = List.range 64 from rfl]
      change (match final with
          | [a', b', c', d', e', f', g', h'] =>
            mkOut a'.toNat b'.toNat c'.toNat d'.toNat e'.toNat f'.toNat g'.toNat h'.toNat
          | _ => mkOut 0 0 0 0 0 0 0 0) =
        (List.range 8).map fun i =>
          [b0, b1, b2, b3, b4, b5, b6, b7].getD i 0#32 + final.getD i 0#32
      generalize final = fin at h8 ⊢
      rcases fin with
        _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at h8)
      simp only [mkOut, haddM]; rfl
  · rfl

def sha256CompressFast (st : ShaState) (block : List (BitVec 8)) : ShaState :=
  ⟨sha256CompressBlockFast st.toList block,
    by rw [sha256CompressBlockFast_eq]; exact sha256CompressBlock_length _ _⟩

theorem sha256CompressFast_eq : sha256CompressFast = sha256Compress := by
  rw [← sha256CompressState_eq_spqrSha256Compress]
  exact funext fun st => funext fun block => List.Vector.eq _ _ (sha256CompressBlockFast_eq st.toList block)

/-! ## 2. Forced-`BitVec 64` SHA-512 Compression -/

def beU64Fast (bs : List (BitVec 8)) : BitVec 64 :=
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    withForcedNat
      (((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) *
          256 + b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat)
      (BitVec.ofNat 64)
  | _ => beU64OfBytes bs

def sha512ScheduleFast (w16 : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 64).foldl (fun ws i =>
    let x1 := ws.getD (i + 1) 0#64
    let s0 := xor64Fast (xor64Fast (rotr64Fast x1 1) (rotr64Fast x1 8)) (shr64Fast x1 7)
    let x14 := ws.getD (i + 14) 0#64
    let s1 := xor64Fast (xor64Fast (rotr64Fast x14 19) (rotr64Fast x14 61)) (shr64Fast x14 6)
    withForcedBV64
      (add64Fast (add64Fast (add64Fast (ws.getD i 0#64) s0) (ws.getD (i + 9) 0#64)) s1)
      fun next => ws ++ [next])
    (forceListBV64 (w16.take 16) id)

def sha512RoundFast (st : List (BitVec 64)) (k w : BitVec 64) : List (BitVec 64) :=
  let a := st.getD 0 0#64; let b := st.getD 1 0#64
  let c := st.getD 2 0#64; let d := st.getD 3 0#64
  let e := st.getD 4 0#64; let f := st.getD 5 0#64
  let g := st.getD 6 0#64; let h := st.getD 7 0#64
  let b1 := xor64Fast (xor64Fast (rotr64Fast e 14) (rotr64Fast e 18)) (rotr64Fast e 41)
  let ch := xor64Fast (and64Fast e f) (and64Fast (not64Fast e) g)
  withForcedBV64 (add64Fast (add64Fast (add64Fast (add64Fast h b1) ch) k) w) fun t1 =>
  let b0 := xor64Fast (xor64Fast (rotr64Fast a 28) (rotr64Fast a 34)) (rotr64Fast a 39)
  let maj := xor64Fast (xor64Fast (and64Fast a b) (and64Fast a c)) (and64Fast b c)
  let t2 := add64Fast b0 maj
  withForcedBV64 (add64Fast t1 t2) fun a' =>
  withForcedBV64 (add64Fast d t1) fun e' => [a', a, b, c, e', e, f, g]

def sha512CompressBlockFast (st : List (BitVec 64)) (block : List (BitVec 8)) :
    List (BitVec 64) :=
  forceListBV64 st fun st0 =>
  forceListBV64
    (sha512ScheduleFast ((List.range 16).map fun i => beU64Fast ((block.drop (8 * i)).take 8)))
    fun ws =>
  forceListBV64
    ((List.range 80).foldl (fun cur i =>
      sha512RoundFast cur (withForcedBV64 (sha512K.getD i 0#64) id) (ws.getD i 0#64)) st0)
    fun final =>
  forceListBV64 ((List.range 8).map fun i => add64Fast (st0.getD i 0#64) (final.getD i 0#64)) id

private theorem sha512CompressBlockFast_eq (st : List (BitVec 64)) (block : List (BitVec 8)) :
    sha512CompressBlockFast st block = sha512CompressBlock st block := by
  have hbe : ∀ bs, beU64Fast bs = beU64OfBytes bs := fun bs => by
    unfold beU64Fast; split
    · next b0 b1 b2 b3 b4 b5 b6 b7 =>
      rw [withForcedNat_eq]; apply BitVec.eq_of_toNat_eq
      rw [beU64OfBytes, foldl_be_toNat (by decide) [b0, b1, b2, b3, b4, b5, b6, b7] 0#64
        (by simp) (by simp), BitVec.toNat_ofNat]
      have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
      have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
      simp only [List.foldl, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rfl
  have hsched : ∀ w16, sha512ScheduleFast w16 = sha512Schedule w16 := fun w16 => by
    unfold sha512ScheduleFast sha512Schedule sha512SmallSigma0 sha512SmallSigma1
    simp only [withForcedBV64_eq, forceListBV64_eq, id_eq, add64Fast_eq, xor64Fast_eq,
      shr64Fast_eq, rotr64Fast_eq _ 1 (by decide), rotr64Fast_eq _ 8 (by decide),
      rotr64Fast_eq _ 19 (by decide), rotr64Fast_eq _ 61 (by decide)]
  have hround : sha512RoundFast = sha512Round := by
    funext cur k w
    unfold sha512RoundFast sha512Round sha512BigSigma0 sha512BigSigma1 sha512Ch sha512Maj
    simp only [withForcedBV64_eq, add64Fast_eq, xor64Fast_eq, and64Fast_eq, not64Fast_eq,
      rotr64Fast_eq _ 28 (by decide), rotr64Fast_eq _ 34 (by decide),
      rotr64Fast_eq _ 39 (by decide), rotr64Fast_eq _ 14 (by decide),
      rotr64Fast_eq _ 18 (by decide), rotr64Fast_eq _ 41 (by decide)]
  unfold sha512CompressBlockFast sha512CompressBlock
  simp only [withForcedBV64_eq, forceListBV64_eq, id_eq, add64Fast_eq, hbe, hsched, hround]

def sha512CompressFast (st : Sha512State) (block : List (BitVec 8)) : Sha512State :=
  ⟨sha512CompressBlockFast st.toList block, by simp [sha512CompressBlockFast, forceListBV64_eq]⟩

theorem sha512CompressFast_eq : sha512CompressFast = sha512CompressState :=
  funext fun st => funext fun block => List.Vector.eq _ _ (sha512CompressBlockFast_eq st.toList block)

/-! ## 3. Forced-`Nat` Ed25519 Arithmetic & `fastModelPrims` -/

private theorem modPowLoopFast_eq_ref :
    ∀ (fuel base exp m acc : Nat),
      modPowLoopFast fuel base exp m acc = modPowLoop fuel base exp m acc
  | 0, _, _, _, _ => rfl
  | fuel + 1, base, exp, m, acc => by
    simp only [modPowLoopFast, modPowLoop]
    split
    · rfl
    · simp only [CryptoFast.withForcedNat_eq, modPowLoopFast_eq_ref fuel]

def fpPowFast (a e : Nat) : Nat := modPowLoopFast 256 (a % p25519) e p25519 1

def recoverXEvenFast (y : Nat) : Option Nat :=
  withForcedNat (fpSq y) fun y2 => withForcedNat (fpSub y2 1) fun u =>
  withForcedNat (fpAdd (fpMul edD y2) 1) fun v => withForcedNat (fpMul (fpSq v) v) fun v3 =>
  withForcedNat (fpMul (fpSq v3) v) fun v7 =>
  withForcedNat (fpMul (fpMul u v3) (fpPowFast (fpMul u v7) ((p25519 - 5) / 8))) fun r0 =>
  withForcedNat (fpMul v (fpSq r0)) fun check =>
  if check == u then some (if r0 % 2 == 1 then fpNeg r0 else r0)
  else if check == fpNeg u then
    withForcedNat (fpMul r0 sqrtM1) fun r1 => some (if r1 % 2 == 1 then fpNeg r1 else r1)
  else none

def montLiftEdFast (uBytes : List (BitVec 8)) (sign : BitVec 8) : Option EdPoint :=
  withForcedNat ((leBytesToNat (uBytes.take 32) % (2 ^ 255)) % p25519) fun u =>
  if u == p25519 - 1 then none
  else
    withForcedNat (fpMul (fpSub u 1) (fpInvFast (fpAdd u 1))) fun y =>
    (recoverXEvenFast y).map fun xEven =>
      ⟨if (sign &&& 1#8) == 1#8 then fpNeg xEven else xEven, y⟩

def edExtAddFast (P Q : EdExtPoint) : EdExtPoint :=
  withForcedNat (fpMul (fpSub P.Y P.X) (fpSub Q.Y Q.X)) fun A =>
  withForcedNat (fpMul (fpAdd P.Y P.X) (fpAdd Q.Y Q.X)) fun B =>
  withForcedNat (fpMul P.T (fpMul edD2 Q.T)) fun C =>
  withForcedNat (fpMul P.Z (fpAdd Q.Z Q.Z)) fun D =>
  withForcedNat (fpSub B A) fun E => withForcedNat (fpSub D C) fun F =>
  withForcedNat (fpAdd D C) fun G => withForcedNat (fpAdd B A) fun H =>
  withForcedNat (fpMul E F) fun X => withForcedNat (fpMul G H) fun Y =>
  withForcedNat (fpMul F G) fun Z => withForcedNat (fpMul E H) fun T => ⟨X, Y, Z, T⟩

def edExtSmulLoopFast : Nat → Nat → EdExtPoint → EdExtPoint → EdExtPoint
  | 0, _, _, acc => acc
  | fuel + 1, n, P, acc =>
    if n == 0 then acc
    else
      let acc' := if n % 2 == 1 then edExtAddFast acc P else acc
      withForcedNat (n / 2) fun n' => edExtSmulLoopFast fuel n' (edExtAddFast P P) acc'

private theorem edExtSmulLoopFast_eq :
    ∀ (fuel n : Nat) (P acc : EdExtPoint),
      edExtSmulLoopFast fuel n P acc = edExtSmulLoop fuel n P acc
  | 0, _, _, _ => rfl
  | fuel + 1, n, P, acc => by
    simp only [edExtSmulLoopFast, edExtSmulLoop]
    split
    · rfl
    · simp only [withForcedNat_eq, edExtAddFast, edExtAdd, edExtSmulLoopFast_eq fuel]

def edSmulFast (n : Nat) (P : EdPoint) : EdPoint :=
  let ext := edExtSmulLoopFast 256 n (edExtOfAffine P) edExtZero
  withForcedNat (fpInvFast ext.Z) fun zInv =>
  withForcedNat (fpMul ext.X zInv) fun x => withForcedNat (fpMul ext.Y zInv) fun y => ⟨x, y⟩

def edAddFast (P Q : EdPoint) : EdPoint :=
  withForcedNat (fpMul P.x Q.y) fun x1y2 => withForcedNat (fpMul P.y Q.x) fun y1x2 =>
  withForcedNat (fpMul P.y Q.y) fun y1y2 => withForcedNat (fpMul P.x Q.x) fun x1x2 =>
  withForcedNat (fpMul edD (fpMul x1x2 y1y2)) fun dxxyy =>
  withForcedNat (fpMul (fpAdd x1y2 y1x2) (fpInvFast (fpAdd 1 dxxyy))) fun x3 =>
  withForcedNat (fpMul (fpAdd y1y2 x1x2) (fpInvFast (fpSub 1 dxxyy))) fun y3 => ⟨x3, y3⟩

private theorem toUTF8_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  have hloop : ∀ (data : Array UInt8) (i : Nat) (acc : List UInt8), i ≤ data.size →
      ByteArray.toList.loop ⟨data⟩ i acc = acc.reverse ++ data.toList.drop i := fun data i => by
    induction hrem : data.size - i generalizing i with
    | zero =>
      intro acc hi; obtain rfl : i = data.size := by omega
      rw [ByteArray.toList.loop.eq_1]
      simp only [show ¬ (data.size < (⟨data⟩ : ByteArray).size) by change ¬ (data.size < data.size); omega,
        ↓reduceIte, List.drop_of_length_le (show data.toList.length ≤ data.size by simp), List.append_nil]
    | succ _ ih =>
      intro acc hi; have hlt : i < data.size := by omega
      rw [ByteArray.toList.loop.eq_1]; simp only [show i < (⟨data⟩ : ByteArray).size from hlt, ↓reduceIte]
      rw [ih (i + 1) (by omega) _ (by omega), List.reverse_cons, List.append_assoc, List.singleton_append]
      have hget : (⟨data⟩ : ByteArray).get! i = data.toList[i]'(by simpa using hlt) := by
        change data[i]! = data.toList[i]'(by simpa using hlt); simp [getElem!_pos data i hlt]
      rw [hget, ← List.drop_eq_getElem_cons (by simpa using hlt)]
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have hba : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by ext1; exact List.data_toByteArray
  rw [hba, ByteArray.toList.eq_1, hloop _ 0 [] (Nat.zero_le _)]; simp

def asciiU8 (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

def fastModelPrims (X : UnreachedPqxdhPrimitives) (W : PEParams) : SignalPqxdh.Primitives :=
  let B : SignalPqxdh.Primitives :=
    { blockLevelPrims X W with
      montToEd := fun u s => montLiftEdFast (u8Vec 32 u).toList s.toBitVec
      isTorsionFree := fun P => edSmulFast edOrderL P == edZero
      doubleScalarMulBasepoint := fun h A s =>
        edAddFast (edSmulFast (leBytesToNat (u8Vec 32 h).toList) A)
          (edSmulFast (leBytesToNat (u8Vec 32 s).toList) edBasepoint) }
  let B1 : SignalPqxdh.Primitives := { B with sha512 := SignalPqxdh.sha512Ref B }
  { B1 with
    sigVerify := SignalPqxdh.xeddsaVerifyRef B1
    isCanonical := SignalPqxdh.isCanonicalRef B1
    hkdfDerive96 := fun secrets =>
      SignalPqxdh.hkdfExpand96Ref B1 (SignalPqxdh.hkdfExtractRef B1 none secrets)
        (asciiU8 "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024")
    rootCreateChain := fun rk dh =>
      let prk := SignalPqxdh.hkdfExtractRef B1 (some rk) dh
      let info := asciiU8 "WhisperRatchet"
      let t1 := SignalPqxdh.hmacSha256Ref B1 prk (info ++ [0x01])
      (t1, SignalPqxdh.hmacSha256Ref B1 prk (t1 ++ info ++ [0x02]))
    chainKdfSeed := SignalPqxdh.chainKdfSeedRef B1
    chainKdfNext := SignalPqxdh.chainKdfNextRef B1
    deriveMsgKeys := fun mkSeed spqrSalt? =>
      let prk := SignalPqxdh.hkdfExtractRef B1 spqrSalt? mkSeed
      let info := asciiU8 "WhisperMessageKeys"
      let t1 := SignalPqxdh.hmacSha256Ref B1 prk (info ++ [0x01])
      let t2 := SignalPqxdh.hmacSha256Ref B1 prk (t1 ++ info ++ [0x02])
      let t3 := SignalPqxdh.hmacSha256Ref B1 prk (t2 ++ info ++ [0x03])
      { cipherKey := t1, macKey := t2, iv := t3.take 16 }
    aeadEnc := SignalPqxdh.aes256CbcHmacEncRef B1
    aeadDec := SignalPqxdh.aes256CbcHmacDecRef B1 }

def partyAddrABytes : List (BitVec 8) := [
  0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
  0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8 ]

def partyAddrBBytes : List (BitVec 8) := [
  0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8,
  0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8 ]

def partyAddrsAB : Option (List (BitVec 8)) := some (partyAddrABytes ++ partyAddrBBytes)
def partyAddrsBA : Option (List (BitVec 8)) := some (partyAddrBBytes ++ partyAddrABytes)

private theorem serParty_eq :
    CryptoVerification.E2E.serializedPartyAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B = partyAddrsAB ∧
    CryptoVerification.E2E.serializedPartyAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A = partyAddrsBA := by
  constructor <;> (
    unfold CryptoVerification.E2E.serializedPartyAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
      CryptoVerification.LibsignalTripleRatchetRepr.utf8
    rw [toUTF8_eq_flatMap, toUTF8_eq_flatMap,
      CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
    decide +kernel)

def fastSendAddrs : CryptoGames.Party → Option (List (BitVec 8))
  | .A => partyAddrsAB
  | .B => partyAddrsBA

def fastExpectedAddrs : CryptoGames.Party → Option (List (BitVec 8))
  | .A => partyAddrsBA
  | .B => partyAddrsAB

theorem fastSendAddrs_eq (W : PEParams) (P : CryptoGames.Party) :
    fastSendAddrs P = (CryptoVerification.E2E.pqxdhSessionParams W).sendAddrs P := by
  cases P <;> simp only [fastSendAddrs, CryptoVerification.E2E.pqxdhSessionParams,
    serParty_eq.1, serParty_eq.2] <;> rfl

theorem fastExpectedAddrs_eq (W : PEParams) (P : CryptoGames.Party) :
    fastExpectedAddrs P = (CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs P := by
  cases P <;> simp only [fastExpectedAddrs, CryptoVerification.E2E.pqxdhSessionParams,
    serParty_eq.1, serParty_eq.2] <;> rfl

/-! ## 4. Certified `fastPEParams = realPEParams` -/

def fastCryptoFull : CryptoGames.LibsignalSession.Crypto where
  F := sha256CompressFast
  E := CryptoGames.AES256.aes256Enc
  D := CryptoGames.AES256.aes256Dec
  X := x25519RefFast
  pubKey := x25519PubFast

noncomputable def fastPEParams : PEParams :=
  ⟨fastCryptoFull, ⟨sha512CompressFast, kyberEncapsHybrid, kyberDecapsHybrid, mlkem768Hybrid⟩⟩

theorem fastPEParams_eq_realPEParams : fastPEParams = realPEParams := by
  unfold fastPEParams realPEParams fastCryptoFull realCrypto realPqxdhPrims
  rw [sha256CompressFast_eq, x25519RefFast_eq, x25519PubFast_eq,
    sha512CompressFast_eq, kyberEncapsHybrid_eq, kyberDecapsHybrid_eq, mlkem768Hybrid_eq]

theorem fastModelPrims_eq_real (X : UnreachedPqxdhPrimitives) :
    fastModelPrims X fastPEParams = modelPrims X realPEParams := by
  have hgen : ∀ (W : PEParams), fastModelPrims X W = modelPrims X W := fun W => by
    have hfppow : ∀ a e, fpPowFast a e = fpPow a e := fun a e =>
      modPowLoopFast_eq_ref 256 (a % p25519) e p25519 1
    have hfpinv : ∀ a, fpInvFast a = fpInv a := fun a =>
      modPowLoopFast_eq_ref 256 (a % p25519) (p25519 - 2) p25519 1
    have hm : ∀ u s, montLiftEdFast u s = SignalPqxdh.montLiftEd u s := fun _ _ => by
      unfold montLiftEdFast SignalPqxdh.montLiftEd recoverXEvenFast recoverXEven
      simp only [withForcedNat_eq, hfppow, hfpinv]
    have hs : ∀ n P, edSmulFast n P = edSmul n P := fun _ _ => by
      unfold edSmulFast edSmul edExtToAffine
      simp only [withForcedNat_eq, edExtSmulLoopFast_eq, hfpinv]
    have ha : ∀ P Q, edAddFast P Q = edAdd P Q := fun _ _ => by
      unfold edAddFast edAdd; simp only [withForcedNat_eq, hfpinv]
    have hi1 : asciiU8 "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024" = SignalPqxdh.INFO_PQXDH := by
      unfold asciiU8 SignalPqxdh.INFO_PQXDH; rw [toUTF8_eq_flatMap]; rfl
    have hi2 : asciiU8 "WhisperRatchet" = SignalPqxdh.INFO_RATCHET := by
      unfold asciiU8 SignalPqxdh.INFO_RATCHET; rw [toUTF8_eq_flatMap]; rfl
    have hi3 : asciiU8 "WhisperMessageKeys" = SignalPqxdh.INFO_MSG_KEYS := by
      unfold asciiU8 SignalPqxdh.INFO_MSG_KEYS; rw [toUTF8_eq_flatMap]; rfl
    have h1 : (fun u (s : UInt8) => montLiftEdFast (u8Vec 32 u).toList s.toBitVec) =
        (fun u (s : UInt8) => SignalPqxdh.montLiftEd (u8Vec 32 u).toList s.toBitVec) :=
      funext fun _ => funext fun _ => hm _ _
    have h2 : (fun P => edSmulFast edOrderL P == edZero) =
        (fun P => edSmul edOrderL P == edZero) := funext fun _ => by rw [hs]
    have h3 : (fun h A s => edAddFast (edSmulFast (leBytesToNat (u8Vec 32 h).toList) A)
          (edSmulFast (leBytesToNat (u8Vec 32 s).toList) edBasepoint)) =
        (fun h A s => edAdd (edSmul (leBytesToNat (u8Vec 32 h).toList) A)
          (edSmul (leBytesToNat (u8Vec 32 s).toList) edBasepoint)) :=
      funext fun _ => funext fun _ => funext fun _ => by rw [ha, hs, hs]
    unfold fastModelPrims modelPrims
    rw [h1, h2, h3, hi1, hi2, hi3]; rfl
  rw [fastPEParams_eq_realPEParams, hgen]

end BugInjection.Proofs.Computational.Tier1a.FastPEParams
