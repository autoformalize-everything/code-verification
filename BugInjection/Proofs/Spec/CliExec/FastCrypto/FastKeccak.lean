/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak

/-!
# Closure-Free Kernel Evaluators for FIPS 202 Keccak-f[1600], SHA-3, SHAKE, and `SampleNTT`

Replaces `CryptoGames.SHA3`'s `Array.ofFn` / `Array.getD` / `List.drop` sponge loops with a flat
25-`Nat` state (`Keccak25`), `forceNat`-driven WHNF sharing, unrolled 24-round `fastKeccakF1600`,
single-pass streaming byte absorption and squeezing, and direct 3-lane `SampleNTT` rejection
sampling (`fastSampleNttBounded`). Equivalence proofs live in `FastKeccakProof.lean` and
`FastShakeTerm.lean`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak

open CryptoGames.SHA3 (KeccakState)

/-! ## 1. WHNF Forcing Combinators -/

/-- Force a `Nat` to a WHNF numeral before sharing across multiple uses in the kernel. -/
@[expose, inline] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Tail-recursive accumulator helper for `forceListBV8`. -/
@[expose] def forceListBV8Aux {α : Type} :
    List (BitVec 8) → List (BitVec 8) → (List (BitVec 8) → α) → α
  | [], acc, k => k acc.reverse
  | b :: bs, acc, k =>
    forceNat b.toNat fun n => forceListBV8Aux bs (BitVec.ofNat 8 n :: acc) k

/-- Force every byte of a `List (BitVec 8)` to WHNF `BitVec.ofNat 8 <lit>` before sharing. -/
@[expose] def forceListBV8 {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) : α :=
  forceListBV8Aux bs [] k

/-- Tail-recursive accumulator helper for `forceListNat`. -/
@[expose] def forceListNatAux {α : Type} : List Nat → List Nat → (List Nat → α) → α
  | [], acc, k => k acc.reverse
  | x :: xs, acc, k => forceNat x fun x' => forceListNatAux xs (x' :: acc) k

/-- Force every element of a `List Nat` to WHNF before sharing. -/
@[expose] def forceListNat {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  forceListNatAux xs [] k

/-! ## 2. Flat 25-`Nat` Keccak-f[1600] State and Unrolled 24-Round Permutation -/

/-- 64-bit all-ones bitmask (`2^64 - 1`). -/
@[expose] def mask64 : Nat := 0xffffffffffffffff

/-- Branch-free 64-bit left rotation by `r` (`sr = 64 - r`, `0 < r < 64`) on `< 2^64` `Nat`s. -/
@[expose, inline] def rotl64 (x r sr : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft x r) mask64) (Nat.shiftRight x sr)

/-- Flat 25-lane `Keccak-f[1600]` state storing lanes as `Nat`s `< 2^64`.
Field `a{y}{x}` holds lane `5 * y + x = A[x, y]` (row-major `y ∈ 0..4, x ∈ 0..4`). -/
structure Keccak25 where
  a00 : Nat
  a01 : Nat
  a02 : Nat
  a03 : Nat
  a04 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  a23 : Nat
  a24 : Nat
  a30 : Nat
  a31 : Nat
  a32 : Nat
  a33 : Nat
  a34 : Nat
  a40 : Nat
  a41 : Nat
  a42 : Nat
  a43 : Nat
  a44 : Nat

/-- All-zero 25-lane `Keccak25` state. -/
@[expose] def zeroK25 : Keccak25 :=
  ⟨0, 0, 0, 0, 0,
   0, 0, 0, 0, 0,
   0, 0, 0, 0, 0,
   0, 0, 0, 0, 0,
   0, 0, 0, 0, 0⟩

/-- Force a `Keccak25` to WHNF constructor form before sharing across extract + permute. -/
@[expose, inline] def forceK25 {α : Type} (s : Keccak25) (k : Keccak25 → α) : α :=
  match s with
  | ⟨a00, a01, a02, a03, a04,
     a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24,
     a30, a31, a32, a33, a34,
     a40, a41, a42, a43, a44⟩ =>
    k ⟨a00, a01, a02, a03, a04,
       a10, a11, a12, a13, a14,
       a20, a21, a22, a23, a24,
       a30, a31, a32, a33, a34,
       a40, a41, a42, a43, a44⟩

/-- Convert a specification `KeccakState` (`Array (BitVec 64)`) to `Keccak25`. -/
@[expose] def Keccak25.ofState (s : KeccakState) : Keccak25 :=
  ⟨(s.getD 0  0#64).toNat, (s.getD 1  0#64).toNat, (s.getD 2  0#64).toNat, (s.getD 3  0#64).toNat, (s.getD 4  0#64).toNat,
   (s.getD 5  0#64).toNat, (s.getD 6  0#64).toNat, (s.getD 7  0#64).toNat, (s.getD 8  0#64).toNat, (s.getD 9  0#64).toNat,
   (s.getD 10 0#64).toNat, (s.getD 11 0#64).toNat, (s.getD 12 0#64).toNat, (s.getD 13 0#64).toNat, (s.getD 14 0#64).toNat,
   (s.getD 15 0#64).toNat, (s.getD 16 0#64).toNat, (s.getD 17 0#64).toNat, (s.getD 18 0#64).toNat, (s.getD 19 0#64).toNat,
   (s.getD 20 0#64).toNat, (s.getD 21 0#64).toNat, (s.getD 22 0#64).toNat, (s.getD 23 0#64).toNat, (s.getD 24 0#64).toNat⟩

/-- Convert a `Keccak25` back to a 25-lane specification `KeccakState`. -/
@[expose] def Keccak25.toState (s : Keccak25) : KeccakState :=
  Array.mk
    [BitVec.ofNat 64 s.a00, BitVec.ofNat 64 s.a01, BitVec.ofNat 64 s.a02, BitVec.ofNat 64 s.a03, BitVec.ofNat 64 s.a04,
     BitVec.ofNat 64 s.a10, BitVec.ofNat 64 s.a11, BitVec.ofNat 64 s.a12, BitVec.ofNat 64 s.a13, BitVec.ofNat 64 s.a14,
     BitVec.ofNat 64 s.a20, BitVec.ofNat 64 s.a21, BitVec.ofNat 64 s.a22, BitVec.ofNat 64 s.a23, BitVec.ofNat 64 s.a24,
     BitVec.ofNat 64 s.a30, BitVec.ofNat 64 s.a31, BitVec.ofNat 64 s.a32, BitVec.ofNat 64 s.a33, BitVec.ofNat 64 s.a34,
     BitVec.ofNat 64 s.a40, BitVec.ofNat 64 s.a41, BitVec.ofNat 64 s.a42, BitVec.ofNat 64 s.a43, BitVec.ofNat 64 s.a44]

/-- One 5-lane `χ` row step, forcing all five outputs to WHNF `Nat`s. -/
@[expose, inline] def chi5 {α : Type} (b0 b1 b2 b3 b4 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → α) : α :=
  let c0 := Nat.xor b0 (Nat.land (Nat.xor b1 mask64) b2)
  let c1 := Nat.xor b1 (Nat.land (Nat.xor b2 mask64) b3)
  let c2 := Nat.xor b2 (Nat.land (Nat.xor b3 mask64) b4)
  let c3 := Nat.xor b3 (Nat.land (Nat.xor b4 mask64) b0)
  let c4 := Nat.xor b4 (Nat.land (Nat.xor b0 mask64) b1)
  forceNat c0 fun c0 => forceNat c1 fun c1 => forceNat c2 fun c2 =>
  forceNat c3 fun c3 => forceNat c4 fun c4 => k c0 c1 c2 c3 c4

/-- One closure-free round of `Keccak-f[1600]` (`θ`, `ρ`, `π`, `χ`, `ι`) on `Keccak25`. -/
@[expose] def fastKeccakRound (s : Keccak25) (rc : Nat) : Keccak25 :=
  match s with
  | ⟨a00, a01, a02, a03, a04,
     a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24,
     a30, a31, a32, a33, a34,
     a40, a41, a42, a43, a44⟩ =>
  forceNat (Nat.xor (Nat.xor (Nat.xor (Nat.xor a00 a10) a20) a30) a40) fun c0 =>
  forceNat (Nat.xor (Nat.xor (Nat.xor (Nat.xor a01 a11) a21) a31) a41) fun c1 =>
  forceNat (Nat.xor (Nat.xor (Nat.xor (Nat.xor a02 a12) a22) a32) a42) fun c2 =>
  forceNat (Nat.xor (Nat.xor (Nat.xor (Nat.xor a03 a13) a23) a33) a43) fun c3 =>
  forceNat (Nat.xor (Nat.xor (Nat.xor (Nat.xor a04 a14) a24) a34) a44) fun c4 =>
  forceNat (Nat.xor c4 (rotl64 c1 1 63)) fun d0 =>
  forceNat (Nat.xor c0 (rotl64 c2 1 63)) fun d1 =>
  forceNat (Nat.xor c1 (rotl64 c3 1 63)) fun d2 =>
  forceNat (Nat.xor c2 (rotl64 c4 1 63)) fun d3 =>
  forceNat (Nat.xor c3 (rotl64 c0 1 63)) fun d4 =>
  forceNat (Nat.xor a00 d0) fun b00 =>
  forceNat (rotl64 (Nat.xor a11 d1) 44 20) fun b01 =>
  forceNat (rotl64 (Nat.xor a22 d2) 43 21) fun b02 =>
  forceNat (rotl64 (Nat.xor a33 d3) 21 43) fun b03 =>
  forceNat (rotl64 (Nat.xor a44 d4) 14 50) fun b04 =>
  forceNat (rotl64 (Nat.xor a03 d3) 28 36) fun b10 =>
  forceNat (rotl64 (Nat.xor a14 d4) 20 44) fun b11 =>
  forceNat (rotl64 (Nat.xor a20 d0) 3 61)  fun b12 =>
  forceNat (rotl64 (Nat.xor a31 d1) 45 19) fun b13 =>
  forceNat (rotl64 (Nat.xor a42 d2) 61 3)  fun b14 =>
  forceNat (rotl64 (Nat.xor a01 d1) 1 63)  fun b20 =>
  forceNat (rotl64 (Nat.xor a12 d2) 6 58)  fun b21 =>
  forceNat (rotl64 (Nat.xor a23 d3) 25 39) fun b22 =>
  forceNat (rotl64 (Nat.xor a34 d4) 8 56)  fun b23 =>
  forceNat (rotl64 (Nat.xor a40 d0) 18 46) fun b24 =>
  forceNat (rotl64 (Nat.xor a04 d4) 27 37) fun b30 =>
  forceNat (rotl64 (Nat.xor a10 d0) 36 28) fun b31 =>
  forceNat (rotl64 (Nat.xor a21 d1) 10 54) fun b32 =>
  forceNat (rotl64 (Nat.xor a32 d2) 15 49) fun b33 =>
  forceNat (rotl64 (Nat.xor a43 d3) 56 8)  fun b34 =>
  forceNat (rotl64 (Nat.xor a02 d2) 62 2)  fun b40 =>
  forceNat (rotl64 (Nat.xor a13 d3) 55 9)  fun b41 =>
  forceNat (rotl64 (Nat.xor a24 d4) 39 25) fun b42 =>
  forceNat (rotl64 (Nat.xor a30 d0) 41 23) fun b43 =>
  forceNat (rotl64 (Nat.xor a41 d1) 2 62)  fun b44 =>
  chi5 b00 b01 b02 b03 b04 fun r00 r01 r02 r03 r04 =>
  forceNat (Nat.xor r00 rc) fun r00' =>
  chi5 b10 b11 b12 b13 b14 fun r10 r11 r12 r13 r14 =>
  chi5 b20 b21 b22 b23 b24 fun r20 r21 r22 r23 r24 =>
  chi5 b30 b31 b32 b33 b34 fun r30 r31 r32 r33 r34 =>
  chi5 b40 b41 b42 b43 b44 fun r40 r41 r42 r43 r44 =>
  ⟨r00', r01, r02, r03, r04,
   r10,  r11, r12, r13, r14,
   r20,  r21, r22, r23, r24,
   r30,  r31, r32, r33, r34,
   r40,  r41, r42, r43, r44⟩

/-- Full unrolled 24-round `Keccak-f[1600]` permutation on `Keccak25`. -/
@[expose] def fastKeccakF1600 (s : Keccak25) : Keccak25 :=
  let s := fastKeccakRound s 0x0000000000000001
  let s := fastKeccakRound s 0x0000000000008082
  let s := fastKeccakRound s 0x800000000000808a
  let s := fastKeccakRound s 0x8000000080008000
  let s := fastKeccakRound s 0x000000000000808b
  let s := fastKeccakRound s 0x0000000080000001
  let s := fastKeccakRound s 0x8000000080008081
  let s := fastKeccakRound s 0x8000000000008009
  let s := fastKeccakRound s 0x000000000000008a
  let s := fastKeccakRound s 0x0000000000000088
  let s := fastKeccakRound s 0x0000000080008009
  let s := fastKeccakRound s 0x000000008000000a
  let s := fastKeccakRound s 0x000000008000808b
  let s := fastKeccakRound s 0x800000000000008b
  let s := fastKeccakRound s 0x8000000000008089
  let s := fastKeccakRound s 0x8000000000008003
  let s := fastKeccakRound s 0x8000000000008002
  let s := fastKeccakRound s 0x8000000000000080
  let s := fastKeccakRound s 0x000000000000800a
  let s := fastKeccakRound s 0x800000008000000a
  let s := fastKeccakRound s 0x8000000080008081
  let s := fastKeccakRound s 0x8000000000008080
  let s := fastKeccakRound s 0x0000000080000001
  fastKeccakRound s 0x8000000080008008

/-! ## 3. Single-Pass Streaming Byte Packing, Padding, Absorb, and Squeeze -/

/-- Little-endian pack of 8 bytes into a 64-bit `Nat` matching `packLane64`. -/
@[expose, inline] def packLane8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Nat :=
  Nat.lor
    (Nat.lor
      (Nat.lor
        (Nat.lor
          (Nat.lor
            (Nat.lor
              (Nat.lor b0.toNat (Nat.shiftLeft b1.toNat 8))
              (Nat.shiftLeft b2.toNat 16))
            (Nat.shiftLeft b3.toNat 24))
          (Nat.shiftLeft b4.toNat 32))
        (Nat.shiftLeft b5.toNat 40))
      (Nat.shiftLeft b6.toNat 48))
    (Nat.shiftLeft b7.toNat 56)

/-- Consume 8 bytes from the head of `bs` into a forced 64-bit `Nat` lane. -/
@[expose, inline] def takeLane8 {α : Type} (bs : List (BitVec 8))
    (k : Nat → List (BitVec 8) → α) : α :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    forceNat (packLane8 b0 b1 b2 b3 b4 b5 b6 b7) fun w => k w rest
  | _ => k 0 []

/-- Unpack a 64-bit `Nat` lane into 8 forced little-endian bytes prepended onto `tail`. -/
@[expose] def unpackLane8Append (w : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  forceNat (Nat.land w 0xff) fun b0 =>
  forceNat (Nat.land (Nat.shiftRight w 8) 0xff) fun b1 =>
  forceNat (Nat.land (Nat.shiftRight w 16) 0xff) fun b2 =>
  forceNat (Nat.land (Nat.shiftRight w 24) 0xff) fun b3 =>
  forceNat (Nat.land (Nat.shiftRight w 32) 0xff) fun b4 =>
  forceNat (Nat.land (Nat.shiftRight w 40) 0xff) fun b5 =>
  forceNat (Nat.land (Nat.shiftRight w 48) 0xff) fun b6 =>
  forceNat (Nat.land (Nat.shiftRight w 56) 0xff) fun b7 =>
  BitVec.ofNat 8 b0 :: BitVec.ofNat 8 b1 :: BitVec.ofNat 8 b2 :: BitVec.ofNat 8 b3 ::
  BitVec.ofNat 8 b4 :: BitVec.ofNat 8 b5 :: BitVec.ofNat 8 b6 :: BitVec.ofNat 8 b7 :: tail

/-- `n - 1` zero bytes followed by `0x80#8` (for `n ≥ 1`), or `[]` when `n = 0`. -/
@[expose] def zeroPadWith80 : Nat → List (BitVec 8)
  | 0 => []
  | 1 => [0x80#8]
  | n + 2 => 0#8 :: zeroPadWith80 (n + 1)

/-- Linear-time FIPS 202 multi-rate padding of a `< remBytes`-byte tail into `remBytes` bytes. -/
@[expose] def padTailBytes (remBytes : Nat) (dsByte : BitVec 8) :
    List (BitVec 8) → List (BitVec 8)
  | b :: bs =>
    match remBytes with
    | 0 => []
    | 1 => [BitVec.ofNat 8 (Nat.xor b.toNat 0x80)]
    | n + 2 => b :: padTailBytes (n + 1) dsByte bs
  | [] =>
    match remBytes with
    | 0 => []
    | 1 => [BitVec.ofNat 8 (Nat.xor dsByte.toNat 0x80)]
    | n + 2 => dsByte :: zeroPadWith80 (n + 1)

/-- Absorb one 9-lane (72-byte) block from `bs` into `s` and permute, passing `(s', rest)` to `k`. -/
@[expose] def absorbBlock9K {α : Type} (s : Keccak25) (bs : List (BitVec 8))
    (k : Keccak25 → List (BitVec 8) → α) : α :=
  match s with
  | ⟨a00, a01, a02, a03, a04, a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24, a30, a31, a32, a33, a34,
     a40, a41, a42, a43, a44⟩ =>
  takeLane8 bs fun w0 bs => forceNat (Nat.xor a00 w0) fun a00 =>
  takeLane8 bs fun w1 bs => forceNat (Nat.xor a01 w1) fun a01 =>
  takeLane8 bs fun w2 bs => forceNat (Nat.xor a02 w2) fun a02 =>
  takeLane8 bs fun w3 bs => forceNat (Nat.xor a03 w3) fun a03 =>
  takeLane8 bs fun w4 bs => forceNat (Nat.xor a04 w4) fun a04 =>
  takeLane8 bs fun w5 bs => forceNat (Nat.xor a10 w5) fun a10 =>
  takeLane8 bs fun w6 bs => forceNat (Nat.xor a11 w6) fun a11 =>
  takeLane8 bs fun w7 bs => forceNat (Nat.xor a12 w7) fun a12 =>
  takeLane8 bs fun w8 bs => forceNat (Nat.xor a13 w8) fun a13 =>
  k (fastKeccakF1600
      ⟨a00, a01, a02, a03, a04, a10, a11, a12, a13, a14,
       a20, a21, a22, a23, a24, a30, a31, a32, a33, a34,
       a40, a41, a42, a43, a44⟩) bs

/-- Absorb one 17-lane (136-byte) block from `bs` into `s` and permute, passing `(s', rest)` to `k`. -/
@[expose] def absorbBlock17K {α : Type} (s : Keccak25) (bs : List (BitVec 8))
    (k : Keccak25 → List (BitVec 8) → α) : α :=
  match s with
  | ⟨a00, a01, a02, a03, a04, a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24, a30, a31, a32, a33, a34,
     a40, a41, a42, a43, a44⟩ =>
  takeLane8 bs fun w0  bs => forceNat (Nat.xor a00 w0)  fun a00 =>
  takeLane8 bs fun w1  bs => forceNat (Nat.xor a01 w1)  fun a01 =>
  takeLane8 bs fun w2  bs => forceNat (Nat.xor a02 w2)  fun a02 =>
  takeLane8 bs fun w3  bs => forceNat (Nat.xor a03 w3)  fun a03 =>
  takeLane8 bs fun w4  bs => forceNat (Nat.xor a04 w4)  fun a04 =>
  takeLane8 bs fun w5  bs => forceNat (Nat.xor a10 w5)  fun a10 =>
  takeLane8 bs fun w6  bs => forceNat (Nat.xor a11 w6)  fun a11 =>
  takeLane8 bs fun w7  bs => forceNat (Nat.xor a12 w7)  fun a12 =>
  takeLane8 bs fun w8  bs => forceNat (Nat.xor a13 w8)  fun a13 =>
  takeLane8 bs fun w9  bs => forceNat (Nat.xor a14 w9)  fun a14 =>
  takeLane8 bs fun w10 bs => forceNat (Nat.xor a20 w10) fun a20 =>
  takeLane8 bs fun w11 bs => forceNat (Nat.xor a21 w11) fun a21 =>
  takeLane8 bs fun w12 bs => forceNat (Nat.xor a22 w12) fun a22 =>
  takeLane8 bs fun w13 bs => forceNat (Nat.xor a23 w13) fun a23 =>
  takeLane8 bs fun w14 bs => forceNat (Nat.xor a24 w14) fun a24 =>
  takeLane8 bs fun w15 bs => forceNat (Nat.xor a30 w15) fun a30 =>
  takeLane8 bs fun w16 bs => forceNat (Nat.xor a31 w16) fun a31 =>
  k (fastKeccakF1600
      ⟨a00, a01, a02, a03, a04, a10, a11, a12, a13, a14,
       a20, a21, a22, a23, a24, a30, a31, a32, a33, a34,
       a40, a41, a42, a43, a44⟩) bs

/-- Absorb one 21-lane (168-byte) block from `bs` into `s` and permute, passing `(s', rest)` to `k`. -/
@[expose] def absorbBlock21K {α : Type} (s : Keccak25) (bs : List (BitVec 8))
    (k : Keccak25 → List (BitVec 8) → α) : α :=
  match s with
  | ⟨a00, a01, a02, a03, a04, a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24, a30, a31, a32, a33, a34,
     a40, a41, a42, a43, a44⟩ =>
  takeLane8 bs fun w0  bs => forceNat (Nat.xor a00 w0)  fun a00 =>
  takeLane8 bs fun w1  bs => forceNat (Nat.xor a01 w1)  fun a01 =>
  takeLane8 bs fun w2  bs => forceNat (Nat.xor a02 w2)  fun a02 =>
  takeLane8 bs fun w3  bs => forceNat (Nat.xor a03 w3)  fun a03 =>
  takeLane8 bs fun w4  bs => forceNat (Nat.xor a04 w4)  fun a04 =>
  takeLane8 bs fun w5  bs => forceNat (Nat.xor a10 w5)  fun a10 =>
  takeLane8 bs fun w6  bs => forceNat (Nat.xor a11 w6)  fun a11 =>
  takeLane8 bs fun w7  bs => forceNat (Nat.xor a12 w7)  fun a12 =>
  takeLane8 bs fun w8  bs => forceNat (Nat.xor a13 w8)  fun a13 =>
  takeLane8 bs fun w9  bs => forceNat (Nat.xor a14 w9)  fun a14 =>
  takeLane8 bs fun w10 bs => forceNat (Nat.xor a20 w10) fun a20 =>
  takeLane8 bs fun w11 bs => forceNat (Nat.xor a21 w11) fun a21 =>
  takeLane8 bs fun w12 bs => forceNat (Nat.xor a22 w12) fun a22 =>
  takeLane8 bs fun w13 bs => forceNat (Nat.xor a23 w13) fun a23 =>
  takeLane8 bs fun w14 bs => forceNat (Nat.xor a24 w14) fun a24 =>
  takeLane8 bs fun w15 bs => forceNat (Nat.xor a30 w15) fun a30 =>
  takeLane8 bs fun w16 bs => forceNat (Nat.xor a31 w16) fun a31 =>
  takeLane8 bs fun w17 bs => forceNat (Nat.xor a32 w17) fun a32 =>
  takeLane8 bs fun w18 bs => forceNat (Nat.xor a33 w18) fun a33 =>
  takeLane8 bs fun w19 bs => forceNat (Nat.xor a34 w19) fun a34 =>
  takeLane8 bs fun w20 bs => forceNat (Nat.xor a40 w20) fun a40 =>
  k (fastKeccakF1600
      ⟨a00, a01, a02, a03, a04, a10, a11, a12, a13, a14,
       a20, a21, a22, a23, a24, a30, a31, a32, a33, a34,
       a40, a41, a42, a43, a44⟩) bs

/-- Structurally recursive absorption loop for rate 9 (72-byte blocks). -/
@[expose] def absorbLoop9 (dsByte : BitVec 8) : Nat → Keccak25 → List (BitVec 8) → Keccak25
  | 0, s, tail => absorbBlock9K s (padTailBytes 72 dsByte tail) fun s' _ => s'
  | n + 1, s, bs => absorbBlock9K s bs fun s' rest => absorbLoop9 dsByte n s' rest

/-- Structurally recursive absorption loop for rate 17 (136-byte blocks). -/
@[expose] def absorbLoop17 (dsByte : BitVec 8) : Nat → Keccak25 → List (BitVec 8) → Keccak25
  | 0, s, tail => absorbBlock17K s (padTailBytes 136 dsByte tail) fun s' _ => s'
  | n + 1, s, bs => absorbBlock17K s bs fun s' rest => absorbLoop17 dsByte n s' rest

/-- Structurally recursive absorption loop for rate 21 (168-byte blocks). -/
@[expose] def absorbLoop21 (dsByte : BitVec 8) : Nat → Keccak25 → List (BitVec 8) → Keccak25
  | 0, s, tail => absorbBlock21K s (padTailBytes 168 dsByte tail) fun s' _ => s'
  | n + 1, s, bs => absorbBlock21K s bs fun s' rest => absorbLoop21 dsByte n s' rest

/-- Absorb `msg` at rate 9 (`SHA3-512`) into `Keccak25`. -/
@[expose] def fastAbsorb9 (dsByte : BitVec 8) (msg : List (BitVec 8)) : Keccak25 :=
  absorbLoop9 dsByte (msg.length / 72) zeroK25 msg

/-- Absorb `msg` at rate 17 (`SHA3-256`, `SHAKE-256`) into `Keccak25`. -/
@[expose] def fastAbsorb17 (dsByte : BitVec 8) (msg : List (BitVec 8)) : Keccak25 :=
  absorbLoop17 dsByte (msg.length / 136) zeroK25 msg

/-- Absorb `msg` at rate 21 (`SHAKE-128`) into `Keccak25`. -/
@[expose] def fastAbsorb21 (dsByte : BitVec 8) (msg : List (BitVec 8)) : Keccak25 :=
  absorbLoop21 dsByte (msg.length / 168) zeroK25 msg

/-- Extract the first 4 lanes (32 bytes) from `Keccak25`. -/
@[expose] def extract4Lanes (s : Keccak25) : List (BitVec 8) :=
  match s with
  | ⟨a00, a01, a02, a03, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ =>
    unpackLane8Append a00 <|
    unpackLane8Append a01 <|
    unpackLane8Append a02 <|
    unpackLane8Append a03 []

/-- Extract the first 8 lanes (64 bytes) from `Keccak25`. -/
@[expose] def extract8Lanes (s : Keccak25) : List (BitVec 8) :=
  match s with
  | ⟨a00, a01, a02, a03, a04, a10, a11, a12, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ =>
    unpackLane8Append a00 <|
    unpackLane8Append a01 <|
    unpackLane8Append a02 <|
    unpackLane8Append a03 <|
    unpackLane8Append a04 <|
    unpackLane8Append a10 <|
    unpackLane8Append a11 <|
    unpackLane8Append a12 []

/-- Extract the first 16 lanes (128 bytes) from `Keccak25`. -/
@[expose] def extract16Lanes (s : Keccak25) : List (BitVec 8) :=
  match s with
  | ⟨a00, a01, a02, a03, a04,
     a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24,
     a30, _, _, _, _, _, _, _, _, _⟩ =>
    unpackLane8Append a00 <| unpackLane8Append a01 <|
    unpackLane8Append a02 <| unpackLane8Append a03 <|
    unpackLane8Append a04 <| unpackLane8Append a10 <|
    unpackLane8Append a11 <| unpackLane8Append a12 <|
    unpackLane8Append a13 <| unpackLane8Append a14 <|
    unpackLane8Append a20 <| unpackLane8Append a21 <|
    unpackLane8Append a22 <| unpackLane8Append a23 <|
    unpackLane8Append a24 <| unpackLane8Append a30 []

/-- Extract all 17 rate lanes (136 bytes) of `s` prepended onto `tail`. -/
@[expose] def extractRate17Append (s : Keccak25) (tail : List (BitVec 8)) : List (BitVec 8) :=
  match s with
  | ⟨a00, a01, a02, a03, a04,
     a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24,
     a30, a31, _, _, _, _, _, _, _, _⟩ =>
    unpackLane8Append a00 <| unpackLane8Append a01 <|
    unpackLane8Append a02 <| unpackLane8Append a03 <|
    unpackLane8Append a04 <| unpackLane8Append a10 <|
    unpackLane8Append a11 <| unpackLane8Append a12 <|
    unpackLane8Append a13 <| unpackLane8Append a14 <|
    unpackLane8Append a20 <| unpackLane8Append a21 <|
    unpackLane8Append a22 <| unpackLane8Append a23 <|
    unpackLane8Append a24 <| unpackLane8Append a30 <|
    unpackLane8Append a31 tail

/-- Extract all 21 rate lanes (168 bytes) of `s` prepended onto `tail`. -/
@[expose] def extractRate21Append (s : Keccak25) (tail : List (BitVec 8)) : List (BitVec 8) :=
  match s with
  | ⟨a00, a01, a02, a03, a04,
     a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24,
     a30, a31, a32, a33, a34,
     a40, _, _, _, _⟩ =>
    unpackLane8Append a00 <| unpackLane8Append a01 <|
    unpackLane8Append a02 <| unpackLane8Append a03 <|
    unpackLane8Append a04 <| unpackLane8Append a10 <|
    unpackLane8Append a11 <| unpackLane8Append a12 <|
    unpackLane8Append a13 <| unpackLane8Append a14 <|
    unpackLane8Append a20 <| unpackLane8Append a21 <|
    unpackLane8Append a22 <| unpackLane8Append a23 <|
    unpackLane8Append a24 <| unpackLane8Append a30 <|
    unpackLane8Append a31 <| unpackLane8Append a32 <|
    unpackLane8Append a33 <| unpackLane8Append a34 <|
    unpackLane8Append a40 tail

/-- Squeeze `numBlocks` 168-byte blocks at rate 21 directly from `Keccak25`. -/
@[expose] def fastSqueezeBlocks21 : Nat → Keccak25 → List (BitVec 8)
  | 0, _ => []
  | 1, s => extractRate21Append s []
  | n + 2, s =>
    forceK25 s fun s =>
      extractRate21Append s (fastSqueezeBlocks21 (n + 1) (fastKeccakF1600 s))

/-- Squeeze `full` full 136-byte blocks plus `rem` trailing bytes (`rem < 136`) at rate 17. -/
@[expose] def fastSqueezeBytes17Loop (rem : Nat) : Nat → Keccak25 → List (BitVec 8)
  | 0, s =>
    if rem == 0 then [] else (extractRate17Append s []).take rem
  | full + 1, s =>
    if full == 0 && rem == 0 then
      extractRate17Append s []
    else
      forceK25 s fun s =>
        extractRate17Append s (fastSqueezeBytes17Loop rem full (fastKeccakF1600 s))

/-! ## 4. Top-Level SHA-3 and SHAKE Evaluators -/

/-- Closure-free `SHA3-256` matching `CryptoGames.SHA3.sha3_256List`. -/
@[expose] def fastSha3_256 (msg : List (BitVec 8)) : List (BitVec 8) :=
  extract4Lanes (fastAbsorb17 0x06#8 msg)

/-- Closure-free `SHA3-512` matching `CryptoGames.SHA3.sha3_512List`. -/
@[expose] def fastSha3_512 (msg : List (BitVec 8)) : List (BitVec 8) :=
  extract8Lanes (fastAbsorb9 0x06#8 msg)

/-- Closure-free `SHAKE-256` producing `outLen` bytes matching `CryptoGames.SHA3.shake256List outLen msg`. -/
@[expose] def fastShake256 (msg : List (BitVec 8)) (outLen : Nat) : List (BitVec 8) :=
  match outLen with
  | 0 => []
  | 32 => extract4Lanes (fastAbsorb17 0x1f#8 msg)
  | 128 => extract16Lanes (fastAbsorb17 0x1f#8 msg)
  | n => fastSqueezeBytes17Loop (n % 136) (n / 136) (fastAbsorb17 0x1f#8 msg)

/-! ## 5. Direct 3-Lane `SampleNTT` Rejection Sampling -/

/-- Push a 12-bit candidate `d` onto reverse accumulator `acc` and increment `cnt` iff `d < 3329`. -/
@[expose, inline] def pushRej12C {α : Type} (d : Nat) (acc : List Nat) (cnt : Nat)
    (k : List Nat → Nat → α) : α :=
  forceNat d fun d =>
  if Nat.blt d 3329 then k (d :: acc) (Nat.add cnt 1) else k acc cnt

/-- Extract all 16 12-bit candidates from 3 consecutive 64-bit lanes `(w0, w1, w2)` (24 bytes =
8 triples) directly without allocating intermediate `BitVec 8` bytes. -/
@[expose] def parse3LanesRej12C {α : Type} (w0 w1 w2 : Nat) (acc : List Nat) (cnt : Nat)
    (k : List Nat → Nat → α) : α :=
  pushRej12C (Nat.land w0 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w0 12) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w0 24) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w0 36) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w0 48) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.add (Nat.shiftRight w0 60) (Nat.shiftLeft (Nat.land w1 0xff) 4)) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w1 8) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w1 20) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w1 32) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w1 44) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.add (Nat.shiftRight w1 56) (Nat.shiftLeft (Nat.land w2 0xf) 8)) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w2 4) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w2 16) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w2 28) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w2 40) 0xfff) acc cnt fun acc cnt =>
  pushRej12C (Nat.land (Nat.shiftRight w2 52) 0xfff) acc cnt fun acc cnt =>
  forceNat cnt fun cnt => k acc cnt

/-- Parse all 112 12-bit candidates from the 21 rate lanes (7 × 3 lanes = 168 bytes) of `s`. -/
@[expose] def parseBlock21Rej12C {α : Type} (s : Keccak25) (acc : List Nat) (cnt : Nat)
    (k : List Nat → Nat → α) : α :=
  match s with
  | ⟨a00, a01, a02, a03, a04,
     a10, a11, a12, a13, a14,
     a20, a21, a22, a23, a24,
     a30, a31, a32, a33, a34,
     a40, _, _, _, _⟩ =>
  parse3LanesRej12C a00 a01 a02 acc cnt fun acc cnt =>
  parse3LanesRej12C a03 a04 a10 acc cnt fun acc cnt =>
  parse3LanesRej12C a11 a12 a13 acc cnt fun acc cnt =>
  parse3LanesRej12C a14 a20 a21 acc cnt fun acc cnt =>
  parse3LanesRej12C a22 a23 a24 acc cnt fun acc cnt =>
  parse3LanesRej12C a30 a31 a32 acc cnt fun acc cnt =>
  parse3LanesRej12C a33 a34 a40 acc cnt k

/-- Extra-block loop for `fastSampleNttBounded` after the mandatory first 3 blocks. -/
@[expose] def fastSampleNttExtraLoop :
    Nat → Keccak25 → List Nat → Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, sPrev, acc, cnt =>
    forceK25 (fastKeccakF1600 sPrev) fun sNext =>
    parseBlock21Rej12C sNext acc cnt fun acc' cnt' =>
    if Nat.blt cnt' 256 then
      fastSampleNttExtraLoop fuel sNext acc' cnt'
    else
      some (acc'.reverse.take 256)

/-- Closure-free bounded `SampleNTT` streaming directly from `Keccak25` up to `maxBlocks`
168-byte SHAKE-128 blocks (`maxBlocks ≥ 3`; returns `none` if `maxBlocks < 3` or fewer than
256 accepted `< 3329` candidates appear in the first `maxBlocks` blocks). -/
@[expose] def fastSampleNttBounded (seed34 : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List Nat) :=
  if Nat.blt maxBlocks 3 then none
  else
    forceK25 (fastAbsorb21 0x1f#8 seed34) fun s0 =>
    parseBlock21Rej12C s0 [] 0 fun acc1 cnt1 =>
    forceK25 (fastKeccakF1600 s0) fun s1 =>
    parseBlock21Rej12C s1 acc1 cnt1 fun acc2 cnt2 =>
    forceK25 (fastKeccakF1600 s1) fun s2 =>
    parseBlock21Rej12C s2 acc2 cnt2 fun acc3 cnt3 =>
    if Nat.blt cnt3 256 then
      fastSampleNttExtraLoop (Nat.sub maxBlocks 3) s2 acc3 cnt3
    else
      some (acc3.reverse.take 256)

end Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak

end
