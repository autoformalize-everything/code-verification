/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastPolyOps -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastNtt -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccakProof
import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastShakeTerm
import ProofLib.Solvers

/-!
# Closure-Free Full Kernel Evaluators for Round-3 Kyber-1024 and Incremental ML-KEM-768 (`FastMlKem`)

Assembles `FastKeccak` (`Keccak25`, `fastSha3_256`, `fastSha3_512`, `fastShake256`,
`fastSampleNttBounded`) and `FastNtt` (`PTree`, `forcePTree`, `fastPolyNtt`, `fastPolyInvNtt`,
`fastVecDotNtt3`, `fastVecDotNtt4`, `fastPolyAdd`, `fastPolySub`, `fastByteEncode`,
`fastByteDecode`, `fastCompressAndEncode`, `fastDecodeAndDecompress`, `fastSamplePolyCbd2`,
`fastPolyToCenteredI16Bytes`) into six closure-free bounded evaluators with `0 sorry` soundness
proofs discharging both `SampleNTT` termination predicates and bit-exact equality against
`CryptoGames.MLKEM`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastMlKem

open CryptoGames.SHA3 (sha3_256List sha3_512List shake256List)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates Kyber1024EncapsTerminates Kyber1024KeyGenTerminates
  Mlkem768DecapsTerminates Mlkem768Encaps1Terminates Mlkem768FromSeedTerminates
  Poly Shake128MatrixTerminates Shake128SeedTerminates
  bitsToBytes byteDecodeMod byteEncode compressAndEncode decodeAndDecompress
  indCpaDecrypt indCpaEncryptWith
  kyber1024Decaps kyber1024DecapsWith kyber1024Encaps kyber1024EncapsWith
  kyber1024KeyPair kyber1024KeyPairWith
  mlkem768DecapsWith mlkem768Encaps1With mlkem768Incremental mlkem768KeyPairWith
  polyAdd polyInvNtt polyNtt polySub polyToCenteredI16Bytes
  sampleMatrixWith sampleNtt samplePolyCbd2 sampleVecCbd2 toByteVec vecDotNtt zeroPoly
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastKeccak (
  fastSampleNttBounded fastSampleNttBounded_sound
  fastSha3_256 fastSha3_256_eq fastSha3_512 fastSha3_512_eq fastShake256 fastShake256_eq
  forceListBV8 forceListBV8_eq forceNat forceNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastNtt (
  PTree forcePTree forcePTree_eq
  fastByteDecode fastByteDecode_eq fastByteDecode_isDepth
  fastByteEncode fastByteEncode_eq
  fastCompressAndEncode fastCompressAndEncode_eq
  fastDecodeAndDecompress fastDecodeAndDecompress_eq fastDecodeAndDecompress_isDepth
  fastPolyAdd fastPolyAdd_eq fastPolyAdd_isDepth
  fastPolyInvNtt fastPolyInvNtt_eq fastPolyInvNtt_isDepth
  fastPolyNtt fastPolyNtt_eq fastPolyNtt_isDepth
  fastPolySub fastPolySub_eq fastPolySub_isDepth
  fastPolyToCenteredI16Bytes fastPolyToCenteredI16Bytes_eq
  fastSamplePolyCbd2 fastSamplePolyCbd2_eq fastSamplePolyCbd2_isDepth
  fastVecDotNtt3 fastVecDotNtt3_eq fastVecDotNtt3_isDepth
  fastVecDotNtt4 fastVecDotNtt4_eq fastVecDotNtt4_isDepth
)

/-! ## 1. Shared WHNF Splitting, Padding, Direct `SampleNTT → PTree`, and Row-Dot Helpers -/

@[expose] def forceSplitBV8Aux {α : Type} :
    Nat → List (BitVec 8) → List (BitVec 8) → (List (BitVec 8) → List (BitVec 8) → α) → α
  | 0, rest, acc, k => k acc.reverse rest
  | _ + 1, [], acc, k => k acc.reverse []
  | n + 1, b :: bs, acc, k =>
    forceNat b.toNat fun v => forceSplitBV8Aux n bs (BitVec.ofNat 8 v :: acc) k

@[expose] def forceSplitBV8 {α : Type} (n : Nat) (bs : List (BitVec 8))
    (k : List (BitVec 8) → List (BitVec 8) → α) : α :=
  forceSplitBV8Aux n bs [] k

@[expose] def padTakeBytes : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, _ => []
  | n + 1, [] => 0#8 :: padTakeBytes n []
  | n + 1, b :: bs => b :: padTakeBytes n bs

@[expose] def ptreeOfListCPS {α : Type} :
    Nat → List Nat → (PTree → List Nat → α) → α
  | 0, [], k => k (.leaf 0) []
  | 0, x :: xs, k => forceNat x fun x' => k (.leaf x') xs
  | d + 1, xs, k =>
    ptreeOfListCPS d xs fun l xs1 =>
    ptreeOfListCPS d xs1 fun r xs2 =>
      k (.node l r) xs2

@[expose] def fastSampleNttPTree (seed34 : List (BitVec 8)) (maxBlocks : Nat) : Option PTree :=
  match fastSampleNttBounded seed34 maxBlocks with
  | none => none
  | some xs => ptreeOfListCPS 8 xs fun t _ => some t

@[expose] def fastRowDot3 (s0 s1 s2 : List (BitVec 8))
    (v0 v1 v2 : PTree) (maxBlocks : Nat) : Option PTree :=
  match fastSampleNttPTree s0 maxBlocks with
  | none => none
  | some a0 =>
  match fastSampleNttPTree s1 maxBlocks with
  | none => none
  | some a1 =>
  match fastSampleNttPTree s2 maxBlocks with
  | none => none
  | some a2 =>
    some (fastVecDotNtt3 a0 a1 a2 v0 v1 v2)

@[expose] def fastRowDot4 (s0 s1 s2 s3 : List (BitVec 8))
    (v0 v1 v2 v3 : PTree) (maxBlocks : Nat) : Option PTree :=
  match fastSampleNttPTree s0 maxBlocks with
  | none => none
  | some a0 =>
  match fastSampleNttPTree s1 maxBlocks with
  | none => none
  | some a1 =>
  match fastSampleNttPTree s2 maxBlocks with
  | none => none
  | some a2 =>
  match fastSampleNttPTree s3 maxBlocks with
  | none => none
  | some a3 =>
    some (fastVecDotNtt4 a0 a1 a2 a3 v0 v1 v2 v3)

/-! ## 2. Closure-Free IND-CPA Encrypt / Decrypt Building Blocks (`K = 3` and `K = 4`) -/

@[expose] def fastIndCpaDecrypt4 (skPke ct : List (BitVec 8)) : List (BitVec 8) :=
  let s0 := fastByteDecode 12 (skPke.take 384)
  let s1 := fastByteDecode 12 ((skPke.drop 384).take 384)
  let s2 := fastByteDecode 12 ((skPke.drop 768).take 384)
  let s3 := fastByteDecode 12 ((skPke.drop 1152).take 384)
  let u0 := fastPolyNtt (fastDecodeAndDecompress 11 (ct.take 352))
  let u1 := fastPolyNtt (fastDecodeAndDecompress 11 ((ct.drop 352).take 352))
  let u2 := fastPolyNtt (fastDecodeAndDecompress 11 ((ct.drop 704).take 352))
  let u3 := fastPolyNtt (fastDecodeAndDecompress 11 ((ct.drop 1056).take 352))
  let vPoly := fastDecodeAndDecompress 5 ((ct.drop 1408).take 160)
  let wPoly := fastPolySub vPoly (fastPolyInvNtt (fastVecDotNtt4 s0 s1 s2 s3 u0 u1 u2 u3))
  fastCompressAndEncode 1 wPoly

@[expose] def fastIndCpaEncrypt4 (pk m coins : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  forceListBV8 (coins.take 32) fun coins32 =>
  forceListBV8 ((pk.drop 1536).take 32) fun rho =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [0#8]) 128))) fun r0 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [1#8]) 128))) fun r1 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [2#8]) 128))) fun r2 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [3#8]) 128))) fun r3 =>
  match fastRowDot4 (rho ++ [0#8, 0#8]) (rho ++ [0#8, 1#8]) (rho ++ [0#8, 2#8]) (rho ++ [0#8, 3#8])
      r0 r1 r2 r3 maxBlocks with
  | none => none
  | some d0 =>
  let c1_0 := fastCompressAndEncode 11 (fastPolyAdd (fastPolyInvNtt d0)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [4#8]) 128)))
  match fastRowDot4 (rho ++ [1#8, 0#8]) (rho ++ [1#8, 1#8]) (rho ++ [1#8, 2#8]) (rho ++ [1#8, 3#8])
      r0 r1 r2 r3 maxBlocks with
  | none => none
  | some d1 =>
  let c1_1 := fastCompressAndEncode 11 (fastPolyAdd (fastPolyInvNtt d1)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [5#8]) 128)))
  match fastRowDot4 (rho ++ [2#8, 0#8]) (rho ++ [2#8, 1#8]) (rho ++ [2#8, 2#8]) (rho ++ [2#8, 3#8])
      r0 r1 r2 r3 maxBlocks with
  | none => none
  | some d2 =>
  let c1_2 := fastCompressAndEncode 11 (fastPolyAdd (fastPolyInvNtt d2)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [6#8]) 128)))
  match fastRowDot4 (rho ++ [3#8, 0#8]) (rho ++ [3#8, 1#8]) (rho ++ [3#8, 2#8]) (rho ++ [3#8, 3#8])
      r0 r1 r2 r3 maxBlocks with
  | none => none
  | some d3 =>
  let c1_3 := fastCompressAndEncode 11 (fastPolyAdd (fastPolyInvNtt d3)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [7#8]) 128)))
  let t0 := fastByteDecode 12 (pk.take 384)
  let t1 := fastByteDecode 12 ((pk.drop 384).take 384)
  let t2 := fastByteDecode 12 ((pk.drop 768).take 384)
  let t3 := fastByteDecode 12 ((pk.drop 1152).take 384)
  let e2 := fastSamplePolyCbd2 (fastShake256 (coins32 ++ [8#8]) 128)
  let mPoly := fastDecodeAndDecompress 1 (m.take 32)
  let vPoly :=
    fastPolyAdd (fastPolyAdd (fastPolyInvNtt (fastVecDotNtt4 t0 t1 t2 t3 r0 r1 r2 r3)) e2) mPoly
  let c2 := fastCompressAndEncode 5 vPoly
  some (c1_0 ++ c1_1 ++ c1_2 ++ c1_3, c2)

@[expose] def fastIndCpaDecrypt3 (skPke ct : List (BitVec 8)) : List (BitVec 8) :=
  let s0 := fastByteDecode 12 (skPke.take 384)
  let s1 := fastByteDecode 12 ((skPke.drop 384).take 384)
  let s2 := fastByteDecode 12 ((skPke.drop 768).take 384)
  let u0 := fastPolyNtt (fastDecodeAndDecompress 10 (ct.take 320))
  let u1 := fastPolyNtt (fastDecodeAndDecompress 10 ((ct.drop 320).take 320))
  let u2 := fastPolyNtt (fastDecodeAndDecompress 10 ((ct.drop 640).take 320))
  let vPoly := fastDecodeAndDecompress 4 ((ct.drop 960).take 128)
  let wPoly := fastPolySub vPoly (fastPolyInvNtt (fastVecDotNtt3 s0 s1 s2 u0 u1 u2))
  fastCompressAndEncode 1 wPoly

@[expose] def fastIndCpaEncrypt3 (pk m coins : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  forceListBV8 (coins.take 32) fun coins32 =>
  forceListBV8 ((pk.drop 1152).take 32) fun rho =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [0#8]) 128))) fun r0 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [1#8]) 128))) fun r1 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [2#8]) 128))) fun r2 =>
  match fastRowDot3 (rho ++ [0#8, 0#8]) (rho ++ [0#8, 1#8]) (rho ++ [0#8, 2#8])
      r0 r1 r2 maxBlocks with
  | none => none
  | some d0 =>
  let c1_0 := fastCompressAndEncode 10 (fastPolyAdd (fastPolyInvNtt d0)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [3#8]) 128)))
  match fastRowDot3 (rho ++ [1#8, 0#8]) (rho ++ [1#8, 1#8]) (rho ++ [1#8, 2#8])
      r0 r1 r2 maxBlocks with
  | none => none
  | some d1 =>
  let c1_1 := fastCompressAndEncode 10 (fastPolyAdd (fastPolyInvNtt d1)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [4#8]) 128)))
  match fastRowDot3 (rho ++ [2#8, 0#8]) (rho ++ [2#8, 1#8]) (rho ++ [2#8, 2#8])
      r0 r1 r2 maxBlocks with
  | none => none
  | some d2 =>
  let c1_2 := fastCompressAndEncode 10 (fastPolyAdd (fastPolyInvNtt d2)
    (fastSamplePolyCbd2 (fastShake256 (coins32 ++ [5#8]) 128)))
  let t0 := fastByteDecode 12 (pk.take 384)
  let t1 := fastByteDecode 12 ((pk.drop 384).take 384)
  let t2 := fastByteDecode 12 ((pk.drop 768).take 384)
  let e2 := fastSamplePolyCbd2 (fastShake256 (coins32 ++ [6#8]) 128)
  let mPoly := fastDecodeAndDecompress 1 (m.take 32)
  let vPoly :=
    fastPolyAdd (fastPolyAdd (fastPolyInvNtt (fastVecDotNtt3 t0 t1 t2 r0 r1 r2)) e2) mPoly
  let c2 := fastCompressAndEncode 4 vPoly
  some (c1_0 ++ c1_1 ++ c1_2, c2)

/-! ## 3. All 6 Full Closure-Free Post-Quantum Evaluators -/

/-- 1. Closure-free bounded Round-3 CRYSTALS-Kyber-1024 key generation (`(pk [1568B], sk [3168B])`),
matching `CryptoGames.MLKEM.kyber1024KeyPair` and `Kyber1024KeyGenTerminates`. -/
@[expose] def fastKyber1024KeyPair (seed : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  forceSplitBV8 32 (padTakeBytes 64 seed) fun d zRest =>
  forceListBV8 zRest fun z =>
  forceSplitBV8 32 (fastSha3_512 d) fun rho sigmaRest =>
  forceListBV8 sigmaRest fun sigma =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [0#8]) 128))) fun s0 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [1#8]) 128))) fun s1 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [2#8]) 128))) fun s2 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [3#8]) 128))) fun s3 =>
  match fastRowDot4 (rho ++ [0#8, 0#8]) (rho ++ [1#8, 0#8]) (rho ++ [2#8, 0#8]) (rho ++ [3#8, 0#8])
      s0 s1 s2 s3 maxBlocks with
  | none => none
  | some d0 =>
  let pk0 := fastByteEncode 12 (fastPolyAdd d0
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [4#8]) 128))))
  match fastRowDot4 (rho ++ [0#8, 1#8]) (rho ++ [1#8, 1#8]) (rho ++ [2#8, 1#8]) (rho ++ [3#8, 1#8])
      s0 s1 s2 s3 maxBlocks with
  | none => none
  | some d1 =>
  let pk1 := fastByteEncode 12 (fastPolyAdd d1
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [5#8]) 128))))
  match fastRowDot4 (rho ++ [0#8, 2#8]) (rho ++ [1#8, 2#8]) (rho ++ [2#8, 2#8]) (rho ++ [3#8, 2#8])
      s0 s1 s2 s3 maxBlocks with
  | none => none
  | some d2 =>
  let pk2 := fastByteEncode 12 (fastPolyAdd d2
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [6#8]) 128))))
  match fastRowDot4 (rho ++ [0#8, 3#8]) (rho ++ [1#8, 3#8]) (rho ++ [2#8, 3#8]) (rho ++ [3#8, 3#8])
      s0 s1 s2 s3 maxBlocks with
  | none => none
  | some d3 =>
  let pk3 := fastByteEncode 12 (fastPolyAdd d3
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [7#8]) 128))))
  forceListBV8 (pk0 ++ pk1 ++ pk2 ++ pk3 ++ rho) fun pk =>
  let hPk := fastSha3_256 pk
  let skPke :=
    fastByteEncode 12 s0 ++ fastByteEncode 12 s1 ++ fastByteEncode 12 s2 ++ fastByteEncode 12 s3
  some (pk, skPke ++ pk ++ hPk ++ z)

/-- 2. Closure-free bounded Round-3 CRYSTALS-Kyber-1024 encapsulation (`(ct [1568B], ss [32B])`),
matching `CryptoGames.MLKEM.kyber1024Encaps` and `Kyber1024EncapsTerminates`. -/
@[expose] def fastKyber1024Encaps (pk coins : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  forceListBV8 (pk.take 1568) fun pk1568 =>
  forceListBV8 (coins.take 32) fun coins32 =>
  forceListBV8 (fastSha3_256 coins32) fun m =>
  forceListBV8 (fastSha3_256 pk1568) fun hPk =>
  forceSplitBV8 32 (fastSha3_512 (m ++ hPk)) fun kBar rRest =>
  forceListBV8 rRest fun r =>
  match fastIndCpaEncrypt4 pk1568 m r maxBlocks with
  | none => none
  | some (c1, c2) =>
  forceListBV8 (c1 ++ c2) fun ct =>
  forceListBV8 (fastSha3_256 ct) fun hCt =>
  some (ct, fastShake256 (kBar ++ hCt) 32)

/-- 3. Closure-free bounded Round-3 CRYSTALS-Kyber-1024 decapsulation (`ss [32B]`), matching
`CryptoGames.MLKEM.kyber1024Decaps` and `Kyber1024DecapsTerminates`. -/
@[expose] def fastKyber1024Decaps (dk ct : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8)) :=
  forceListBV8 (ct.take 1568) fun ct1568 =>
  forceListBV8 (fastIndCpaDecrypt4 (dk.take 1536) ct1568) fun m' =>
  forceListBV8 ((dk.drop 3104).take 32) fun hPk =>
  forceSplitBV8 32 (fastSha3_512 (m' ++ hPk)) fun kBar' rRest =>
  forceListBV8 rRest fun r' =>
  match fastIndCpaEncrypt4 ((dk.drop 1536).take 1568) m' r' maxBlocks with
  | none => none
  | some (c1', c2') =>
  forceListBV8 (fastSha3_256 ct1568) fun hCt =>
  if ct1568 == c1' ++ c2' then
    some (fastShake256 (kBar' ++ hCt) 32)
  else
    forceListBV8 ((dk.drop 3136).take 32) fun z =>
    forceListBV8 (fastShake256 (z ++ ct1568) 32) fun kRejPre =>
    some (fastShake256 (kRejPre ++ hCt) 32)

/-- 4. Closure-free bounded FIPS 203 incremental ML-KEM-768 `from_seed` (`kp [2400B]`), matching
`(mlkem768Incremental.keyPair seed).toList` and `Mlkem768FromSeedTerminates`. -/
@[expose] def fastMlkem768FromSeed (seed : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8)) :=
  forceListBV8 (seed.take 32) fun d =>
  forceListBV8 ((seed.drop 32).take 32) fun z =>
  forceSplitBV8 32 (fastSha3_512 (d ++ [3#8])) fun rho sigmaRest =>
  forceListBV8 sigmaRest fun sigma =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [0#8]) 128))) fun s0 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [1#8]) 128))) fun s1 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [2#8]) 128))) fun s2 =>
  match fastRowDot3 (rho ++ [0#8, 0#8]) (rho ++ [1#8, 0#8]) (rho ++ [2#8, 0#8])
      s0 s1 s2 maxBlocks with
  | none => none
  | some d0 =>
  let pk0 := fastByteEncode 12 (fastPolyAdd d0
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [3#8]) 128))))
  match fastRowDot3 (rho ++ [0#8, 1#8]) (rho ++ [1#8, 1#8]) (rho ++ [2#8, 1#8])
      s0 s1 s2 maxBlocks with
  | none => none
  | some d1 =>
  let pk1 := fastByteEncode 12 (fastPolyAdd d1
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [4#8]) 128))))
  match fastRowDot3 (rho ++ [0#8, 2#8]) (rho ++ [1#8, 2#8]) (rho ++ [2#8, 2#8])
      s0 s1 s2 maxBlocks with
  | none => none
  | some d2 =>
  let pk2 := fastByteEncode 12 (fastPolyAdd d2
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (sigma ++ [5#8]) 128))))
  forceListBV8 (pk0 ++ pk1 ++ pk2 ++ rho) fun pk =>
  let hPk := fastSha3_256 pk
  let dkPke := fastByteEncode 12 s0 ++ fastByteEncode 12 s1 ++ fastByteEncode 12 s2
  some (dkPke ++ pk ++ hPk ++ z)

/-- 5. Closure-free bounded FIPS 203 incremental ML-KEM-768 `encapsulate1`, returning `some none`
on short `< 64`-byte headers and `some (some (ct1 [960B], es [2080B], ss [32B]))` on valid headers,
matching `mlkem768Encaps1With sampleNtt` / `mlkem768Incremental.encaps1` and
`Mlkem768Encaps1Terminates`. -/
@[expose] def fastMlkem768Encaps1 (hdr rand : List (BitVec 8)) (maxBlocks : Nat) :
    Option (Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))) :=
  if Nat.blt hdr.length 64 then some none else
  forceListBV8 (hdr.take 32) fun seed =>
  forceListBV8 ((hdr.drop 32).take 32) fun pkHash =>
  forceListBV8 (rand.take 32) fun m =>
  forceSplitBV8 32 (fastSha3_512 (m ++ pkHash)) fun ss coinsRest =>
  forceListBV8 coinsRest fun coins =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins ++ [0#8]) 128))) fun r0 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins ++ [1#8]) 128))) fun r1 =>
  forcePTree (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (coins ++ [2#8]) 128))) fun r2 =>
  match fastRowDot3 (seed ++ [0#8, 0#8]) (seed ++ [0#8, 1#8]) (seed ++ [0#8, 2#8])
      r0 r1 r2 maxBlocks with
  | none => none
  | some d0 =>
  let ct1_0 := fastCompressAndEncode 10 (fastPolyAdd (fastPolyInvNtt d0)
    (fastSamplePolyCbd2 (fastShake256 (coins ++ [3#8]) 128)))
  match fastRowDot3 (seed ++ [1#8, 0#8]) (seed ++ [1#8, 1#8]) (seed ++ [1#8, 2#8])
      r0 r1 r2 maxBlocks with
  | none => none
  | some d1 =>
  let ct1_1 := fastCompressAndEncode 10 (fastPolyAdd (fastPolyInvNtt d1)
    (fastSamplePolyCbd2 (fastShake256 (coins ++ [4#8]) 128)))
  match fastRowDot3 (seed ++ [2#8, 0#8]) (seed ++ [2#8, 1#8]) (seed ++ [2#8, 2#8])
      r0 r1 r2 maxBlocks with
  | none => none
  | some d2 =>
  let ct1_2 := fastCompressAndEncode 10 (fastPolyAdd (fastPolyInvNtt d2)
    (fastSamplePolyCbd2 (fastShake256 (coins ++ [5#8]) 128)))
  let e2 := fastSamplePolyCbd2 (fastShake256 (coins ++ [6#8]) 128)
  let ct1 := ct1_0 ++ ct1_1 ++ ct1_2
  let es := fastPolyToCenteredI16Bytes r0 ++ fastPolyToCenteredI16Bytes r1 ++
    fastPolyToCenteredI16Bytes r2 ++ fastPolyToCenteredI16Bytes e2 ++ m
  some (some (ct1, es, ss))

/-- 6. Closure-free bounded FIPS 203 incremental ML-KEM-768 `decapsulate_compressed_key`
(`ss [32B]`), matching `(mlkem768Incremental.decaps dk ct1 ct2).toList` and
`Mlkem768DecapsTerminates`. -/
@[expose] def fastMlkem768Decaps (dk ct1 ct2 : List (BitVec 8)) (maxBlocks : Nat) :
    Option (List (BitVec 8)) :=
  forceListBV8 (ct1.take 960 ++ ct2.take 128) fun ct =>
  forceListBV8 (fastIndCpaDecrypt3 (dk.take 1152) ct) fun m' =>
  forceListBV8 ((dk.drop 2336).take 32) fun hPk =>
  forceSplitBV8 32 (fastSha3_512 (m' ++ hPk)) fun kGood rRest =>
  forceListBV8 rRest fun r' =>
  match fastIndCpaEncrypt3 ((dk.drop 1152).take 1184) m' r' maxBlocks with
  | none => none
  | some (c1', c2') =>
  if ct == c1' ++ c2' then
    some kGood
  else
    forceListBV8 ((dk.drop 2368).take 32) fun z =>
    some (fastShake256 (z ++ ct) 32)

/-! ## 4. Helper Lemmas (Combinators, Lengths, `Array.ofFn`, `toByteVec`, Matrix Witnesses) -/

local macro "step_some" h:ident x:ident hx:ident : tactic =>
  `(tactic| (split at $h:ident; (focus nomatch $h:ident); rename_i $x:ident $hx:ident))

local macro "step_some2" h:ident x:ident y:ident hx:ident : tactic =>
  `(tactic| (split at $h:ident; (focus nomatch $h:ident); rename_i $x:ident $y:ident $hx:ident))

private theorem forceSplitBV8Aux_eq {α : Type} :
    ∀ (n : Nat) (bs acc : List (BitVec 8)) (k : List (BitVec 8) → List (BitVec 8) → α),
      forceSplitBV8Aux n bs acc k = k (acc.reverse ++ bs.take n) (bs.drop n)
  | 0, _, _, _ | _ + 1, [], _, _ => by simp [forceSplitBV8Aux]
  | n + 1, b :: bs, acc, k => by
    unfold forceSplitBV8Aux
    rw [forceNat_eq, forceSplitBV8Aux_eq n bs,
      show BitVec.ofNat 8 b.toNat = b from
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])]
    simp [List.reverse_cons, List.append_assoc]

private theorem forceSplitBV8_eq {α : Type} (n : Nat) (bs : List (BitVec 8))
    (k : List (BitVec 8) → List (BitVec 8) → α) :
    forceSplitBV8 n bs k = k (bs.take n) (bs.drop n) :=
  forceSplitBV8Aux_eq n bs [] k

private theorem padTakeBytes_length :
    ∀ (n : Nat) (bs : List (BitVec 8)), (padTakeBytes n bs).length = n
  | 0, _ => rfl
  | n + 1, [] => by simp [padTakeBytes, padTakeBytes_length n []]
  | n + 1, _ :: bs => by simp [padTakeBytes, padTakeBytes_length n bs]

private theorem padTakeBytes_eq_toByteVec :
    ∀ (n : Nat) (bs : List (BitVec 8)), padTakeBytes n bs = (toByteVec n bs).toList
  | 0, _ => rfl
  | n + 1, [] => by
    unfold padTakeBytes toByteVec; rw [padTakeBytes_eq_toByteVec n []]
    unfold toByteVec; simp [List.range_succ_eq_map, List.map_map]
  | n + 1, _ :: bs => by
    unfold padTakeBytes toByteVec; rw [padTakeBytes_eq_toByteVec n bs]
    unfold toByteVec; simp [List.range_succ_eq_map, List.map_map]

private theorem toByteVec_toList_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  change ((List.range n).map fun i => bs.getD i 0#8) = bs
  apply List.ext_getElem
  · simp [h]
  · intro i _ h2; simp [List.getD_eq_getElem?_getD, h2]

private theorem ptreeOfListCPS_eq {α : Type} :
    ∀ (d : Nat) (xs : List Nat) (k : PTree → List Nat → α),
      ptreeOfListCPS d xs k = k (PTree.ofListAux d xs).1 (PTree.ofListAux d xs).2
  | 0, [], _ => rfl
  | 0, _ :: _, _ => by simp [ptreeOfListCPS, PTree.ofListAux, forceNat_eq, FastNtt.forceNat_eq]
  | d + 1, xs, k => by
    unfold ptreeOfListCPS PTree.ofListAux; rw [ptreeOfListCPS_eq d xs]
    rcases PTree.ofListAux d xs with ⟨l, xs1⟩; exact ptreeOfListCPS_eq d xs1 _

private theorem fastSampleNttPTree_sound {seed34 : List (BitVec 8)} {maxBlocks : Nat} {t : PTree}
    (h : fastSampleNttPTree seed34 maxBlocks = some t) :
    Shake128SeedTerminates seed34 ∧ t.IsDepth 8 ∧ t.toPoly = sampleNtt seed34 := by
  unfold fastSampleNttPTree at h
  step_some h xs hS
  rw [ptreeOfListCPS_eq] at h; injection h with ht; subst ht
  obtain ⟨hterm, heq, hlen⟩ := fastSampleNttBounded_sound hS
  refine ⟨hterm, PTree.ofList_isDepth xs, ?_⟩
  rw [heq]; unfold PTree.toPoly
  rw [show (PTree.ofListAux 8 xs).1 = PTree.ofList xs from rfl, PTree.toList_ofList_of_length hlen]

private theorem fastRowDot3_sound {s0 s1 s2 : List (BitVec 8)} {v0 v1 v2 : PTree}
    {maxBlocks : Nat} {dot : PTree}
    (hv0 : v0.IsDepth 8) (hv1 : v1.IsDepth 8) (hv2 : v2.IsDepth 8)
    (h : fastRowDot3 s0 s1 s2 v0 v1 v2 maxBlocks = some dot) :
    Shake128SeedTerminates s0 ∧ Shake128SeedTerminates s1 ∧ Shake128SeedTerminates s2 ∧
    dot.IsDepth 8 ∧
    dot.toPoly = vecDotNtt 3 #[sampleNtt s0, sampleNtt s1, sampleNtt s2]
      #[v0.toPoly, v1.toPoly, v2.toPoly] := by
  unfold fastRowDot3 at h
  step_some h a0 h0; step_some h a1 h1; step_some h a2 h2
  injection h with hdot; subst hdot
  obtain ⟨ht0, hd0, heq0⟩ := fastSampleNttPTree_sound h0
  obtain ⟨ht1, hd1, heq1⟩ := fastSampleNttPTree_sound h1
  obtain ⟨ht2, hd2, heq2⟩ := fastSampleNttPTree_sound h2
  refine ⟨ht0, ht1, ht2, fastVecDotNtt3_isDepth hd0 hd1 hd2 hv0 hv1 hv2, ?_⟩
  rw [fastVecDotNtt3_eq hd0 hd1 hd2 hv0 hv1 hv2, heq0, heq1, heq2]

private theorem fastRowDot4_sound {s0 s1 s2 s3 : List (BitVec 8)} {v0 v1 v2 v3 : PTree}
    {maxBlocks : Nat} {dot : PTree}
    (hv0 : v0.IsDepth 8) (hv1 : v1.IsDepth 8) (hv2 : v2.IsDepth 8) (hv3 : v3.IsDepth 8)
    (h : fastRowDot4 s0 s1 s2 s3 v0 v1 v2 v3 maxBlocks = some dot) :
    Shake128SeedTerminates s0 ∧ Shake128SeedTerminates s1 ∧
    Shake128SeedTerminates s2 ∧ Shake128SeedTerminates s3 ∧
    dot.IsDepth 8 ∧
    dot.toPoly = vecDotNtt 4 #[sampleNtt s0, sampleNtt s1, sampleNtt s2, sampleNtt s3]
      #[v0.toPoly, v1.toPoly, v2.toPoly, v3.toPoly] := by
  unfold fastRowDot4 at h
  step_some h a0 h0; step_some h a1 h1; step_some h a2 h2; step_some h a3 h3
  injection h with hdot; subst hdot
  obtain ⟨ht0, hd0, heq0⟩ := fastSampleNttPTree_sound h0
  obtain ⟨ht1, hd1, heq1⟩ := fastSampleNttPTree_sound h1
  obtain ⟨ht2, hd2, heq2⟩ := fastSampleNttPTree_sound h2
  obtain ⟨ht3, hd3, heq3⟩ := fastSampleNttPTree_sound h3
  refine ⟨ht0, ht1, ht2, ht3, fastVecDotNtt4_isDepth hd0 hd1 hd2 hd3 hv0 hv1 hv2 hv3, ?_⟩
  rw [fastVecDotNtt4_eq hd0 hd1 hd2 hd3 hv0 hv1 hv2 hv3, heq0, heq1, heq2, heq3]

private theorem shake128MatrixTerminates3_of_9 {rho : List (BitVec 8)}
    (hr : rho.take 32 = rho)
    (h00 : Shake128SeedTerminates (rho ++ [0#8, 0#8]))
    (h01 : Shake128SeedTerminates (rho ++ [0#8, 1#8]))
    (h02 : Shake128SeedTerminates (rho ++ [0#8, 2#8]))
    (h10 : Shake128SeedTerminates (rho ++ [1#8, 0#8]))
    (h11 : Shake128SeedTerminates (rho ++ [1#8, 1#8]))
    (h12 : Shake128SeedTerminates (rho ++ [1#8, 2#8]))
    (h20 : Shake128SeedTerminates (rho ++ [2#8, 0#8]))
    (h21 : Shake128SeedTerminates (rho ++ [2#8, 1#8]))
    (h22 : Shake128SeedTerminates (rho ++ [2#8, 2#8])) :
    Shake128MatrixTerminates rho 3 := by
  intro i j hi hj; rw [hr]
  match i, j with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22
  | _ + 3, _ | _, _ + 3 => omega

private theorem shake128MatrixTerminates4_of_16 {rho : List (BitVec 8)}
    (hr : rho.take 32 = rho)
    (h00 : Shake128SeedTerminates (rho ++ [0#8, 0#8]))
    (h01 : Shake128SeedTerminates (rho ++ [0#8, 1#8]))
    (h02 : Shake128SeedTerminates (rho ++ [0#8, 2#8]))
    (h03 : Shake128SeedTerminates (rho ++ [0#8, 3#8]))
    (h10 : Shake128SeedTerminates (rho ++ [1#8, 0#8]))
    (h11 : Shake128SeedTerminates (rho ++ [1#8, 1#8]))
    (h12 : Shake128SeedTerminates (rho ++ [1#8, 2#8]))
    (h13 : Shake128SeedTerminates (rho ++ [1#8, 3#8]))
    (h20 : Shake128SeedTerminates (rho ++ [2#8, 0#8]))
    (h21 : Shake128SeedTerminates (rho ++ [2#8, 1#8]))
    (h22 : Shake128SeedTerminates (rho ++ [2#8, 2#8]))
    (h23 : Shake128SeedTerminates (rho ++ [2#8, 3#8]))
    (h30 : Shake128SeedTerminates (rho ++ [3#8, 0#8]))
    (h31 : Shake128SeedTerminates (rho ++ [3#8, 1#8]))
    (h32 : Shake128SeedTerminates (rho ++ [3#8, 2#8]))
    (h33 : Shake128SeedTerminates (rho ++ [3#8, 3#8])) :
    Shake128MatrixTerminates rho 4 := by
  intro i j hi hj; rw [hr]
  match i, j with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12 | 1, 3 => exact h13
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22 | 2, 3 => exact h23
  | 3, 0 => exact h30 | 3, 1 => exact h31 | 3, 2 => exact h32 | 3, 3 => exact h33
  | _ + 4, _ | _, _ + 4 => omega

private theorem drop_take_subslice {α : Type} (xs : List α) {a b c : Nat} (h : a + b ≤ c) :
    ((xs.take c).drop a).take b = (xs.drop a).take b := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem sha3_256List_length (msg : List (BitVec 8)) : (sha3_256List msg).length = 32 := by
  unfold sha3_256List CryptoGames.SHA3.keccakSponge; simp

private theorem sha3_512List_length (msg : List (BitVec 8)) : (sha3_512List msg).length = 64 := by
  unfold sha3_512List CryptoGames.SHA3.keccakSponge; simp

private theorem sha3_512List_drop32_take32 (msg : List (BitVec 8)) :
    ((sha3_512List msg).drop 32).take 32 = (sha3_512List msg).drop 32 :=
  List.take_of_length_le (by rw [List.length_drop, sha3_512List_length]; decide)

private theorem shake256List_32_length (msg : List (BitVec 8)) :
    (shake256List 32 msg).length = 32 := by
  unfold shake256List CryptoGames.SHA3.keccakSponge; simp

private theorem byteEncode_length (d : Nat) (f : Poly) : (byteEncode d f).length = 32 * d := by
  unfold byteEncode bitsToBytes; simp; omega

private theorem compressAndEncode_length (d : Nat) (f : Poly) :
    (compressAndEncode d f).length = 32 * d :=
  byteEncode_length d _

private theorem polyToCenteredI16Bytes_length (p : Poly) :
    (polyToCenteredI16Bytes p).length = 512 := by
  unfold polyToCenteredI16Bytes; rw [List.length_flatten, List.map_map]
  have hmap : ((List.range 256).map (List.length ∘ fun i =>
      let c := p.getD i 0 % CryptoGames.MLKEM.mlkemQ
      let w : BitVec 16 := BitVec.ofInt 16 (if c ≤ 1664 then (c : Int) else (c : Int) - 3329)
      [w.truncate 8, (w >>> 8).truncate 8])) = List.replicate 256 2 := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp only [List.getElem_map, List.getElem_replicate, Function.comp]; rfl
  rw [hmap]; list_sum_solve

private theorem array_ofFn3_eq {α : Type} (f : Fin 3 → α) : Array.ofFn f = #[f 0, f 1, f 2] := by
  apply Array.ext; · simp
  · intro i h1 _; have hi : i < 3 := by simpa using h1
    match i, hi with | 0, _ | 1, _ | 2, _ => rfl

private theorem array_ofFn4_eq {α : Type} (f : Fin 4 → α) :
    Array.ofFn f = #[f 0, f 1, f 2, f 3] := by
  apply Array.ext; · simp
  · intro i h1 _; have hi : i < 4 := by simpa using h1
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem array3_getD_0 {α : Type} (x0 x1 x2 d : α) : (#[x0, x1, x2]).getD 0 d = x0 := rfl
private theorem array3_getD_1 {α : Type} (x0 x1 x2 d : α) : (#[x0, x1, x2]).getD 1 d = x1 := rfl
private theorem array3_getD_2 {α : Type} (x0 x1 x2 d : α) : (#[x0, x1, x2]).getD 2 d = x2 := rfl
private theorem array3_map {α β : Type} (g : α → β) (x0 x1 x2 : α) :
    (#[x0, x1, x2]).map g = #[g x0, g x1, g x2] := by simp
private theorem array4_map {α β : Type} (g : α → β) (x0 x1 x2 x3 : α) :
    (#[x0, x1, x2, x3]).map g = #[g x0, g x1, g x2, g x3] := by simp
private theorem array4_getD_0 {α : Type} (x0 x1 x2 x3 d : α) :
    (#[x0, x1, x2, x3]).getD 0 d = x0 := rfl
private theorem array4_getD_1 {α : Type} (x0 x1 x2 x3 d : α) :
    (#[x0, x1, x2, x3]).getD 1 d = x1 := rfl
private theorem array4_getD_2 {α : Type} (x0 x1 x2 x3 d : α) :
    (#[x0, x1, x2, x3]).getD 2 d = x2 := rfl
private theorem array4_getD_3 {α : Type} (x0 x1 x2 x3 d : α) :
    (#[x0, x1, x2, x3]).getD 3 d = x3 := rfl

/-! ## 5. IND-CPA Building-Block Soundness Proofs (`K = 3` and `K = 4`) -/

section SoundnessProofs

attribute [local irreducible]
  fastSha3_256 fastSha3_512 fastShake256 fastSampleNttPTree fastRowDot3 fastRowDot4
  fastPolyNtt fastPolyInvNtt fastPolyAdd fastPolySub fastVecDotNtt3 fastVecDotNtt4
  fastByteEncode fastByteDecode fastCompressAndEncode fastDecodeAndDecompress
  fastSamplePolyCbd2 fastPolyToCenteredI16Bytes
  sha3_256List sha3_512List shake256List sampleNtt
  polyNtt polyInvNtt polyAdd polySub vecDotNtt
  byteEncode byteDecodeMod compressAndEncode decodeAndDecompress
  samplePolyCbd2 polyToCenteredI16Bytes

private theorem fastCbd_eq (seed : List (BitVec 8)) (b : BitVec 8) :
    (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128)).toPoly =
      samplePolyCbd2 (shake256List 128 (seed ++ [b])) := by
  rw [fastSamplePolyCbd2_eq, fastShake256_eq]

private theorem fastCbdNtt_isDepth (seed : List (BitVec 8)) (b : BitVec 8) :
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128))).IsDepth 8 :=
  fastPolyNtt_isDepth (fastSamplePolyCbd2_isDepth _)

private theorem fastCbdNtt_eq (seed : List (BitVec 8)) (b : BitVec 8) :
    (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128))).toPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (seed ++ [b]))) := by
  rw [fastPolyNtt_eq (fastSamplePolyCbd2_isDepth _), fastCbd_eq]

private theorem fastDecodeNtt_isDepth (d : Nat) (bs : List (BitVec 8)) :
    (fastPolyNtt (fastDecodeAndDecompress d bs)).IsDepth 8 :=
  fastPolyNtt_isDepth (fastDecodeAndDecompress_isDepth d bs)

private theorem fastDecodeNtt_eq (d : Nat) (bs : List (BitVec 8)) :
    (fastPolyNtt (fastDecodeAndDecompress d bs)).toPoly = polyNtt (decodeAndDecompress d bs) := by
  rw [fastPolyNtt_eq (fastDecodeAndDecompress_isDepth d bs), fastDecodeAndDecompress_eq]

local macro "prove_depth" : tactic =>
  `(tactic| repeat first
    | assumption
    | exact fastByteDecode_isDepth _ _
    | exact fastDecodeNtt_isDepth _ _
    | exact fastCbdNtt_isDepth _ _
    | exact fastSamplePolyCbd2_isDepth _
    | exact fastDecodeAndDecompress_isDepth _ _
    | apply fastPolyAdd_isDepth
    | apply fastPolySub_isDepth
    | apply fastPolyInvNtt_isDepth
    | apply fastVecDotNtt3_isDepth
    | apply fastVecDotNtt4_isDepth)

private theorem fastEncodeDotCbd_eq {d : PTree} (hd : d.IsDepth 8)
    (seed : List (BitVec 8)) (b : BitVec 8) :
    fastByteEncode 12
        (fastPolyAdd d (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128)))) =
      byteEncode 12
        (polyAdd d.toPoly (polyNtt (samplePolyCbd2 (shake256List 128 (seed ++ [b]))))) := by
  rw [fastByteEncode_eq 12 (by prove_depth), fastPolyAdd_eq hd (by prove_depth), fastCbdNtt_eq]

private theorem fastEncodeDotCbd_length {d : PTree} (hd : d.IsDepth 8)
    (seed : List (BitVec 8)) (b : BitVec 8) :
    (fastByteEncode 12
        (fastPolyAdd d (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128))))).length =
      384 := by
  rw [fastEncodeDotCbd_eq hd, byteEncode_length]

private theorem fastEncodeCbdNtt_eq (seed : List (BitVec 8)) (b : BitVec 8) :
    fastByteEncode 12 (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128))) =
      byteEncode 12 (polyNtt (samplePolyCbd2 (shake256List 128 (seed ++ [b])))) := by
  rw [fastByteEncode_eq 12 (by prove_depth), fastCbdNtt_eq]

private theorem fastEncodeCbdNtt_length (seed : List (BitVec 8)) (b : BitVec 8) :
    (fastByteEncode 12 (fastPolyNtt (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128)))).length =
      384 := by
  rw [fastEncodeCbdNtt_eq, byteEncode_length]

private theorem fastCompressDotCbd_eq (du : Nat) {d : PTree} (hd : d.IsDepth 8)
    (seed : List (BitVec 8)) (b : BitVec 8) :
    fastCompressAndEncode du
        (fastPolyAdd (fastPolyInvNtt d) (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128))) =
      compressAndEncode du
        (polyAdd (polyInvNtt d.toPoly) (samplePolyCbd2 (shake256List 128 (seed ++ [b])))) := by
  rw [fastCompressAndEncode_eq du (by prove_depth),
    fastPolyAdd_eq (by prove_depth) (by prove_depth), fastPolyInvNtt_eq hd, fastCbd_eq]

private theorem fastCompressDotCbd_length (du : Nat) {d : PTree} (hd : d.IsDepth 8)
    (seed : List (BitVec 8)) (b : BitVec 8) :
    (fastCompressAndEncode du
        (fastPolyAdd (fastPolyInvNtt d)
          (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128)))).length = 32 * du := by
  rw [fastCompressDotCbd_eq du hd, compressAndEncode_length]

private theorem fastCompressV_eq (dv : Nat) {vdot : PTree} (hv : vdot.IsDepth 8)
    (seed m : List (BitVec 8)) (b : BitVec 8) :
    fastCompressAndEncode dv
        (fastPolyAdd (fastPolyAdd (fastPolyInvNtt vdot)
          (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128)))
          (fastDecodeAndDecompress 1 (m.take 32))) =
      compressAndEncode dv
        (polyAdd (polyAdd (polyInvNtt vdot.toPoly)
          (samplePolyCbd2 (shake256List 128 (seed ++ [b]))))
          (decodeAndDecompress 1 (m.take 32))) := by
  rw [fastCompressAndEncode_eq dv (by prove_depth),
    fastPolyAdd_eq (by prove_depth) (by prove_depth),
    fastPolyAdd_eq (by prove_depth) (by prove_depth),
    fastPolyInvNtt_eq hv, fastCbd_eq, fastDecodeAndDecompress_eq]

private theorem fastCompressV_length (dv : Nat) {vdot : PTree} (hv : vdot.IsDepth 8)
    (seed m : List (BitVec 8)) (b : BitVec 8) :
    (fastCompressAndEncode dv
        (fastPolyAdd (fastPolyAdd (fastPolyInvNtt vdot)
          (fastSamplePolyCbd2 (fastShake256 (seed ++ [b]) 128)))
          (fastDecodeAndDecompress 1 (m.take 32)))).length = 32 * dv := by
  rw [fastCompressV_eq dv hv, compressAndEncode_length]

private theorem fastIndCpaDecrypt4_eq (skPke ct : List (BitVec 8)) :
    fastIndCpaDecrypt4 skPke ct = indCpaDecrypt 4 11 5 skPke ct := by
  unfold fastIndCpaDecrypt4 indCpaDecrypt
  rw [fastCompressAndEncode_eq 1 (by prove_depth),
    fastPolySub_eq (by prove_depth) (by prove_depth),
    fastPolyInvNtt_eq (by prove_depth),
    fastVecDotNtt4_eq (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth)
      (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth)]
  simp only [fastByteDecode_eq, fastDecodeNtt_eq, fastDecodeAndDecompress_eq,
    array_ofFn4_eq, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, List.drop_zero]

private theorem fastIndCpaEncrypt4_sound {pk m coins : List (BitVec 8)} {maxBlocks : Nat}
    {c1 c2 : List (BitVec 8)}
    (h : fastIndCpaEncrypt4 pk m coins maxBlocks = some (c1, c2)) :
    Shake128MatrixTerminates ((pk.drop 1536).take 32) 4 ∧
    (let res := indCpaEncryptWith sampleNtt 4 11 5 pk m coins
     c1 = res.1 ∧ c2 = res.2.1) ∧
    c1.length = 1408 ∧ c2.length = 160 := by
  unfold fastIndCpaEncrypt4 at h
  simp only [forceListBV8_eq, forcePTree_eq] at h
  set coins32 := coins.take 32; set rho := (pk.drop 1536).take 32
  step_some h d0 h0; step_some h d1 h1; step_some h d2 h2; step_some h d3 h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hc1, hc2⟩
  obtain ⟨t00, t01, t02, t03, hd0, heq0⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h0
  obtain ⟨t10, t11, t12, t13, hd1, heq1⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h1
  obtain ⟨t20, t21, t22, t23, hd2, heq2⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h2
  obtain ⟨t30, t31, t32, t33, hd3, heq3⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h3
  refine ⟨shake128MatrixTerminates4_of_16 (by simp only [rho, List.take_take, Nat.min_self])
      t00 t01 t02 t03 t10 t11 t12 t13 t20 t21 t22 t23 t30 t31 t32 t33, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hc1, fastCompressDotCbd_eq 11 hd0, fastCompressDotCbd_eq 11 hd1,
      fastCompressDotCbd_eq 11 hd2, fastCompressDotCbd_eq 11 hd3, heq0, heq1, heq2, heq3]
    unfold indCpaEncryptWith sampleMatrixWith sampleVecCbd2
    simp only [fastCbdNtt_eq, show List.range 4 = [0, 1, 2, 3] from rfl,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      array_ofFn4_eq, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      array4_map, array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3,
      List.append_assoc, List.take_take, Nat.min_self]; rfl
  · rw [← hc2, fastCompressV_eq 5 (by prove_depth),
      fastVecDotNtt4_eq (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth)
        (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth)]
    unfold indCpaEncryptWith sampleVecCbd2
    simp only [fastByteDecode_eq, fastCbdNtt_eq, array_ofFn4_eq, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).val = 3 from rfl, array4_map, Nat.mul_zero, Nat.mul_one,
      List.drop_zero]; rfl
  · rw [← hc1, List.length_append, List.length_append, List.length_append,
      fastCompressDotCbd_length 11 hd0, fastCompressDotCbd_length 11 hd1,
      fastCompressDotCbd_length 11 hd2, fastCompressDotCbd_length 11 hd3]
  · rw [← hc2, fastCompressV_length 5 (by prove_depth)]

private theorem fastIndCpaDecrypt3_eq (skPke ct : List (BitVec 8)) :
    fastIndCpaDecrypt3 skPke ct = indCpaDecrypt 3 10 4 skPke ct := by
  unfold fastIndCpaDecrypt3 indCpaDecrypt
  rw [fastCompressAndEncode_eq 1 (by prove_depth),
    fastPolySub_eq (by prove_depth) (by prove_depth),
    fastPolyInvNtt_eq (by prove_depth),
    fastVecDotNtt3_eq (by prove_depth) (by prove_depth) (by prove_depth)
      (by prove_depth) (by prove_depth) (by prove_depth)]
  simp only [fastByteDecode_eq, fastDecodeNtt_eq, fastDecodeAndDecompress_eq,
    array_ofFn3_eq, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, List.drop_zero]

private theorem fastIndCpaEncrypt3_sound {pk m coins : List (BitVec 8)} {maxBlocks : Nat}
    {c1 c2 : List (BitVec 8)}
    (h : fastIndCpaEncrypt3 pk m coins maxBlocks = some (c1, c2)) :
    Shake128MatrixTerminates ((pk.drop 1152).take 32) 3 ∧
    (let res := indCpaEncryptWith sampleNtt 3 10 4 pk m coins
     c1 = res.1 ∧ c2 = res.2.1) ∧
    c1.length = 960 ∧ c2.length = 128 := by
  unfold fastIndCpaEncrypt3 at h
  simp only [forceListBV8_eq, forcePTree_eq] at h
  set coins32 := coins.take 32; set rho := (pk.drop 1152).take 32
  step_some h d0 h0; step_some h d1 h1; step_some h d2 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hc1, hc2⟩
  obtain ⟨t00, t01, t02, hd0, heq0⟩ :=
    fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h0
  obtain ⟨t10, t11, t12, hd1, heq1⟩ :=
    fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h1
  obtain ⟨t20, t21, t22, hd2, heq2⟩ :=
    fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h2
  refine ⟨shake128MatrixTerminates3_of_9 (by simp only [rho, List.take_take, Nat.min_self])
      t00 t01 t02 t10 t11 t12 t20 t21 t22, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hc1, fastCompressDotCbd_eq 10 hd0, fastCompressDotCbd_eq 10 hd1,
      fastCompressDotCbd_eq 10 hd2, heq0, heq1, heq2]
    unfold indCpaEncryptWith sampleMatrixWith sampleVecCbd2
    simp only [fastCbdNtt_eq, show List.range 3 = [0, 1, 2] from rfl,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      array_ofFn3_eq, Fin.val_zero, Fin.val_one, Fin.val_two, array3_map,
      array3_getD_0, array3_getD_1, array3_getD_2, List.append_assoc, List.take_take, Nat.min_self]
    rfl
  · rw [← hc2, fastCompressV_eq 4 (by prove_depth),
      fastVecDotNtt3_eq (by prove_depth) (by prove_depth) (by prove_depth)
        (by prove_depth) (by prove_depth) (by prove_depth)]
    unfold indCpaEncryptWith sampleVecCbd2
    simp only [fastByteDecode_eq, fastCbdNtt_eq, array_ofFn3_eq, Fin.val_zero, Fin.val_one,
      Fin.val_two, array3_map, Nat.mul_zero, Nat.mul_one, List.drop_zero]; rfl
  · rw [← hc1, List.length_append, List.length_append,
      fastCompressDotCbd_length 10 hd0, fastCompressDotCbd_length 10 hd1,
      fastCompressDotCbd_length 10 hd2]
  · rw [← hc2, fastCompressV_length 4 (by prove_depth)]

/-! ## 6. Top-Level Soundness Proofs for All 6 Operations (`0 sorry`) -/

private theorem fastKyber1024KeyPair_sound {seed : List (BitVec 8)} {maxBlocks : Nat}
    {pk sk : List (BitVec 8)}
    (h : fastKyber1024KeyPair seed maxBlocks = some (pk, sk)) :
    Kyber1024KeyGenTerminates (toByteVec 64 seed) ∧
    kyber1024KeyPair seed = (pk, sk) ∧
    pk.length = 1568 ∧ sk.length = 3168 := by
  unfold fastKyber1024KeyPair at h
  simp only [forceSplitBV8_eq, forceListBV8_eq, forcePTree_eq, fastSha3_512_eq] at h
  set seed64 := padTakeBytes 64 seed
  have hseed64_eq : seed64 = (toByteVec 64 seed).toList := padTakeBytes_eq_toByteVec 64 seed
  have hseed64_len : seed64.length = 64 := padTakeBytes_length 64 seed
  set d := seed64.take 32; set z := seed64.drop 32
  have hz_take : (seed64.drop 32).take 32 = z := by apply List.take_of_length_le; simp [hseed64_len]
  have hz_len : z.length = 32 := by simp [z, hseed64_len]
  set g := sha3_512List d; set rho := g.take 32; set sigma := g.drop 32
  have hrho_len : rho.length = 32 := by simp [rho, g, sha3_512List_length]
  step_some h d0 h0; step_some h d1 h1; step_some h d2 h2; step_some h d3 h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hpk, hsk⟩
  obtain ⟨t00, t10, t20, t30, hd0, heq0⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h0
  obtain ⟨t01, t11, t21, t31, hd1, heq1⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h1
  obtain ⟨t02, t12, t22, t32, hd2, heq2⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h2
  obtain ⟨t03, t13, t23, t33, hd3, heq3⟩ :=
    fastRowDot4_sound (by prove_depth) (by prove_depth) (by prove_depth) (by prove_depth) h3
  have hterm : Kyber1024KeyGenTerminates (toByteVec 64 seed) := by
    unfold Kyber1024KeyGenTerminates; rw [← hseed64_eq]
    exact shake128MatrixTerminates4_of_16 (by simp only [List.take_take, Nat.min_self])
      t00 t01 t02 t03 t10 t11 t12 t13 t20 t21 t22 t23 t30 t31 t32 t33
  have hpk_eq : pk = (kyber1024KeyPairWith sampleNtt seed64).1 := by
    rw [← hpk, fastEncodeDotCbd_eq hd0, fastEncodeDotCbd_eq hd1, fastEncodeDotCbd_eq hd2,
      fastEncodeDotCbd_eq hd3, heq0, heq1, heq2, heq3]
    unfold kyber1024KeyPairWith sampleMatrixWith sampleVecCbd2
    simp only [fastCbdNtt_eq, show List.range 4 = [0, 1, 2, 3] from rfl,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      array_ofFn4_eq, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      array4_map, array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3,
      List.append_assoc, List.take_take, Nat.min_self, sha3_512List_drop32_take32]; rfl
  have hpk_len : pk.length = 1568 := by
    rw [← hpk, List.length_append, List.length_append, List.length_append, List.length_append,
      fastEncodeDotCbd_length hd0, fastEncodeDotCbd_length hd1,
      fastEncodeDotCbd_length hd2, fastEncodeDotCbd_length hd3, hrho_len]
  have hsk_eq : sk = (kyber1024KeyPairWith sampleNtt seed64).2 := by
    rw [← hsk, hpk, fastSha3_256_eq, hpk_eq]
    unfold kyber1024KeyPairWith sampleVecCbd2
    simp only [fastEncodeCbdNtt_eq, show List.range 4 = [0, 1, 2, 3] from rfl,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      array_ofFn4_eq, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      array4_map, array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3,
      List.append_assoc, sha3_512List_drop32_take32, hz_take]; rfl
  have hsk_len : sk.length = 3168 := by
    rw [← hsk, hpk, fastSha3_256_eq]
    simp only [List.length_append, fastEncodeCbdNtt_length, hpk_len, sha3_256List_length, hz_len]
  refine ⟨hterm, ?_, hpk_len, hsk_len⟩
  unfold kyber1024KeyPair; rw [← hseed64_eq]; dsimp only
  rw [← hpk_eq, ← hsk_eq, toByteVec_toList_of_length hpk_len, toByteVec_toList_of_length hsk_len]

/-- 1. Caller-aligned soundness of `fastKyber1024KeyPair` for `seed : List.Vector (BitVec 8) 64`
(directly matching `KyberKeyGenDefs.kyberKeyGenCallSpec`). -/
theorem fastKyber1024KeyPair_vec_sound {seed : List.Vector (BitVec 8) 64} {maxBlocks : Nat}
    {pk sk : List (BitVec 8)}
    (h : fastKyber1024KeyPair seed.toList maxBlocks = some (pk, sk)) :
    Kyber1024KeyGenTerminates seed ∧
    kyber1024KeyPair seed.toList = (pk, sk) ∧
    pk.length = 1568 ∧ sk.length = 3168 := by
  obtain ⟨hterm, hkp, hpk_len, hsk_len⟩ := fastKyber1024KeyPair_sound h
  rw [show toByteVec 64 seed.toList = seed from
    Subtype.ext (toByteVec_toList_of_length seed.2)] at hterm
  exact ⟨hterm, hkp, hpk_len, hsk_len⟩

/-- 2. Full soundness of `fastKyber1024Encaps`: discharges `Kyber1024EncapsTerminates pk`,
exact equality with `kyber1024Encaps pk coins`, and output lengths `(1568, 32)`. -/
theorem fastKyber1024Encaps_sound {pk coins : List (BitVec 8)} {maxBlocks : Nat}
    {ct ss : List (BitVec 8)}
    (h : fastKyber1024Encaps pk coins maxBlocks = some (ct, ss)) :
    Kyber1024EncapsTerminates pk ∧
    kyber1024Encaps pk coins = (ct, ss) ∧
    ct.length = 1568 ∧ ss.length = 32 := by
  unfold fastKyber1024Encaps at h
  simp only [forceListBV8_eq, forceSplitBV8_eq, fastSha3_256_eq, fastSha3_512_eq,
    fastShake256_eq] at h
  set pk1568 := pk.take 1568
  step_some2 h c1 c2 henc
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hct, hss⟩
  obtain ⟨hmat, ⟨hc1_eq, hc2_eq⟩, hc1_len, hc2_len⟩ := fastIndCpaEncrypt4_sound henc
  have hrho_eq : (pk1568.drop 1536).take 32 = (pk.drop 1536).take 32 :=
    drop_take_subslice pk (a := 1536) (b := 32) (c := 1568) (by decide)
  have hct_len : ct.length = 1568 := by rw [← hct, List.length_append, hc1_len, hc2_len]
  have hss_len : ss.length = 32 := by rw [← hss]; exact shake256List_32_length _
  have hwith : kyber1024EncapsWith sampleNtt pk coins = (ct, ss) := by
    unfold kyber1024EncapsWith; dsimp only; rw [sha3_512List_drop32_take32]
    have hct_eq : (indCpaEncryptWith sampleNtt 4 11 5 pk1568 (sha3_256List (coins.take 32))
        ((sha3_512List (sha3_256List (coins.take 32) ++ sha3_256List pk1568)).drop 32)).1 ++
        (indCpaEncryptWith sampleNtt 4 11 5 pk1568 (sha3_256List (coins.take 32))
        ((sha3_512List (sha3_256List (coins.take 32) ++ sha3_256List pk1568)).drop 32)).2.1 =
        ct := by rw [← hc1_eq, ← hc2_eq, hct]
    refine Prod.ext hct_eq ?_; dsimp only; rw [hct_eq, ← hss, hct]
  refine ⟨by unfold Kyber1024EncapsTerminates; rwa [← hrho_eq], ?_, hct_len, hss_len⟩
  unfold kyber1024Encaps; rw [hwith]; dsimp only
  rw [toByteVec_toList_of_length hct_len, toByteVec_toList_of_length hss_len]

/-- 3. Full soundness of `fastKyber1024Decaps`: discharges `Kyber1024DecapsTerminates dk`,
exact equality with `kyber1024Decaps dk ct`, and `ss.length = 32`. -/
theorem fastKyber1024Decaps_sound {dk ct : List (BitVec 8)} {maxBlocks : Nat}
    {ss : List (BitVec 8)}
    (h : fastKyber1024Decaps dk ct maxBlocks = some ss) :
    Kyber1024DecapsTerminates dk ∧
    kyber1024Decaps dk ct = ss ∧
    ss.length = 32 := by
  unfold fastKyber1024Decaps at h
  simp only [forceListBV8_eq, forceSplitBV8_eq, fastIndCpaDecrypt4_eq,
    fastSha3_256_eq, fastSha3_512_eq, fastShake256_eq] at h
  set pk := (dk.drop 1536).take 1568
  step_some2 h c1' c2' henc
  obtain ⟨hmat, ⟨hc1_eq, hc2_eq⟩, _, _⟩ := fastIndCpaEncrypt4_sound henc
  have hrho_eq : (pk.drop 1536).take 32 = (dk.drop 3072).take 32 := by
    dsimp only [pk]
    rw [drop_take_subslice (dk.drop 1536) (a := 1536) (b := 32) (c := 1568) (by decide),
      List.drop_drop]
  have hss_eq : kyber1024DecapsWith sampleNtt dk ct = ss ∧ ss.length = 32 := by
    unfold kyber1024DecapsWith; dsimp only
    rw [sha3_512List_drop32_take32, ← hc1_eq, ← hc2_eq]
    split at h <;> rename_i hcmp <;> simp only [hcmp, ↓reduceIte, Option.some.injEq] at h ⊢ <;>
      exact ⟨h, h ▸ shake256List_32_length _⟩
  refine ⟨by unfold Kyber1024DecapsTerminates; rwa [← hrho_eq], ?_, hss_eq.2⟩
  unfold kyber1024Decaps; rw [hss_eq.1, toByteVec_toList_of_length hss_eq.2]

/-- 4. Caller-aligned soundness of `fastMlkem768FromSeed` for `seed : List.Vector (BitVec 8) 64`
(directly matching `FromSeedTop.mlkemFromSeedCallSpec mlkem768Incremental`). -/
theorem fastMlkem768FromSeed_sound {seed : List.Vector (BitVec 8) 64} {maxBlocks : Nat}
    {kp2400 : List (BitVec 8)}
    (h : fastMlkem768FromSeed seed.toList maxBlocks = some kp2400) :
    Mlkem768FromSeedTerminates seed ∧
    (mlkem768Incremental.keyPair seed).toList = kp2400 ∧
    kp2400.length = 2400 := by
  unfold fastMlkem768FromSeed at h
  simp only [forceListBV8_eq, forceSplitBV8_eq, forcePTree_eq, fastSha3_512_eq] at h
  set d := seed.toList.take 32; set z := (seed.toList.drop 32).take 32
  set g := sha3_512List (d ++ [3#8]); set rho := g.take 32; set sigma := g.drop 32
  have hrho_len : rho.length = 32 := by simp [rho, g, sha3_512List_length]
  have hz_len : z.length = 32 := by
    rw [List.length_take, List.length_drop, show seed.toList.length = 64 from seed.2]; decide
  step_some h d0 h0; step_some h d1 h1; step_some h d2 h2
  simp only [Option.some.injEq] at h
  obtain ⟨t00, t10, t20, hd0, heq0⟩ :=
    fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h0
  obtain ⟨t01, t11, t21, hd1, heq1⟩ :=
    fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h1
  obtain ⟨t02, t12, t22, hd2, heq2⟩ :=
    fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h2
  have hmat : Mlkem768FromSeedTerminates seed :=
    shake128MatrixTerminates3_of_9 (by simp only [List.take_take, Nat.min_self])
      t00 t01 t02 t10 t11 t12 t20 t21 t22
  have hwith : mlkem768KeyPairWith sampleNtt seed.toList = kp2400 := by
    rw [← h, fastSha3_256_eq, fastEncodeDotCbd_eq hd0, fastEncodeDotCbd_eq hd1,
      fastEncodeDotCbd_eq hd2, heq0, heq1, heq2]
    unfold mlkem768KeyPairWith sampleMatrixWith sampleVecCbd2
    simp only [fastEncodeCbdNtt_eq, fastCbdNtt_eq, show List.range 3 = [0, 1, 2] from rfl,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      array_ofFn3_eq, Fin.val_zero, Fin.val_one, Fin.val_two, array3_map,
      array3_getD_0, array3_getD_1, array3_getD_2,
      List.append_assoc, List.take_take, Nat.min_self, sha3_512List_drop32_take32]; rfl
  have h2400 : kp2400.length = 2400 := by
    rw [← h, fastSha3_256_eq]
    simp only [List.length_append, fastEncodeCbdNtt_length, fastEncodeDotCbd_length hd0,
      fastEncodeDotCbd_length hd1, fastEncodeDotCbd_length hd2, hrho_len, sha3_256List_length,
      hz_len]
  refine ⟨hmat, ?_, h2400⟩
  unfold mlkem768Incremental; dsimp only; rw [hwith, toByteVec_toList_of_length h2400]

private theorem fastMlkem768Encaps1_with_sound {hdr rand : List (BitVec 8)} {maxBlocks : Nat}
    {res : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    (h : fastMlkem768Encaps1 hdr rand maxBlocks = some res) :
    Mlkem768Encaps1Terminates hdr ∧
    mlkem768Encaps1With sampleNtt hdr rand = res ∧
    (∀ ct1 es ss, res = some (ct1, es, ss) →
      ct1.length = 960 ∧ es.length = 2048 + (rand.take 32).length ∧ ss.length = 32) := by
  unfold fastMlkem768Encaps1 at h
  by_cases hlt : hdr.length < 64
  · rw [Nat.blt_eq.mpr hlt] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
    exact ⟨Or.inl hlt, by simp [mlkem768Encaps1With, hlt], fun _ _ _ hne => nomatch hne⟩
  · have hb : Nat.blt hdr.length 64 = false :=
      Bool.eq_false_iff.mpr fun hblt => hlt (Nat.blt_eq.mp hblt)
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte, forceListBV8_eq, forceSplitBV8_eq, forcePTree_eq,
      fastSha3_512_eq] at h
    set seed := hdr.take 32; set pkHash := (hdr.drop 32).take 32; set m := rand.take 32
    set hashed := sha3_512List (m ++ pkHash); set ss := hashed.take 32; set coins := hashed.drop 32
    have hss_len : ss.length = 32 := by simp [ss, hashed, sha3_512List_length]
    step_some h d0 h0; step_some h d1 h1; step_some h d2 h2
    simp only [Option.some.injEq] at h
    obtain ⟨t00, t01, t02, hd0, heq0⟩ :=
      fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h0
    obtain ⟨t10, t11, t12, hd1, heq1⟩ :=
      fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h1
    obtain ⟨t20, t21, t22, hd2, heq2⟩ :=
      fastRowDot3_sound (by prove_depth) (by prove_depth) (by prove_depth) h2
    refine ⟨Or.inr (shake128MatrixTerminates3_of_9 (by simp only [List.take_take, Nat.min_self])
      t00 t01 t02 t10 t11 t12 t20 t21 t22), ?_, ?_⟩
    · rw [← h, fastCompressDotCbd_eq 10 hd0, fastCompressDotCbd_eq 10 hd1,
        fastCompressDotCbd_eq 10 hd2, heq0, heq1, heq2,
        fastPolyToCenteredI16Bytes_eq (by prove_depth),
        fastPolyToCenteredI16Bytes_eq (by prove_depth),
        fastPolyToCenteredI16Bytes_eq (by prove_depth),
        fastPolyToCenteredI16Bytes_eq (by prove_depth)]
      unfold mlkem768Encaps1With sampleMatrixWith sampleVecCbd2
      simp only [hlt, ↓reduceIte, fastCbdNtt_eq, fastCbd_eq,
        show List.range 3 = [0, 1, 2] from rfl,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        array_ofFn3_eq, Fin.val_zero, Fin.val_one, Fin.val_two, array3_map,
        array3_getD_0, array3_getD_1, array3_getD_2,
        List.append_assoc, List.take_take, Nat.min_self, sha3_512List_drop32_take32]; rfl
    · intro ct1 es ss' hres
      rw [← h] at hres; simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨hct1, hes, hss'⟩
      refine ⟨?_, ?_, hss' ▸ hss_len⟩
      · rw [← hct1, List.length_append, List.length_append,
          fastCompressDotCbd_length 10 hd0, fastCompressDotCbd_length 10 hd1,
          fastCompressDotCbd_length 10 hd2]
      · rw [← hes, fastPolyToCenteredI16Bytes_eq (by prove_depth),
          fastPolyToCenteredI16Bytes_eq (by prove_depth),
          fastPolyToCenteredI16Bytes_eq (by prove_depth),
          fastPolyToCenteredI16Bytes_eq (by prove_depth)]
        simp only [List.length_append, polyToCenteredI16Bytes_length]

/-- 5a. Short-header (`< 64` B) soundness of `fastMlkem768Encaps1`. -/
theorem fastMlkem768Encaps1_none_sound {hdr : List (BitVec 8)} {rand : List.Vector (BitVec 8) 32}
    {maxBlocks : Nat} (h : fastMlkem768Encaps1 hdr rand.toList maxBlocks = some none) :
    Mlkem768Encaps1Terminates hdr ∧ mlkem768Incremental.encaps1 hdr rand = none := by
  obtain ⟨hterm, hwith, _⟩ := fastMlkem768Encaps1_with_sound h
  exact ⟨hterm, by unfold mlkem768Incremental; dsimp only; rw [hwith]; rfl⟩

/-- 5b. Valid-header (`≥ 64` B) soundness of `fastMlkem768Encaps1` yielding typed `List.Vector`
equality with `mlkem768Incremental.encaps1 hdr rand`. -/
theorem fastMlkem768Encaps1_some_sound {hdr : List (BitVec 8)} {rand : List.Vector (BitVec 8) 32}
    {maxBlocks : Nat} {ct1 es ss : List (BitVec 8)}
    (h : fastMlkem768Encaps1 hdr rand.toList maxBlocks = some (some (ct1, es, ss))) :
    Mlkem768Encaps1Terminates hdr ∧
    ∃ (hct1 : ct1.length = 960) (hes : es.length = 2080) (hss : ss.length = 32),
      mlkem768Incremental.encaps1 hdr rand = some (⟨ct1, hct1⟩, ⟨es, hes⟩, ⟨ss, hss⟩) := by
  obtain ⟨hterm, hwith, hlens⟩ := fastMlkem768Encaps1_with_sound h
  obtain ⟨h1, h2, h3⟩ := hlens ct1 es ss rfl
  have h2' : es.length = 2080 := by
    rw [h2, List.length_take, show rand.toList.length = 32 from rand.2]; decide
  refine ⟨hterm, h1, h2', h3, ?_⟩
  unfold mlkem768Incremental; dsimp only; rw [hwith]; dsimp only [Option.map]
  exact congrArg some (Prod.ext (Subtype.ext (toByteVec_toList_of_length h1))
    (Prod.ext (Subtype.ext (toByteVec_toList_of_length h2'))
      (Subtype.ext (toByteVec_toList_of_length h3))))

/-- 6. Caller-aligned soundness of `fastMlkem768Decaps` matching
`mlKemDecapsCallSpec mlkem768Incremental`. -/
theorem fastMlkem768Decaps_sound {dk : List.Vector (BitVec 8) 2400}
    {ct1 : List.Vector (BitVec 8) 960} {ct2 : List.Vector (BitVec 8) 128}
    {maxBlocks : Nat} {ss32 : List (BitVec 8)}
    (h : fastMlkem768Decaps dk.toList ct1.toList ct2.toList maxBlocks = some ss32) :
    Mlkem768DecapsTerminates dk ∧
    (mlkem768Incremental.decaps dk ct1 ct2).toList = ss32 ∧
    ss32.length = 32 := by
  unfold fastMlkem768Decaps at h
  simp only [forceListBV8_eq, forceSplitBV8_eq, fastIndCpaDecrypt3_eq,
    fastSha3_512_eq, fastShake256_eq] at h
  set pk := (dk.toList.drop 1152).take 1184
  step_some2 h c1' c2' henc
  obtain ⟨hmat, ⟨hc1_eq, hc2_eq⟩, _, _⟩ := fastIndCpaEncrypt3_sound henc
  have hrho_eq : (pk.drop 1152).take 32 = (dk.toList.drop 2304).take 32 := by
    dsimp only [pk]
    rw [drop_take_subslice (dk.toList.drop 1152) (a := 1152) (b := 32) (c := 1184) (by decide),
      List.drop_drop]
  have hwith : mlkem768DecapsWith sampleNtt dk.toList ct1.toList ct2.toList = ss32 ∧
      ss32.length = 32 := by
    unfold mlkem768DecapsWith; dsimp only
    rw [sha3_512List_drop32_take32, ← hc1_eq, ← hc2_eq]
    split at h <;> rename_i hcmp <;> simp only [hcmp, Option.some.injEq] at h ⊢
    · exact ⟨h, by rw [← h, List.length_take, sha3_512List_length]; decide⟩
    · exact ⟨h, h ▸ shake256List_32_length _⟩
  refine ⟨by unfold Mlkem768DecapsTerminates; rwa [← hrho_eq], ?_, hwith.2⟩
  unfold mlkem768Incremental; dsimp only; rw [hwith.1, toByteVec_toList_of_length hwith.2]

end SoundnessProofs

end Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastMlKem

end
