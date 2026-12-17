/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastPolyOps -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastNtt -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastShakeTerm

/-!
# Forced-`Poly` Kyber / ML-KEM Wrappers and Precomputed Row Checkers

Provides continuation-forcing combinators (`forcePoly`, `forcePolyList`, `forcePolyVec`,
`forceMatrix`), `Poly`-level wrappers delegating directly to the closure-free `FastCrypto`
engine (`FastKeccak`, `FastPolyOps`, `FastNtt`), precomputed-matrix `IND-CPA` helpers
(`indCpaEncryptPrecomp`, `indCpaDecryptPrecomp`), and certified row checkers
(`checkMatrixRowFast`, `checkKyberRow`) with `0 sorry` soundness proofs.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs

open CryptoGames.MLKEM (
  Poly Shake128SeedTerminates byteDecodeMod byteDecodeRaw byteEncode compressAndEncode
  decodeAndDecompress indCpaDecrypt indCpaEncryptWith kyber1024Decaps kyber1024DecapsWith
  kyber1024Encaps kyber1024EncapsWith mlkemQ parseRej12Candidates polyAdd polyInvNtt polyNtt
  polyNttMul polySub sampleMatrixWith sampleNtt samplePolyCbd2 sampleVecCbd2 toByteVec vecDotNtt
  zeroPoly
)
open CryptoGames.SHA3 (sha3_256List sha3_512List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq arrayMapFast arrayMapFast_eq arrayOfFnFast arrayOfFnFast_eq
  forceListBV8 forceListBV8_eq forceListNat forceListNat_eq sha3_256Fast sha3_256Fast_eq
  sha3_512Fast sha3_512Fast_eq shake256Fast shake256Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Continuation-Forcing Combinators for `Poly`, `Array Poly`, and `Array (Array Poly)` -/

@[expose] def forcePoly {α : Type} (p : Poly) (k : Poly → α) : α :=
  forceListNat p.toList fun xs => k (Array.mk xs)

theorem forcePoly_eq {α : Type} (p : Poly) (k : Poly → α) : forcePoly p k = k p := by
  rcases p with ⟨xs⟩
  exact forceListNat_eq xs (fun xs => k (Array.mk xs))

@[expose] def forcePolyListAux {α : Type} : List Poly → List Poly → (List Poly → α) → α
  | [], acc, k => k acc.reverse
  | p :: ps, acc, k => forcePoly p fun p' => forcePolyListAux ps (p' :: acc) k

@[expose] def forcePolyList {α : Type} (ps : List Poly) (k : List Poly → α) : α :=
  forcePolyListAux ps [] k

private theorem forcePolyListAux_eq {α : Type} :
    ∀ (ps acc : List Poly) (k : List Poly → α), forcePolyListAux ps acc k = k (acc.reverse ++ ps)
  | [], acc, k => by simp [forcePolyListAux]
  | p :: ps, acc, k => by
    simp only [forcePolyListAux, forcePoly_eq, forcePolyListAux_eq ps (p :: acc) k,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem forcePolyList_eq {α : Type} (ps : List Poly) (k : List Poly → α) :
    forcePolyList ps k = k ps :=
  forcePolyListAux_eq ps [] k

@[expose] def forcePolyVec {α : Type} (v : Array Poly) (k : Array Poly → α) : α :=
  forcePolyList v.toList fun ps => k (Array.mk ps)

theorem forcePolyVec_eq {α : Type} (v : Array Poly) (k : Array Poly → α) :
    forcePolyVec v k = k v := by
  rcases v with ⟨ps⟩
  exact forcePolyList_eq ps (fun ps => k (Array.mk ps))

@[expose] def forcePolyMatListAux {α : Type} :
    List (Array Poly) → List (Array Poly) → (List (Array Poly) → α) → α
  | [], acc, k => k acc.reverse
  | row :: rows, acc, k =>
    forcePolyVec row fun row' => forcePolyMatListAux rows (row' :: acc) k

@[expose] def forceMatrix {α : Type} (m : Array (Array Poly))
    (k : Array (Array Poly) → α) : α :=
  forcePolyMatListAux m.toList [] fun rows => k (Array.mk rows)

private theorem forcePolyMatListAux_eq {α : Type} :
    ∀ (rows acc : List (Array Poly)) (k : List (Array Poly) → α),
      forcePolyMatListAux rows acc k = k (acc.reverse ++ rows)
  | [], acc, k => by simp [forcePolyMatListAux]
  | row :: rows, acc, k => by
    simp only [forcePolyMatListAux, forcePolyVec_eq, forcePolyMatListAux_eq rows (row :: acc) k,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem forceMatrix_eq {α : Type} (m : Array (Array Poly)) (k : Array (Array Poly) → α) :
    forceMatrix m k = k m := by
  rcases m with ⟨rows⟩
  exact forcePolyMatListAux_eq rows [] (fun rows => k (Array.mk rows))

/-! ## 2. `Poly` Arithmetic, NTT, Encoding, and Sampling Delegating to `FastCrypto` -/

@[expose] def polyAddFast (a b : Poly) : Poly :=
  forcePoly a fun a => forcePoly b fun b =>
    (FastNtt.fastPolyAdd (FastNtt.PTree.ofPoly a) (FastNtt.PTree.ofPoly b)).toPoly

theorem polyAddFast_eq (a b : Poly) : polyAddFast a b = polyAdd a b := by
  unfold polyAddFast; rw [forcePoly_eq, forcePoly_eq]; exact FastNtt.fastPolyAddPoly_eq a b

@[expose] def polySubFast (a b : Poly) : Poly :=
  forcePoly a fun a => forcePoly b fun b =>
    (FastNtt.fastPolySub (FastNtt.PTree.ofPoly a) (FastNtt.PTree.ofPoly b)).toPoly

theorem polySubFast_eq (a b : Poly) : polySubFast a b = polySub a b := by
  unfold polySubFast; rw [forcePoly_eq, forcePoly_eq]; exact FastNtt.fastPolySubPoly_eq a b

@[expose] def polyNttFast (f : Poly) : Poly :=
  forcePoly f FastNtt.fastPolyNttPoly

theorem polyNttFast_eq (f : Poly) : polyNttFast f = polyNtt f := by
  unfold polyNttFast; rw [forcePoly_eq]; exact FastNtt.fastPolyNttPoly_eq f

@[expose] def polyInvNttFast (f : Poly) : Poly :=
  forcePoly f FastNtt.fastPolyInvNttPoly

theorem polyInvNttFast_eq (f : Poly) : polyInvNttFast f = polyInvNtt f := by
  unfold polyInvNttFast; rw [forcePoly_eq]; exact FastNtt.fastPolyInvNttPoly_eq f

@[expose] def polyNttMulFast (f g : Poly) : Poly :=
  forcePoly f fun f => forcePoly g fun g =>
    (FastNtt.fastPolyBaseMul (FastNtt.PTree.ofPoly f) (FastNtt.PTree.ofPoly g)).toPoly

theorem polyNttMulFast_eq (f g : Poly) : polyNttMulFast f g = polyNttMul f g := by
  unfold polyNttMulFast; rw [forcePoly_eq, forcePoly_eq]; exact FastNtt.fastPolyBaseMulPoly_eq f g

@[expose] def vecDotNttFast (k : Nat) (a b : Array Poly) : Poly :=
  (List.range k).foldl
    (fun acc i => polyAddFast acc (polyNttMulFast (arrayGetDFast a i zeroPoly)
      (arrayGetDFast b i zeroPoly)))
    zeroPoly

theorem vecDotNttFast_eq (k : Nat) (a b : Array Poly) : vecDotNttFast k a b = vecDotNtt k a b := by
  unfold vecDotNttFast vecDotNtt
  simp only [polyAddFast_eq, polyNttMulFast_eq, arrayGetDFast_eq]

@[expose] def byteEncodeFast (d : Nat) (f : Poly) : List (BitVec 8) :=
  forcePoly f fun f => FastNtt.fastByteEncode d (FastNtt.PTree.ofPoly f)

theorem byteEncodeFast_eq (d : Nat) (f : Poly) : byteEncodeFast d f = byteEncode d f := by
  unfold byteEncodeFast; rw [forcePoly_eq]; exact FastNtt.fastByteEncodePoly_eq d f

@[expose] def byteDecodeRawFast (d : Nat) (bs : List (BitVec 8)) : Poly :=
  forceListBV8 bs fun bs => (FastNtt.fastByteDecodeRaw d bs).toPoly

theorem byteDecodeRawFast_eq (d : Nat) (bs : List (BitVec 8)) :
    byteDecodeRawFast d bs = byteDecodeRaw d bs := by
  unfold byteDecodeRawFast; rw [forceListBV8_eq]; exact FastNtt.fastByteDecodeRaw_eq d bs

@[expose] def byteDecodeModFast (d : Nat) (bs : List (BitVec 8)) : Poly :=
  forceListBV8 bs fun bs => (FastNtt.fastByteDecode d bs).toPoly

theorem byteDecodeModFast_eq (d : Nat) (bs : List (BitVec 8)) :
    byteDecodeModFast d bs = byteDecodeMod d bs := by
  unfold byteDecodeModFast; rw [forceListBV8_eq]; exact FastNtt.fastByteDecode_eq d bs

@[expose] def compressAndEncodeFast (d : Nat) (f : Poly) : List (BitVec 8) :=
  forcePoly f fun f => FastNtt.fastCompressAndEncode d (FastNtt.PTree.ofPoly f)

theorem compressAndEncodeFast_eq (d : Nat) (f : Poly) :
    compressAndEncodeFast d f = compressAndEncode d f := by
  unfold compressAndEncodeFast; rw [forcePoly_eq]; exact FastNtt.fastCompressAndEncodePoly_eq d f

@[expose] def decodeAndDecompressFast (d : Nat) (bs : List (BitVec 8)) : Poly :=
  forceListBV8 bs fun bs => (FastNtt.fastDecodeAndDecompress d bs).toPoly

theorem decodeAndDecompressFast_eq (d : Nat) (bs : List (BitVec 8)) :
    decodeAndDecompressFast d bs = decodeAndDecompress d bs := by
  unfold decodeAndDecompressFast; rw [forceListBV8_eq]
  exact FastNtt.fastDecodeAndDecompress_eq d bs

@[expose] def samplePolyCbd2Fast (bs : List (BitVec 8)) : Poly :=
  forceListBV8 bs fun bs => (FastNtt.fastSamplePolyCbd2 bs).toPoly

theorem samplePolyCbd2Fast_eq (bs : List (BitVec 8)) :
    samplePolyCbd2Fast bs = samplePolyCbd2 bs := by
  unfold samplePolyCbd2Fast; rw [forceListBV8_eq]; exact FastNtt.fastSamplePolyCbd2_eq bs

@[expose] def sampleVecCbd2Fast (k : Nat) (sigma : List (BitVec 8)) (ds : Nat) : Array Poly :=
  forceListBV8 (sigma.take 32) fun sig32 =>
  forcePolyVec
    (arrayOfFnFast k fun i =>
      samplePolyCbd2Fast (shake256Fast 128 (sig32 ++ [BitVec.ofNat 8 (ds + i)])))
    id

theorem sampleVecCbd2Fast_eq (k : Nat) (sigma : List (BitVec 8)) (ds : Nat) :
    sampleVecCbd2Fast k sigma ds = sampleVecCbd2 k sigma ds := by
  unfold sampleVecCbd2Fast sampleVecCbd2
  simp only [forceListBV8_eq, forcePolyVec_eq, id_eq, arrayOfFnFast_eq,
    samplePolyCbd2Fast_eq, shake256Fast_eq]

theorem toByteVec_toList_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  subst h
  apply List.ext_getElem
  · simp [toByteVec]
  · intro i _ h2; simp [toByteVec, List.getD_eq_getElem?_getD, h2]

/-! ## 3. `SampleNTT` (`3..6` Blocks) and Single-Pass Matrix Row Checker -/

@[expose] def parseRej12CandidatesFast : List (BitVec 8) → List Nat
  | b0 :: b1 :: b2 :: rest =>
    let d1 := b0.toNat + 256 * (b1.toNat % 16)
    let d2 := (b1.toNat / 16) + 16 * b2.toNat
    (if d1 < mlkemQ then [d1] else []) ++
      (if d2 < mlkemQ then [d2] else []) ++
      parseRej12CandidatesFast rest
  | _ => []

theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = parseRej12Candidates bs := by
  unfold parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < mlkemQ then [d1] else []) ++
            (if d2 < mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

@[expose] def sampleNttFast (seed34 : List (BitVec 8)) : Poly × Bool :=
  match FastKeccak.fastSampleNttBounded seed34 6 with
  | some xs => (Array.mk xs, true)
  | none => (zeroPoly, false)

theorem sampleNttFast_sound {seed34 : List (BitVec 8)}
    (hok : (sampleNttFast seed34).2 = true) :
    Shake128SeedTerminates seed34 ∧ (sampleNttFast seed34).1 = sampleNtt seed34 := by
  unfold sampleNttFast at hok ⊢
  rcases h : FastKeccak.fastSampleNttBounded seed34 6 with _ | xs
  · rw [h] at hok; cases hok
  · obtain ⟨hterm, heq, _⟩ := FastKeccak.fastSampleNttBounded_sound h
    exact ⟨hterm, heq.symm⟩

theorem sampleNttFast_eq_of_snd {seed34 : List (BitVec 8)}
    (hok : (sampleNttFast seed34).2 = true) :
    (sampleNttFast seed34).1 = sampleNtt seed34 :=
  (sampleNttFast_sound hok).2

theorem sampleNttFast_snd_terminates {seed34 : List (BitVec 8)}
    (hok : (sampleNttFast seed34).2 = true) :
    Shake128SeedTerminates seed34 :=
  (sampleNttFast_sound hok).1

@[expose] def checkSampleNttEntry (seed34 : List (BitVec 8)) (exp : Poly) : Bool :=
  match sampleNttFast seed34 with
  | (p, true) => p.toList == exp.toList
  | (_, false) => false

theorem checkSampleNttEntry_sound {seed34 : List (BitVec 8)} {exp : Poly}
    (h : checkSampleNttEntry seed34 exp = true) :
    sampleNtt seed34 = exp := by
  unfold checkSampleNttEntry at h
  rcases hsn : sampleNttFast seed34 with ⟨⟨xs⟩, ok⟩
  rw [hsn] at h
  cases ok with
  | false => cases h
  | true =>
    rcases exp with ⟨ys⟩
    have hfst : (sampleNttFast seed34).1 = Array.mk xs := by rw [hsn]
    have hsnd : (sampleNttFast seed34).2 = true := by rw [hsn]
    rw [← sampleNttFast_eq_of_snd hsnd, hfst, congrArg Array.mk (beq_iff_eq.mp h)]

@[expose] def checkMatrixRowFast (k r : Nat) (rho : List (BitVec 8)) (transpose : Bool)
    (rowExp : Array Poly) : Bool :=
  (rowExp.toList.length == k) &&
  forceListBV8 (rho.take 32) fun rho32 =>
  (List.range k).all fun c =>
    let (i, j) := if transpose then (c, r) else (r, c)
    checkSampleNttEntry (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
      (arrayGetDFast rowExp c zeroPoly)

theorem checkMatrixRowFast_sound {k r : Nat} {rho : List (BitVec 8)} {transpose : Bool}
    {rowExp : Array Poly} (h : checkMatrixRowFast k r rho transpose rowExp = true) :
    rowExp = Array.ofFn (n := k) fun ⟨c, _⟩ =>
      let (i, j) := if transpose then (c, r) else (r, c)
      sampleNtt (rho.take 32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]) := by
  unfold checkMatrixRowFast at h
  rw [forceListBV8_eq] at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨hlen', hall⟩
  have hlen : rowExp.size = k := beq_iff_eq.mp hlen'
  apply Array.ext
  · rw [hlen, Array.size_ofFn]
  · intro c hc1 hc2
    rw [Array.getElem_ofFn]
    have hmem := List.all_eq_true.mp hall c (List.mem_range.mpr (by simpa using hc2))
    rcases rowExp with ⟨xs⟩
    have hc_xs : c < xs.length := hc1
    cases transpose <;>
      · dsimp only at hmem ⊢
        rw [checkSampleNttEntry_sound hmem]
        simp [arrayGetDFast, List.getD_eq_getElem?_getD, hc_xs]

/-! ## 4. Precomputed-Matrix `IND-CPA` Helpers and Row Soundness -/

@[expose] def indCpaEncryptPrecomp (k dU dV : Nat)
    (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (m coins : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  forceMatrix aTrans fun aTrans =>
  forcePolyVec tHat fun tHat =>
  forcePolyVec (arrayMapFast polyNttFast (sampleVecCbd2Fast k coins 0)) fun rHat =>
  forcePolyVec (sampleVecCbd2Fast k coins k) fun e1 =>
  forcePoly (samplePolyCbd2Fast (shake256Fast 128 (coins.take 32 ++ [BitVec.ofNat 8 (2 * k)])))
    fun e2 =>
  forcePolyVec (arrayOfFnFast k fun i =>
    polyAddFast
      (polyInvNttFast (vecDotNttFast k (arrayGetDFast aTrans i (Array.mk [])) rHat))
      (arrayGetDFast e1 i zeroPoly)) fun uVec =>
  let mPoly := decodeAndDecompressFast 1 (m.take 32)
  let vPoly := polyAddFast (polyAddFast (polyInvNttFast (vecDotNttFast k tHat rHat)) e2) mPoly
  let c1 := ((List.range k).map fun i =>
    compressAndEncodeFast dU (arrayGetDFast uVec i zeroPoly)).flatten
  let c2 := compressAndEncodeFast dV vPoly
  (forceListBV8 c1 id, forceListBV8 c2 id)

theorem indCpaEncryptPrecomp_eq (k dU dV : Nat) (pk m coins : List (BitVec 8))
    (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (ha : aTrans = sampleMatrixWith sampleNtt k ((pk.drop (384 * k)).take 32) false)
    (ht : tHat = Array.ofFn (n := k) fun ⟨i, _⟩ =>
      byteDecodeMod 12 ((pk.drop (384 * i)).take 384)) :
    indCpaEncryptPrecomp k dU dV aTrans tHat m coins =
      ((indCpaEncryptWith sampleNtt k dU dV pk m coins).1,
       (indCpaEncryptWith sampleNtt k dU dV pk m coins).2.1) := by
  subst ha; subst ht
  unfold indCpaEncryptPrecomp indCpaEncryptWith
  have hempty : Array.mk ([] : List Poly) = #[] := rfl
  simp only [forceMatrix_eq, forcePolyVec_eq, forcePoly_eq, forceListBV8_eq, id_eq, hempty,
    arrayMapFast_eq, arrayOfFnFast_eq, arrayGetDFast_eq, sampleVecCbd2Fast_eq,
    show polyNttFast = polyNtt from funext polyNttFast_eq,
    samplePolyCbd2Fast_eq, shake256Fast_eq, polyAddFast_eq, polyInvNttFast_eq,
    vecDotNttFast_eq, decodeAndDecompressFast_eq, compressAndEncodeFast_eq]

@[expose] def indCpaDecryptPrecomp (k dU dV : Nat) (sHat : Array Poly) (ct : List (BitVec 8)) :
    List (BitVec 8) :=
  let c1Block := 32 * dU
  let c1Len := k * c1Block
  forcePolyVec sHat fun sHat =>
  forceListBV8 ct fun ct =>
  forcePolyVec
    (arrayOfFnFast k fun i =>
      polyNttFast (decodeAndDecompressFast dU ((ct.drop (i * c1Block)).take c1Block)))
    fun uHat =>
  let vPoly := decodeAndDecompressFast dV ((ct.drop c1Len).take (32 * dV))
  let wPoly := polySubFast vPoly (polyInvNttFast (vecDotNttFast k sHat uHat))
  compressAndEncodeFast 1 wPoly

theorem indCpaDecryptPrecomp_eq (k dU dV : Nat) (skPke ct : List (BitVec 8))
    (sHat : Array Poly)
    (hs : sHat = Array.ofFn (n := k) fun ⟨i, _⟩ =>
      byteDecodeMod 12 ((skPke.drop (384 * i)).take 384)) :
    indCpaDecryptPrecomp k dU dV sHat ct = indCpaDecrypt k dU dV skPke ct := by
  subst hs
  unfold indCpaDecryptPrecomp indCpaDecrypt
  simp only [forcePolyVec_eq, forceListBV8_eq, arrayOfFnFast_eq, polyNttFast_eq,
    decodeAndDecompressFast_eq, polySubFast_eq, polyInvNttFast_eq, vecDotNttFast_eq,
    compressAndEncodeFast_eq]

@[expose] def kyberEncapsOnePrecomp (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (hPk rand32 : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  forceListBV8 (sha3_256Fast (rand32.take 32)) fun m =>
  forceListBV8 (sha3_512Fast (m ++ hPk)) fun kr =>
  let kBar := kr.take 32
  let r := (kr.drop 32).take 32
  let (c1, c2) := indCpaEncryptPrecomp 4 11 5 aTrans tHat m r
  forceListBV8 (c1 ++ c2) fun ct =>
  let ss := shake256Fast 32 (kBar ++ sha3_256Fast ct)
  (ct, ss)

@[expose] def checkKyberRow (aTrans : Array (Array Poly)) (tHat sHat : Array Poly)
    (hPk e ctExp ssExp : List (BitVec 8)) : Bool :=
  forceListBV8 hPk fun hPk =>
  forceListBV8 e fun e =>
  forceListBV8 ctExp fun ctExp =>
  forceListBV8 ssExp fun ssExp =>
  let (ct, ss) := kyberEncapsOnePrecomp aTrans tHat hPk e
  (ct == ctExp) &&
  (ss == ssExp) &&
  (indCpaDecryptPrecomp 4 11 5 sHat ctExp == sha3_256Fast (e.take 32))

theorem kyberRow_sound {pk sk e ctExp ssExp : List (BitVec 8)}
    {aTrans : Array (Array Poly)} {tHat sHat : Array Poly} {hPk : List (BitVec 8)}
    (hpk_len : pk.length = 1568)
    (hct_len : ctExp.length = 1568)
    (hss_len : ssExp.length = 32)
    (haTrans : aTrans = sampleMatrixWith sampleNtt 4 ((pk.drop 1536).take 32) false)
    (htHat : tHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 ((pk.drop (384 * i)).take 384))
    (hsHat : sHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((sk.take 1536).drop (384 * i)).take 384))
    (hhPk : hPk = sha3_256List pk)
    (hsk_pk : (sk.drop 1536).take 1568 = pk)
    (hsk_hpk : (sk.drop 3104).take 32 = hPk)
    (hrow : checkKyberRow aTrans tHat sHat hPk e ctExp ssExp = true) :
    kyber1024Encaps pk e = (ctExp, ssExp) ∧
    kyber1024Decaps sk ctExp = ssExp := by
  unfold checkKyberRow kyberEncapsOnePrecomp at hrow
  simp only [forceListBV8_eq, Bool.and_eq_true, beq_iff_eq] at hrow
  rcases hrow with ⟨⟨hct, hss⟩, hdec_m⟩
  have hpk_take : pk.take 1568 = pk := List.take_of_length_le (by omega)
  have hct_take : ctExp.take 1568 = ctExp := List.take_of_length_le (by omega)
  have henc_pre := indCpaEncryptPrecomp_eq 4 11 5 pk (sha3_256List (e.take 32))
    ((sha3_512List (sha3_256List (e.take 32) ++ sha3_256List pk)).drop 32 |>.take 32)
    aTrans tHat haTrans htHat
  rw [hhPk, sha3_256Fast_eq, sha3_512Fast_eq, henc_pre] at hct
  rw [hhPk, sha3_256Fast_eq, sha3_512Fast_eq, shake256Fast_eq, henc_pre] at hss
  dsimp only at hct hss
  rw [hct] at hss
  rw [sha3_256Fast_eq, indCpaDecryptPrecomp_eq 4 11 5 (sk.take 1536) ctExp sHat hsHat] at hdec_m
  rw [hhPk] at hsk_hpk
  have henc : kyber1024EncapsWith sampleNtt pk e = (ctExp, ssExp) := by
    unfold kyber1024EncapsWith; dsimp only; rw [hpk_take, hct, hss]
  have hdec : kyber1024DecapsWith sampleNtt sk ctExp = ssExp := by
    unfold kyber1024DecapsWith; dsimp only
    rw [hsk_pk, hsk_hpk, hct_take, hdec_m, hct]
    simp only [beq_self_eq_true, ↓reduceIte]; exact hss
  refine ⟨?_, ?_⟩
  · unfold kyber1024Encaps; rw [henc]; dsimp only
    rw [toByteVec_toList_of_length hct_len, toByteVec_toList_of_length hss_len]
  · unfold kyber1024Decaps; rw [hdec, toByteVec_toList_of_length hss_len]

end

end Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
