/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber
import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastShakeTerm

/-!
# Computable Bounded-Fuel Evaluators for Round-3 CRYSTALS-Kyber-1024

Provides general `maxExtra`-bounded computable runners (`sampleNttBounded`, `sampleMatrixBounded`,
`kyber1024EncapsBounded`, `kyber1024DecapsBounded`, plus precomputed-matrix runners for repeated
encapsulation/decapsulation under a fixed keypair) and soundness theorems equating `some y` to the
`noncomputable` specifications `sampleNtt`, `kyber1024Encaps`, `kyber1024EncapsVec`,
`kyber1024Decaps`, and `kyber1024DecapsVec` (including both valid roundtrip `ct == c1' ++ c2'` and
implicit-rejection `ct != c1' ++ c2'` decapsulation).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.KyberEval

open CryptoGames.MLKEM
  (Poly Shake128MatrixTerminates Shake128SeedTerminates byteDecodeMod indCpaDecrypt
   indCpaEncryptWith kyber1024Decaps kyber1024DecapsVec kyber1024DecapsWith kyber1024Encaps
   kyber1024EncapsVec kyber1024EncapsWith parseRej12Candidates sampleMatrixWith sampleNtt
   shake128FirstBlocks toByteVec)
open CryptoGames.SHA3
  (keccakAbsorb keccakSqueezeBlocks sha3_256List sha3_512List shake256List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (arrayOfFnFast arrayOfFnFast_eq forceArrayBV64 forceArrayBV64_eq forceListBV8
   forceListBV8_eq forceListNat forceListNat_eq keccakAbsorbFast keccakAbsorbFast_eq
   keccakSqueezeBlocksFast keccakSqueezeBlocksFast_eq sha3_256Fast sha3_256Fast_eq sha3_512Fast
   sha3_512Fast_eq shake256Fast shake256Fast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (byteDecodeModFast byteDecodeModFast_eq forcePoly forcePoly_eq forcePolyList forcePolyList_eq
   indCpaDecryptPrecomp indCpaDecryptPrecomp_eq indCpaEncryptPrecomp indCpaEncryptPrecomp_eq
   parseRej12CandidatesFast parseRej12CandidatesFast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk
   compKyberSs0 compKyberSs0_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber
  (kyberDecapsHybrid_eq kyberEncapsHybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto

/-! ## 1. General `maxExtra`-Bounded `SampleNTT` Runner & Soundness -/

theorem sampleNtt_eq_of_extra {seed34 : List (BitVec 8)} {extra : Nat}
    (hge : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).length) :
    sampleNtt seed34 =
      ((parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).take 256).toArray ∧
    Shake128SeedTerminates seed34 :=
  let ⟨hterm, heq⟩ := FastKeccak.sampleNtt_eq_of_extra hge; ⟨heq, hterm⟩

/-- Bounded-fuel `SampleNTT` search starting at `extra` additional SHAKE-128 blocks for up to
`fuel` attempts. -/
@[expose] def sampleNttFromStateBounded (s0 : Array (BitVec 64)) : Nat → Nat → Option Poly
  | _, 0 => none
  | extra, fuel + 1 =>
    forceListNat (parseRej12CandidatesFast (keccakSqueezeBlocksFast 21 (extra + 3) s0)) fun cs =>
    if 256 ≤ cs.length then some (Array.mk (cs.take 256))
    else sampleNttFromStateBounded s0 (extra + 1) fuel

/-- Computable bounded-fuel runner for FIPS 203 `SampleNTT`, trying `extra = 0, 1, ..., maxExtra`
(i.e. `3` up to `maxExtra + 3` SHAKE-128 blocks). -/
@[expose] def sampleNttBounded (maxExtra : Nat) (seed34 : List (BitVec 8)) : Option Poly :=
  forceArrayBV64 (keccakAbsorbFast 21 0x1f#8 seed34) fun s0 =>
  sampleNttFromStateBounded s0 0 (maxExtra + 1)

private theorem sampleNttFromStateBounded_sound {seed34 : List (BitVec 8)} :
    ∀ (extra fuel : Nat) {p : Poly},
      sampleNttFromStateBounded (keccakAbsorb 21 0x1f#8 seed34) extra fuel = some p →
      sampleNtt seed34 = p ∧ Shake128SeedTerminates seed34
  | _, 0, _, h => nomatch h
  | extra, fuel + 1, p, h => by
    unfold sampleNttFromStateBounded at h
    rw [forceListNat_eq, parseRej12CandidatesFast_eq, keccakSqueezeBlocksFast_eq] at h
    change (if 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).length then
      some (Array.mk _) else _) = some p at h
    split_ifs at h with hge
    · injection h with hp; subst hp
      exact sampleNtt_eq_of_extra hge
    · exact sampleNttFromStateBounded_sound (extra + 1) fuel h

/-- Whenever `sampleNttBounded maxExtra seed34 = some p`, the noncomputable specification
`sampleNtt seed34` equals `p` and `Shake128SeedTerminates seed34` holds. -/
theorem sampleNtt_eq_of_bounded {maxExtra : Nat} {seed34 : List (BitVec 8)} {p : Poly}
    (h : sampleNttBounded maxExtra seed34 = some p) :
    sampleNtt seed34 = p ∧ Shake128SeedTerminates seed34 := by
  unfold sampleNttBounded at h
  rw [forceArrayBV64_eq, keccakAbsorbFast_eq] at h
  exact sampleNttFromStateBounded_sound 0 (maxExtra + 1) h

/-! ## 2. Bounded-Fuel Matrix Sampler & Soundness -/

@[expose] def sampleListBounded {α : Type} : List α → (α → Option Poly) → Option (List Poly)
  | [], _ => some []
  | x :: xs, f =>
    match f x, sampleListBounded xs f with
    | some p, some ps => forcePoly p fun p' => some (p' :: ps)
    | _, _ => none

private theorem sampleListBounded_sound {α : Type} :
    ∀ (xs : List α) (f : α → Option Poly) {ps : List Poly},
      sampleListBounded xs f = some ps →
      ∀ (g : α → Poly), (∀ x ∈ xs, ∀ p, f x = some p → g x = p) →
        ps = xs.map g ∧ ∀ x ∈ xs, ∃ p, f x = some p
  | [], _, _, h, _, _ => by
    injection h with hp; exact ⟨hp.symm, fun _ hm => nomatch hm⟩
  | x :: xs, f, _, h, g, hg => by
    unfold sampleListBounded at h
    rcases hfx : f x with _ | p <;> rw [hfx] at h; · cases h
    rcases hxs : sampleListBounded xs f with _ | ps' <;> rw [hxs] at h; · cases h
    dsimp only at h; rw [forcePoly_eq] at h; injection h with hps; subst hps
    obtain ⟨hps'_eq, hmem⟩ := sampleListBounded_sound xs f hxs g
      (fun y hy q hfy => hg y (List.mem_cons_of_mem _ hy) q hfy)
    refine ⟨by simp [hg x List.mem_cons_self p hfx, hps'_eq], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨p, hfx⟩
    · exact hmem y hy'

@[expose] def sampleMatRowsBounded (maxExtra k : Nat) (rho32 : List (BitVec 8)) (transpose : Bool) :
    List Nat → Option (List (Array Poly))
  | [] => some []
  | r :: rs =>
    let row? := sampleListBounded (List.range k) fun c =>
      let (i, j) := if transpose then (c, r) else (r, c)
      sampleNttBounded maxExtra (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
    match row?, sampleMatRowsBounded maxExtra k rho32 transpose rs with
    | some ps, some rows => forcePolyList ps fun ps' => some (Array.mk ps' :: rows)
    | _, _ => none

/-- Computable bounded-fuel `k × k` NTT matrix sampler (`sampleMatrixWith sampleNtt`). -/
@[expose] def sampleMatrixBounded (maxExtra k : Nat) (rho : List (BitVec 8)) (transpose : Bool) :
    Option (Array (Array Poly)) :=
  forceListBV8 (rho.take 32) fun rho32 =>
  match sampleMatRowsBounded maxExtra k rho32 transpose (List.range k) with
  | some rows => some (Array.mk rows)
  | none => none

private theorem sampleMatRowsBounded_sound (maxExtra k : Nat) (rho32 : List (BitVec 8))
    (transpose : Bool) :
    ∀ (rs : List Nat) {rows : List (Array Poly)},
      sampleMatRowsBounded maxExtra k rho32 transpose rs = some rows →
      rows =
        (rs.map fun r =>
          Array.ofFn (n := k) fun ⟨c, _⟩ =>
            let (i, j) := if transpose then (c, r) else (r, c)
            sampleNtt (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])) ∧
      (∀ r ∈ rs, ∀ c < k,
        let (i, j) := if transpose then (c, r) else (r, c)
        Shake128SeedTerminates (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))
  | [], _, h => by injection h with hr; exact ⟨hr.symm, fun _ hm => nomatch hm⟩
  | r :: rs, _, h => by
    unfold sampleMatRowsBounded at h
    let f : Nat → Option Poly := fun c =>
      let (i, j) := if transpose then (c, r) else (r, c)
      sampleNttBounded maxExtra (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
    change (match sampleListBounded (List.range k) f,
        sampleMatRowsBounded maxExtra k rho32 transpose rs with
      | some ps, some rows' => forcePolyList ps fun ps' => some (Array.mk ps' :: rows')
      | _, _ => none) = _ at h
    rcases hrow : sampleListBounded (List.range k) f with _ | ps <;> rw [hrow] at h; · cases h
    rcases hrest : sampleMatRowsBounded maxExtra k rho32 transpose rs with _ | rows' <;>
      rw [hrest] at h; · cases h
    dsimp only at h; rw [forcePolyList_eq] at h; injection h with hrows; subst hrows
    obtain ⟨hps_eq, hrow_mem⟩ := sampleListBounded_sound (List.range k) f hrow
      (fun c =>
        let (i, j) := if transpose then (c, r) else (r, c)
        sampleNtt (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))
      (fun c _ p hfc => by
        dsimp only [f] at hfc ⊢; cases transpose <;> exact (sampleNtt_eq_of_bounded hfc).1)
    obtain ⟨hrows'_eq, hterm_rest⟩ :=
      sampleMatRowsBounded_sound maxExtra k rho32 transpose rs hrest
    refine ⟨congrArg₂ List.cons ?_ hrows'_eq, fun r' hr' c hc => ?_⟩
    · apply Array.ext
      · simp [hps_eq]
      · intro c _ _; simp [hps_eq, Array.getElem_ofFn, List.getElem_map, List.getElem_range]
    · rcases List.mem_cons.mp hr' with rfl | hr'_rs
      · obtain ⟨_, hfp⟩ := hrow_mem c (List.mem_range.mpr hc)
        dsimp only [f] at hfp; cases transpose <;> exact (sampleNtt_eq_of_bounded hfp).2
      · exact hterm_rest r' hr'_rs c hc

theorem sampleMatrix_eq_of_bounded {maxExtra k : Nat} {rho : List (BitVec 8)} {transpose : Bool}
    {mat : Array (Array Poly)}
    (h : sampleMatrixBounded maxExtra k rho transpose = some mat) :
    sampleMatrixWith sampleNtt k rho transpose = mat ∧
    Shake128MatrixTerminates rho k := by
  unfold sampleMatrixBounded at h; rw [forceListBV8_eq] at h
  rcases hrows : sampleMatRowsBounded maxExtra k (rho.take 32) transpose (List.range k) with
    _ | rows <;> rw [hrows] at h; · cases h
  injection h with hmat; subst hmat
  obtain ⟨hrows_eq, hterm⟩ :=
    sampleMatRowsBounded_sound maxExtra k (rho.take 32) transpose (List.range k) hrows
  refine ⟨?_, fun i j hi hj => ?_⟩
  · unfold sampleMatrixWith; apply Array.ext
    · simp [hrows_eq]
    · intro r _ _; simp [hrows_eq, Array.getElem_ofFn, List.getElem_map, List.getElem_range]
  · cases transpose
    · exact hterm i (List.mem_range.mpr hi) j hj
    · exact hterm j (List.mem_range.mpr hj) i hi

/-! ## 3. Computable Bounded-Fuel `kyber1024Encaps` and `kyber1024Decaps` -/

/-- Default extra-block fuel (`6` extra SHAKE-128 blocks = `9` total blocks = `1512` bytes = `504`
12-bit candidates per `SampleNTT` call; failure probability `< 2^{-180}`). -/
abbrev defaultKyberFuel : Nat := 6

/-- Fast computable `kyber1024Encaps` runner given a precomputed `Aᵀ` matrix and `tHat` vector. -/
@[expose] def kyber1024EncapsPrecompFast (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (pk1568 rand32 : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  forceListBV8 (pk1568.take 1568) fun pk =>
  forceListBV8 (sha3_256Fast (rand32.take 32)) fun m =>
  forceListBV8 (sha3_256Fast pk) fun hPk =>
  forceListBV8 (sha3_512Fast (m ++ hPk)) fun kr =>
  let kBar := kr.take 32
  let r := (kr.drop 32).take 32
  let (c1, c2) := indCpaEncryptPrecomp 4 11 5 aTrans tHat m r
  forceListBV8 (c1 ++ c2) fun ct =>
  forceListBV8 (shake256Fast 32 (kBar ++ sha3_256Fast ct)) fun ss =>
  ((toByteVec 1568 ct).toList, (toByteVec 32 ss).toList)

/-- Computable bounded-fuel runner for `kyber1024Encaps`. -/
@[expose] def kyber1024EncapsBounded (maxExtra : Nat) (pk1568 rand32 : List (BitVec 8)) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  forceListBV8 (pk1568.take 1568) fun pk =>
  let rho := (pk.drop 1536).take 32
  match sampleMatrixBounded maxExtra 4 rho false with
  | none => none
  | some aTrans =>
    let tHat := arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((pk.drop (384 * i)).take 384)
    some (kyber1024EncapsPrecompFast aTrans tHat pk rand32)

private theorem arrayOfFnFast_byteDecodeMod (k : Nat) (bs : List (BitVec 8)) :
    (arrayOfFnFast k fun i => byteDecodeModFast 12 ((bs.drop (384 * i)).take 384)) =
      Array.ofFn (n := k) fun ⟨i, _⟩ => byteDecodeMod 12 ((bs.drop (384 * i)).take 384) := by
  rw [arrayOfFnFast_eq]; apply congrArg Array.ofFn; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _

theorem kyber1024EncapsPrecompFast_eq (pk1568 rand32 : List (BitVec 8))
    (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (ha : aTrans = sampleMatrixWith sampleNtt 4 (((pk1568.take 1568).drop 1536).take 32) false)
    (ht : tHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((pk1568.take 1568).drop (384 * i)).take 384)) :
    kyber1024EncapsPrecompFast aTrans tHat (pk1568.take 1568) rand32 =
      kyber1024Encaps pk1568 rand32 := by
  unfold kyber1024EncapsPrecompFast kyber1024Encaps kyber1024EncapsWith
  have htake : (pk1568.take 1568).take 1568 = pk1568.take 1568 := by
    rw [List.take_take, Nat.min_self]
  simp only [forceListBV8_eq, htake, sha3_256Fast_eq, sha3_512Fast_eq, shake256Fast_eq]
  rw [indCpaEncryptPrecomp_eq 4 11 5 (pk1568.take 1568) _ _ aTrans tHat ha ht]

/-- Soundness of `kyber1024EncapsBounded`: whenever it returns `some y`, `kyber1024Encaps` equals `y`. -/
theorem kyber1024Encaps_eq_of_bounded {maxExtra : Nat} {pk1568 rand32 : List (BitVec 8)}
    {y : List (BitVec 8) × List (BitVec 8)}
    (h : kyber1024EncapsBounded maxExtra pk1568 rand32 = some y) :
    kyber1024Encaps pk1568 rand32 = y := by
  unfold kyber1024EncapsBounded at h; rw [forceListBV8_eq] at h; dsimp only at h
  rcases hm : sampleMatrixBounded maxExtra 4 (((pk1568.take 1568).drop 1536).take 32) false with
    _ | aTrans <;> rw [hm] at h; · cases h
  injection h with hy; subst hy
  exact (kyber1024EncapsPrecompFast_eq pk1568 rand32 aTrans _
    (sampleMatrix_eq_of_bounded hm).1.symm (arrayOfFnFast_byteDecodeMod 4 _)).symm

/-- Soundness of `kyber1024EncapsBounded` lifted to `kyber1024EncapsVec` (`realPqxdhPrims.encaps`). -/
theorem kyber1024EncapsVec_eq_of_bounded {maxExtra : Nat}
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32)
    {ct ss : List (BitVec 8)}
    (h : kyber1024EncapsBounded maxExtra pk.toList rand.toList = some (ct, ss)) :
    (kyber1024EncapsVec pk rand).1.toList = ct ∧
    (kyber1024EncapsVec pk rand).2.toList = ss := by
  have heq := kyber1024Encaps_eq_of_bounded h
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Fast computable `kyber1024Decaps` runner given precomputed `Aᵀ`, `tHat`, and `sHat` (handles
BOTH valid roundtrip ciphertexts `ct == c1' ++ c2'` and malformed implicit-rejection ciphertexts
`ct != c1' ++ c2'`). -/
@[expose] def kyber1024DecapsPrecompFast (aTrans : Array (Array Poly)) (tHat sHat : Array Poly)
    (sk3168 ct1568 : List (BitVec 8)) : List (BitVec 8) :=
  forceListBV8 ((sk3168.drop 3104).take 32) fun hPk =>
  forceListBV8 ((sk3168.drop 3136).take 32) fun z =>
  forceListBV8 (ct1568.take 1568) fun ct =>
  forceListBV8 (indCpaDecryptPrecomp 4 11 5 sHat ct) fun m' =>
  forceListBV8 (sha3_512Fast (m' ++ hPk)) fun kr =>
  let kBar' := kr.take 32
  let r' := (kr.drop 32).take 32
  forceListBV8 (shake256Fast 32 (z ++ ct)) fun kRejPre =>
  let (c1', c2') := indCpaEncryptPrecomp 4 11 5 aTrans tHat m' r'
  forceListBV8 (sha3_256Fast ct) fun hCt =>
  let ssGood := shake256Fast 32 (kBar' ++ hCt)
  let ssRej := shake256Fast 32 (kRejPre ++ hCt)
  let ss := if ct == c1' ++ c2' then ssGood else ssRej
  (toByteVec 32 ss).toList

/-- Computable bounded-fuel runner for `kyber1024Decaps` (both valid and implicit-rejecting `ct`). -/
@[expose] def kyber1024DecapsBounded (maxExtra : Nat) (sk3168 ct1568 : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  forceListBV8 (sk3168.take 1536) fun skPke =>
  forceListBV8 ((sk3168.drop 1536).take 1568) fun pk =>
  let rho := (pk.drop 1536).take 32
  match sampleMatrixBounded maxExtra 4 rho false with
  | none => none
  | some aTrans =>
    let tHat := arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((pk.drop (384 * i)).take 384)
    let sHat := arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((skPke.drop (384 * i)).take 384)
    some (kyber1024DecapsPrecompFast aTrans tHat sHat sk3168 ct1568)

theorem kyber1024DecapsPrecompFast_eq (sk3168 ct1568 : List (BitVec 8))
    (aTrans : Array (Array Poly)) (tHat sHat : Array Poly)
    (ha : aTrans = sampleMatrixWith sampleNtt 4
      ((((sk3168.drop 1536).take 1568).drop 1536).take 32) false)
    (ht : tHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 ((((sk3168.drop 1536).take 1568).drop (384 * i)).take 384))
    (hs : sHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((sk3168.take 1536).drop (384 * i)).take 384)) :
    kyber1024DecapsPrecompFast aTrans tHat sHat sk3168 ct1568 =
      kyber1024Decaps sk3168 ct1568 := by
  unfold kyber1024DecapsPrecompFast kyber1024Decaps kyber1024DecapsWith
  simp only [forceListBV8_eq, sha3_256Fast_eq, sha3_512Fast_eq, shake256Fast_eq]
  rw [indCpaDecryptPrecomp_eq 4 11 5 (sk3168.take 1536) (ct1568.take 1568) sHat hs]
  rw [indCpaEncryptPrecomp_eq 4 11 5 ((sk3168.drop 1536).take 1568) _ _ aTrans tHat ha ht]

/-- Soundness of `kyber1024DecapsBounded`: whenever it returns `some ss`, `kyber1024Decaps` equals `ss`. -/
theorem kyber1024Decaps_eq_of_bounded {maxExtra : Nat} {sk3168 ct1568 ss : List (BitVec 8)}
    (h : kyber1024DecapsBounded maxExtra sk3168 ct1568 = some ss) :
    kyber1024Decaps sk3168 ct1568 = ss := by
  unfold kyber1024DecapsBounded at h; simp only [forceListBV8_eq] at h
  rcases hm : sampleMatrixBounded maxExtra 4
      ((((sk3168.drop 1536).take 1568).drop 1536).take 32) false with
    _ | aTrans <;> rw [hm] at h; · cases h
  injection h with hss; subst hss
  exact (kyber1024DecapsPrecompFast_eq sk3168 ct1568 aTrans _ _
    (sampleMatrix_eq_of_bounded hm).1.symm
    (arrayOfFnFast_byteDecodeMod 4 _) (arrayOfFnFast_byteDecodeMod 4 _)).symm

/-- Soundness of `kyber1024DecapsBounded` lifted to `kyber1024DecapsVec` (`realPqxdhPrims.decaps`). -/
theorem kyber1024DecapsVec_eq_of_bounded {maxExtra : Nat}
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    {ss : List (BitVec 8)}
    (h : kyber1024DecapsBounded maxExtra sk.toList ct.toList = some ss) :
    (kyber1024DecapsVec sk ct).toList = ss :=
  kyber1024Decaps_eq_of_bounded h

/-! ## 4. Certified Witness-Seed Re-exports -/

private theorem compKyberE0_length : compKyberE0.length = 32 := by decide +kernel
private theorem compKyberSk_length : compKyberSk.length = 3168 := by decide +kernel

/-- Certified witness encapsulation & decapsulation on `(compKyberPk, compKyberSk, compKyberE0)`
from `CompHooks0RealKyber`. -/
theorem compKyberRow0_encaps_decaps :
    kyber1024Encaps compKyberPk compKyberE0 = (compKyberCt0, compKyberSs0) ∧
    kyber1024Decaps compKyberSk compKyberCt0 = compKyberSs0 := by
  have he := congrFun₂ kyberEncapsHybrid_eq
    ⟨compKyberPk, compKyberPk_length⟩ ⟨compKyberE0, compKyberE0_length⟩
  have hd := congrFun₂ kyberDecapsHybrid_eq
    ⟨compKyberSk, compKyberSk_length⟩ ⟨compKyberCt0, compKyberCt0_length⟩
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid,
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid,
    List.Vector.toList, beq_self_eq_true, ↓reduceIte] at he hd
  exact ⟨Prod.ext (congrArg (fun p => p.1.toList) he).symm
    (congrArg (fun p => p.2.toList) he).symm, (congrArg List.Vector.toList hd).symm⟩

end Symbolic.BugInjection.Proofs.RealPrims.KyberEval
