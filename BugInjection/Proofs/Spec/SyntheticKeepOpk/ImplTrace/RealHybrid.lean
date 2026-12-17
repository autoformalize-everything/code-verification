/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.KyberCertEnc -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberKey
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat01
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat23
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberSplit
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256CertDefs
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256Cert0
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256Cert1
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256Cert2
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256Cert3
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256Cert4
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Sha256Cert5
import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.KyberCertDec

/-!
# Certified Real-Crypto Hybrid Primitive Tables for `KeepOpkCli`

Combines the parallel `rfl_kernel` certificates across:
* SHA-256 (`Sha256Cert0..5`, all 193 rows across `keepOpkSha256Bucket 0..63`),
* Kyber-1024 (`KyberCertEnc` / `KyberCertDec` delegating fallback to `CompHooks0RealKyber`),

and exports `koSha256CompressTabled`, `koSha256CompressTabled_eq_spqr`,
`koKyberEncapsHybrid`, `koKyberEncapsHybrid_eq`, `koKyberDecapsHybrid`, and
`koKyberDecapsHybrid_eq`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.RealHybrid

open CryptoGames.HMAC (ShaState)
open CryptoGames.MLKEM (
  Poly byteDecodeMod kyber1024Decaps kyber1024DecapsVec kyber1024Encaps kyber1024EncapsVec
  mlkem768Incremental mlkem768ValidPk sampleMatrixWith sampleNtt
)
open CryptoGames.SHA3 (sha3_256List)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.LibsignalSpqrV1 (MlKem sha256Compress)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (shaStateBytes shaStateOfBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks shaStateOfBytes_shaStateBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (bytesToNat)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  checkInitEqAt checkRecvPrekeyEqAt checkSendEqAt sha256CompressTabled sha256CompressTabled_eq_spqr
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq arrayOfFnFast_eq forceListBV8_eq sha3_256Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber (
  kyberDecapsHybrid kyberDecapsHybrid_eq kyberEncapsHybrid kyberEncapsHybrid_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  byteDecodeModFast_eq checkMatrixRowFast checkMatrixRowFast_sound kyberRow_sound
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberKey (kyber_key_lits_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberATLit compKyberHPkLit compKyberPk compKyberPk_length compKyberSHatLit compKyberSk
  compKyberTHatLit
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat01 (kyber_mat_01_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat23 (kyber_mat_23_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberSplit (
  checkKyberKeyLits checkKyberRow_of_split
)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0 (
  keepOpkHooks0 keepOpkSha256Bucket
)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.KyberCertDec (ko_kyber_row1_dec_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.KyberCertEnc (
  koKyberCt1 koKyberCt1_length koKyberE1 koKyberSs1 koKyberSs1_length ko_kyber_row1_enc_ok
)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256CertDefs (
  koShaBucket_ok_of_range koShaRowCertOk
)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256Cert0 (ko_sha256_range0_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256Cert1 (ko_sha256_range1_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256Cert2 (ko_sha256_range2_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256Cert3 (ko_sha256_range3_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256Cert4 (ko_sha256_range4_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Sha256Cert5 (ko_sha256_range5_ok)

public section
set_option autoImplicit false

/-! ## 1. Certified Bucketed SHA-256 (`koSha256CompressTabled = sha256Compress`) -/

private theorem leBytes_bytesToNat : ∀ bs : HwBytes, leBytes bs.length (bytesToNat bs) = bs
  | [] => rfl
  | b :: bs => by
    have h1 : BitVec.ofNat 8 (b.toNat + 256 * bytesToNat bs) = b := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h2 : (b.toNat + 256 * bytesToNat bs) / 256 = bytesToNat bs := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    simp only [List.length_cons, leBytes, bytesToNat, h1, h2, leBytes_bytesToNat bs]

private theorem koShaBucket_all_ok {b : Nat} (hb : b < 64) :
    (keepOpkSha256Bucket b).all koShaRowCertOk = true := by
  by_cases h0 : b < 5
  · exact koShaBucket_ok_of_range ko_sha256_range0_ok (by omega) h0
  · by_cases h1 : b < 19
    · exact koShaBucket_ok_of_range ko_sha256_range1_ok (by omega) h1
    · by_cases h2 : b < 26
      · exact koShaBucket_ok_of_range ko_sha256_range2_ok (by omega) h2
      · by_cases h3 : b < 41
        · exact koShaBucket_ok_of_range ko_sha256_range3_ok (by omega) h3
        · by_cases h4 : b < 53
          · exact koShaBucket_ok_of_range ko_sha256_range4_ok (by omega) h4
          · exact koShaBucket_ok_of_range ko_sha256_range5_ok (by omega) hb

/-- Bucketed table-accelerated SHA-256 compression covering all 193 rows of `keepOpkSha256Bucket`. -/
@[expose] def koSha256CompressTabled (st : ShaState) (blk : List (BitVec 8)) : ShaState :=
  let stBytes := shaStateBytes st
  if stBytes.length == 32 && blk.length == 64 then
    let kSt := bytesToNat stBytes
    let kBlk := bytesToNat blk
    match (keepOpkSha256Bucket (kBlk % 64)).find? (fun r => (r.1 == kSt) && (r.2.1 == kBlk)) with
    | some (_, _, outNat) => shaStateOfBytes (leBytes 32 outNat)
    | none => sha256CompressTabled st blk
  else
    sha256CompressTabled st blk

theorem koSha256CompressTabled_eq_spqr : koSha256CompressTabled = sha256Compress := by
  rw [← sha256CompressTabled_eq_spqr]
  funext st blk
  unfold koSha256CompressTabled
  dsimp only
  split_ifs with hlen
  · obtain ⟨hl1, hl2⟩ := (Bool.and_eq_true _ _).mp hlen
    have hst_len : (shaStateBytes st).length = 32 := beq_iff_eq.mp hl1
    have hblk_len : blk.length = 64 := beq_iff_eq.mp hl2
    set kSt := bytesToNat (shaStateBytes st)
    set kBlk := bytesToNat blk
    cases hfind : (keepOpkSha256Bucket (kBlk % 64)).find? (fun r => (r.1 == kSt) && (r.2.1 == kBlk)) with
    | none => rfl
    | some r =>
      rcases r with ⟨rSt, rBlk, rOut⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hpred
      have hbucket := koShaBucket_all_ok (Nat.mod_lt kBlk (by decide))
      have hcert := List.all_eq_true.mp hbucket (rSt, rBlk, rOut) hmem
      unfold koShaRowCertOk at hcert
      dsimp only at he1 he2 hcert ⊢
      have hst_eq : shaStateOfBytes (leBytes 32 rSt) = st := by
        rw [beq_iff_eq.mp he1, ← hst_len, leBytes_bytesToNat, shaStateOfBytes_shaStateBytes]
      have hblk_eq : leBytes 64 rBlk = blk := by
        rw [beq_iff_eq.mp he2, ← hblk_len, leBytes_bytesToNat]
      rw [hst_eq, hblk_eq] at hcert
      have hout := congrArg shaStateOfBytes (beq_iff_eq.mp hcert)
      rw [shaStateOfBytes_shaStateBytes] at hout
      exact hout.symm
  · rfl

/-! ## 2. Certified Kyber-1024 Hybrid (`koKyberEncapsHybrid`, `koKyberDecapsHybrid`) -/

private theorem list_eq_of_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    injection h with hxy htl
    rw [hinj hxy, list_eq_of_map hinj htl]

private theorem arrayPoly_eq_of_map_toList {v : Array Poly} {n : Nat} {f : Nat → Poly}
    (h : v.toList.map Array.toList = (List.range n).map (fun i => (f i).toList)) :
    v = Array.ofFn (n := n) fun ⟨i, _⟩ => f i := by
  have hinj : Function.Injective (Array.toList (α := Nat)) :=
    fun ⟨a⟩ ⟨b⟩ hab => congrArg Array.mk hab
  have hlist : v.toList = (List.range n).map f := by
    apply list_eq_of_map hinj
    rw [List.map_map]
    exact h
  rcases v with ⟨xs⟩
  dsimp only at hlist
  subst hlist
  exact arrayOfFnFast_eq n f

private theorem kyber_aMat_eq_of_rows {aMat : Array (Array Poly)} {rho : List (BitVec 8)}
    (hlen : aMat.size = 4)
    (hm01 : (checkMatrixRowFast 4 0 rho false (arrayGetDFast aMat 0 (Array.mk [])) &&
             checkMatrixRowFast 4 1 rho false (arrayGetDFast aMat 1 (Array.mk []))) = true)
    (hm23 : (checkMatrixRowFast 4 2 rho false (arrayGetDFast aMat 2 (Array.mk [])) &&
             checkMatrixRowFast 4 3 rho false (arrayGetDFast aMat 3 (Array.mk []))) = true) :
    aMat = sampleMatrixWith sampleNtt 4 rho false := by
  rcases (Bool.and_eq_true _ _).mp hm01 with ⟨hm0, hm1⟩
  rcases (Bool.and_eq_true _ _).mp hm23 with ⟨hm2, hm3⟩
  unfold sampleMatrixWith
  apply Array.ext
  · rw [hlen, Array.size_ofFn]
  · intro r hr1 hr2
    rw [Array.getElem_ofFn]
    have hget : aMat[r]'hr1 = arrayGetDFast aMat r (Array.mk []) := by
      rw [arrayGetDFast_eq]
      simp [Array.getD, hr1]
    have hr : r < 4 := by simpa using hr2
    rcases r with _ | _ | _ | _ | r
    · rw [hget, checkMatrixRowFast_sound hm0]
    · rw [hget, checkMatrixRowFast_sound hm1]
    · rw [hget, checkMatrixRowFast_sound hm2]
    · rw [hget, checkMatrixRowFast_sound hm3]
    · omega

private theorem ko_kyber_row1_unpacked :
    kyber1024Encaps compKyberPk koKyberE1 = (koKyberCt1, koKyberSs1) ∧
    kyber1024Decaps compKyberSk koKyberCt1 = koKyberSs1 := by
  have hkey := kyber_key_lits_ok
  unfold checkKyberKeyLits at hkey
  rw [forceListBV8_eq, forceListBV8_eq] at hkey
  rcases (Bool.and_eq_true _ _).mp hkey with ⟨hkey4, hsk_hpk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey4 with ⟨hkey3, hsk_pk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey3 with ⟨hkey2, hhPk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey2 with ⟨hkey1, hsHat'⟩
  rcases (Bool.and_eq_true _ _).mp hkey1 with ⟨hlen', htHat'⟩
  have haTrans :
      compKyberATLit = sampleMatrixWith sampleNtt 4 ((compKyberPk.drop 1536).take 32) false :=
    kyber_aMat_eq_of_rows (beq_iff_eq.mp hlen') kyber_mat_01_ok kyber_mat_23_ok
  have htHat : compKyberTHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ => byteDecodeMod 12 ((compKyberPk.drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList (beq_iff_eq.mp htHat')]
    apply congrArg (Array.ofFn (n := 4)); funext ⟨i, _⟩; exact byteDecodeModFast_eq 12 _
  have hsHat : compKyberSHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        byteDecodeMod 12 (((compKyberSk.take 1536).drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList (beq_iff_eq.mp hsHat')]
    apply congrArg (Array.ofFn (n := 4)); funext ⟨i, _⟩; exact byteDecodeModFast_eq 12 _
  have hhPk : compKyberHPkLit = sha3_256List compKyberPk := by
    rw [beq_iff_eq.mp hhPk', sha3_256Fast_eq]
  have hsk_pk : (compKyberSk.drop 1536).take 1568 = compKyberPk := beq_iff_eq.mp hsk_pk'
  have hsk_hpk : (compKyberSk.drop 3104).take 32 = compKyberHPkLit := beq_iff_eq.mp hsk_hpk'
  have r1 := checkKyberRow_of_split ko_kyber_row1_enc_ok ko_kyber_row1_dec_ok
  exact kyberRow_sound compKyberPk_length koKyberCt1_length koKyberSs1_length
    haTrans htHat hsHat hhPk hsk_pk hsk_hpk r1

private theorem vec_mk_toList {α : Type} {n : Nat} (xs : List α) (h : xs.length = n) :
    List.Vector.toList ⟨xs, h⟩ = xs := rfl

private theorem kyber1024EncapsVec_fst_toList
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (kyber1024EncapsVec pk rand).1.toList = (kyber1024Encaps pk.toList rand.toList).1 := by
  dsimp only [kyber1024EncapsVec, List.Vector.toList]

private theorem kyber1024EncapsVec_snd_toList
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (kyber1024EncapsVec pk rand).2.toList = (kyber1024Encaps pk.toList rand.toList).2 := by
  dsimp only [kyber1024EncapsVec, List.Vector.toList]

private theorem kyber1024DecapsVec_toList
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    (kyber1024DecapsVec sk ct).toList = kyber1024Decaps sk.toList ct.toList := by
  dsimp only [kyber1024DecapsVec, List.Vector.toList]

/-- Table-accelerated Kyber-1024 encaps covering `koKyberE1` and delegating row 0 (`compKyberE0`)
to `CompHooks0RealKyber.kyberEncapsHybrid`. -/
@[expose] noncomputable def koKyberEncapsHybrid
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    List.Vector (BitVec 8) 1568 × List.Vector (BitVec 8) 32 :=
  if pk.toList == compKyberPk && rand.toList == koKyberE1 then
    (⟨koKyberCt1, koKyberCt1_length⟩, ⟨koKyberSs1, koKyberSs1_length⟩)
  else
    kyberEncapsHybrid pk rand

/-- Table-accelerated Kyber-1024 decaps covering `koKyberCt1` and delegating row 0 (`compKyberCt0`)
to `CompHooks0RealKyber.kyberDecapsHybrid`. -/
@[expose] noncomputable def koKyberDecapsHybrid
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    List.Vector (BitVec 8) 32 :=
  if sk.toList == compKyberSk && ct.toList == koKyberCt1 then
    ⟨koKyberSs1, koKyberSs1_length⟩
  else
    kyberDecapsHybrid sk ct

theorem koKyberEncapsHybrid_eq : koKyberEncapsHybrid = kyber1024EncapsVec := by
  obtain ⟨he1, _⟩ := ko_kyber_row1_unpacked
  funext pk rand
  unfold koKyberEncapsHybrid
  by_cases h : (pk.toList == compKyberPk && rand.toList == koKyberE1) = true
  · simp only [h, ↓reduceIte]
    obtain ⟨hpk, hr1⟩ := (Bool.and_eq_true _ _).mp h
    apply Prod.ext <;> apply List.Vector.eq
    · rw [vec_mk_toList, kyber1024EncapsVec_fst_toList, beq_iff_eq.mp hpk, beq_iff_eq.mp hr1, he1]
    · rw [vec_mk_toList, kyber1024EncapsVec_snd_toList, beq_iff_eq.mp hpk, beq_iff_eq.mp hr1, he1]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact congrFun (congrFun kyberEncapsHybrid_eq pk) rand

theorem koKyberDecapsHybrid_eq : koKyberDecapsHybrid = kyber1024DecapsVec := by
  obtain ⟨_, hd1⟩ := ko_kyber_row1_unpacked
  funext sk ct
  unfold koKyberDecapsHybrid
  by_cases h : (sk.toList == compKyberSk && ct.toList == koKyberCt1) = true
  · simp only [h, ↓reduceIte]
    obtain ⟨hsk, hc1⟩ := (Bool.and_eq_true _ _).mp h
    apply List.Vector.eq
    rw [vec_mk_toList, kyber1024DecapsVec_toList, beq_iff_eq.mp hsk, beq_iff_eq.mp hc1, hd1]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact congrFun (congrFun kyberDecapsHybrid_eq sk) ct

end

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.RealHybrid
