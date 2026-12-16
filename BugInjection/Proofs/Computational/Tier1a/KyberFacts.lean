/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberKey
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat01
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat23
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberRow0
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberRow1
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberRow2
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberSplit
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified Round-3 Kyber-1024 Evaluations & Termination (`KyberFacts`)

Self-contained `Symbolic`-free certified `kyberEncapsHybrid` / `kyberDecapsHybrid`
and `Kyber1024{Encaps,Decaps}Terminates` certificates for `compKyberPk`/`compKyberSk`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1a.KyberFacts

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.MLKEM
open CryptoGames.SHA3 (sha3_256List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq arrayOfFnFast_eq forceListBV8_eq
  leBytesFast_length sha3_256Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberKey (kyber_key_lits_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat01 (kyber_mat_01_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat23 (kyber_mat_23_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberRow0 (kyber_row0_enc_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberRow1 (kyber_row1_enc_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberRow2 (kyber_row2_enc_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberSplit

private theorem kyber_row0_dec_ok_pure :
    checkKyberRowDec compKyberSHatLit compKyberHPkLit
      compKyberE0 compKyberCt0 compKyberSs0 = true := by rfl_kernel

private theorem kyber_row1_dec_ok_pure :
    checkKyberRowDec compKyberSHatLit compKyberHPkLit
      compKyberE1 compKyberCt1 compKyberSs1 = true := by rfl_kernel

private theorem kyber_row2_dec_ok_pure :
    checkKyberRowDec compKyberSHatLit compKyberHPkLit
      compKyberE2 compKyberCt2 compKyberSs2 = true := by rfl_kernel

private theorem arrayPoly_eq_of_map_toList {v : Array Poly} {n : Nat} {f : Nat → Poly}
    (h : v.toList.map Array.toList = (List.range n).map (fun i => (f i).toList)) :
    v = Array.ofFn (n := n) fun ⟨i, _⟩ => f i := by
  have hinj : ∀ {xs ys : List Poly}, xs.map Array.toList = ys.map Array.toList → xs = ys := by
    intro xs; induction xs with
    | nil => rintro (_ | _) h <;> [rfl; cases h]
    | cons _ _ ih =>
      rintro (_ | _) h
      · cases h
      · injection h with h1 h2; rw [Array.ext' h1, ih h2]
  have hlist : v.toList = (List.range n).map f := hinj (by rwa [List.map_map])
  rcases v with ⟨xs⟩; dsimp only at hlist; subst hlist; exact arrayOfFnFast_eq n f

private theorem kyber_rows_unpacked :
    (kyber1024Encaps compKyberPk compKyberE0 = (compKyberCt0, compKyberSs0) ∧
     kyber1024Decaps compKyberSk compKyberCt0 = compKyberSs0) ∧
    (kyber1024Encaps compKyberPk compKyberE1 = (compKyberCt1, compKyberSs1) ∧
     kyber1024Decaps compKyberSk compKyberCt1 = compKyberSs1) ∧
    (kyber1024Encaps compKyberPk compKyberE2 = (compKyberCt2, compKyberSs2) ∧
     kyber1024Decaps compKyberSk compKyberCt2 = compKyberSs2) := by
  have hkey := kyber_key_lits_ok
  unfold checkKyberKeyLits at hkey
  simp only [forceListBV8_eq, Bool.and_eq_true, beq_iff_eq] at hkey
  rcases hkey with ⟨⟨⟨⟨⟨hlen, htHat'⟩, hsHat'⟩, hhPk'⟩, hsk_pk⟩, hsk_hpk⟩
  have haMat : compKyberATLit =
      sampleMatrixWith sampleNtt 4 ((compKyberPk.drop 1536).take 32) false := by
    have h01 := (Bool.and_eq_true _ _).mp kyber_mat_01_ok
    have h23 := (Bool.and_eq_true _ _).mp kyber_mat_23_ok
    unfold sampleMatrixWith; apply Array.ext
    · rw [Array.size_ofFn]; exact hlen
    · intro r hr1 hr2
      rw [Array.getElem_ofFn]
      have hget : compKyberATLit[r]'hr1 = arrayGetDFast compKyberATLit r (Array.mk []) := by
        rw [arrayGetDFast_eq]; simp [Array.getD, hr1]
      have hr : r < 4 := by simpa using hr2
      rcases r with _ | _ | _ | _ | r
      · rw [hget, checkMatrixRowFast_sound h01.1]
      · rw [hget, checkMatrixRowFast_sound h01.2]
      · rw [hget, checkMatrixRowFast_sound h23.1]
      · rw [hget, checkMatrixRowFast_sound h23.2]
      · omega
  have htHat : compKyberTHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ => byteDecodeMod 12 ((compKyberPk.drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList htHat']
    exact congrArg (Array.ofFn (n := 4)) (funext fun ⟨_, _⟩ => byteDecodeModFast_eq 12 _)
  have hsHat : compKyberSHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        byteDecodeMod 12 (((compKyberSk.take 1536).drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList hsHat']
    exact congrArg (Array.ofFn (n := 4)) (funext fun ⟨_, _⟩ => byteDecodeModFast_eq 12 _)
  have hhPk : compKyberHPkLit = sha3_256List compKyberPk := by rw [hhPk', sha3_256Fast_eq]
  exact ⟨kyberRow_sound compKyberPk_length compKyberCt0_length compKyberSs0_length
           haMat htHat hsHat hhPk hsk_pk hsk_hpk
           (checkKyberRow_of_split kyber_row0_enc_ok kyber_row0_dec_ok_pure),
         kyberRow_sound compKyberPk_length compKyberCt1_length compKyberSs1_length
           haMat htHat hsHat hhPk hsk_pk hsk_hpk
           (checkKyberRow_of_split kyber_row1_enc_ok kyber_row1_dec_ok_pure),
         kyberRow_sound compKyberPk_length compKyberCt2_length compKyberSs2_length
           haMat htHat hsHat hhPk hsk_pk hsk_hpk
           (checkKyberRow_of_split kyber_row2_enc_ok kyber_row2_dec_ok_pure)⟩

noncomputable def kyberEncapsHybrid
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    List.Vector (BitVec 8) 1568 × List.Vector (BitVec 8) 32 :=
  if pk.toList == compKyberPk then
    if rand.toList == compKyberE0 then
      (⟨compKyberCt0, compKyberCt0_length⟩, ⟨compKyberSs0, compKyberSs0_length⟩)
    else if rand.toList == compKyberE1 then
      (⟨compKyberCt1, compKyberCt1_length⟩, ⟨compKyberSs1, compKyberSs1_length⟩)
    else if rand.toList == compKyberE2 then
      (⟨compKyberCt2, compKyberCt2_length⟩, ⟨compKyberSs2, compKyberSs2_length⟩)
    else kyber1024EncapsVec pk rand
  else kyber1024EncapsVec pk rand

noncomputable def kyberDecapsHybrid
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    List.Vector (BitVec 8) 32 :=
  if sk.toList == compKyberSk then
    if ct.toList == compKyberCt0 then ⟨compKyberSs0, compKyberSs0_length⟩
    else if ct.toList == compKyberCt1 then ⟨compKyberSs1, compKyberSs1_length⟩
    else if ct.toList == compKyberCt2 then ⟨compKyberSs2, compKyberSs2_length⟩
    else kyber1024DecapsVec sk ct
  else kyber1024DecapsVec sk ct

theorem ite_beq_eq {α β : Type} [BEq α] [LawfulBEq α] {x c : α} {y z : β}
    (h : x = c → y = z) : (if (x == c) = true then y else z) = z := by
  by_cases hc : (x == c) = true <;> simp [hc]
  exact h (beq_iff_eq.mp hc)

theorem ite3_beq_eq {α β : Type} [BEq α] [LawfulBEq α]
    {x c0 c1 c2 : α} {y0 y1 y2 z : β}
    (h0 : x = c0 → y0 = z) (h1 : x = c1 → y1 = z) (h2 : x = c2 → y2 = z) :
    (if (x == c0) = true then y0 else if (x == c1) = true then y1 else
      if (x == c2) = true then y2 else z) = z := by
  by_cases b0 : (x == c0) = true
  · simp [b0, h0 (beq_iff_eq.mp b0)]
  · by_cases b1 : (x == c1) = true
    · simp [b0, b1, h1 (beq_iff_eq.mp b1)]
    · by_cases b2 : (x == c2) = true
      · simp [b0, b1, b2, h2 (beq_iff_eq.mp b2)]
      · simp [b0, b1, b2]

theorem kyberEncapsHybrid_eq : kyberEncapsHybrid = kyber1024EncapsVec := by
  rcases kyber_rows_unpacked with ⟨⟨he0, _⟩, ⟨he1, _⟩, ⟨he2, _⟩⟩
  funext pk rand; unfold kyberEncapsHybrid
  have mkEq (ct ss : List (BitVec 8)) (hct : ct.length = 1568) (hss : ss.length = 32)
      (h : kyber1024Encaps pk.toList rand.toList = (ct, ss)) :
      ((⟨ct, hct⟩ : List.Vector _ 1568), (⟨ss, hss⟩ : List.Vector _ 32)) =
        kyber1024EncapsVec pk rand :=
    Prod.ext (List.Vector.eq _ _ (congrArg Prod.fst h).symm)
      (List.Vector.eq _ _ (congrArg Prod.snd h).symm)
  exact ite_beq_eq fun hpk => ite3_beq_eq
    (fun hr => mkEq _ _ _ _ (hpk ▸ hr ▸ he0))
    (fun hr => mkEq _ _ _ _ (hpk ▸ hr ▸ he1))
    (fun hr => mkEq _ _ _ _ (hpk ▸ hr ▸ he2))

theorem kyberDecapsHybrid_eq : kyberDecapsHybrid = kyber1024DecapsVec := by
  rcases kyber_rows_unpacked with ⟨⟨_, hd0⟩, ⟨_, hd1⟩, ⟨_, hd2⟩⟩
  funext sk ct; unfold kyberDecapsHybrid
  exact ite_beq_eq fun hsk => ite3_beq_eq
    (fun hc => List.Vector.eq _ _ (hsk ▸ hc ▸ hd0).symm)
    (fun hc => List.Vector.eq _ _ (hsk ▸ hc ▸ hd1).symm)
    (fun hc => List.Vector.eq _ _ (hsk ▸ hc ▸ hd2).symm)

theorem compKyberSk_length : compKyberSk.length = 3168 := by
  unfold compKyberSk; rw [List.length_drop, leBytesFast_length]

theorem kyber1024Decaps_compSk_ct :
    kyber1024Decaps compKyberSk compKyberCt0 = compKyberSs0 ∧
    kyber1024Decaps compKyberSk compKyberCt1 = compKyberSs1 ∧
    kyber1024Decaps compKyberSk compKyberCt2 = compKyberSs2 :=
  ⟨kyber_rows_unpacked.1.2, kyber_rows_unpacked.2.1.2, kyber_rows_unpacked.2.2.2⟩

/-- Concrete decapsulation equality for `(compKyberSk, compKyberCt0)`. -/
theorem kyber1024DecapsVec_compSk_ct0
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    (hsk : sk.toList = compKyberSk) (hct : ct.toList = compKyberCt0) :
    kyber1024DecapsVec sk ct = ⟨compKyberSs0, compKyberSs0_length⟩ :=
  List.Vector.eq _ _ (show kyber1024Decaps sk.toList ct.toList = _ from
    hsk ▸ hct ▸ kyber_rows_unpacked.1.2)

/-- Concrete decapsulation equality for `(compKyberSk, compKyberCt2)`. -/
theorem kyber1024DecapsVec_compSk_ct2
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    (hsk : sk.toList = compKyberSk) (hct : ct.toList = compKyberCt2) :
    kyber1024DecapsVec sk ct = ⟨compKyberSs2, compKyberSs2_length⟩ :=
  List.Vector.eq _ _ (show kyber1024Decaps sk.toList ct.toList = _ from
    hsk ▸ hct ▸ kyber_rows_unpacked.2.2.2)

/-- `SampleNTT` termination for `kyber1024::decapsulate` on `compKyberSk`. -/
theorem kyber1024DecapsTerminates_compSk : Kyber1024DecapsTerminates compKyberSk := by
  unfold Kyber1024DecapsTerminates Shake128MatrixTerminates
  rw [show (compKyberSk.drop 3072).take 32 = (compKyberPk.drop 1536).take 32 by decide +kernel]
  have h01 := (Bool.and_eq_true _ _).mp kyber_mat_01_ok
  have h23 := (Bool.and_eq_true _ _).mp kyber_mat_23_ok
  have hall : (List.range 4).all (fun r => (List.range 4).all (fun c =>
      ((arrayGetDFast compKyberATLit r (Array.mk [])).getD c zeroPoly).getD 0 0 != 0)) =
      true := by decide +kernel
  have hterm : ∀ {r c : Nat} {rowExp : Array Poly}, r < 4 → c < 4 →
      checkMatrixRowFast 4 r ((compKyberPk.drop 1536).take 32) false rowExp = true →
      rowExp = arrayGetDFast compKyberATLit r (Array.mk []) →
      Shake128SeedTerminates
        (((compKyberPk.drop 1536).take 32).take 32 ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) := by
    intro r c rowExp hr hc hchk hrow; by_contra hnt
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp hall r (List.mem_range.mpr hr))
      c (List.mem_range.mpr hc)
    rw [← hrow, checkMatrixRowFast_sound hchk] at h2
    simp [Array.getD, hc, sampleNtt, hnt, zeroPoly] at h2
  intro i j hi hj
  rcases i with _ | _ | _ | _ | i
  · exact hterm (by omega) hj h01.1 rfl
  · exact hterm (by omega) hj h01.2 rfl
  · exact hterm (by omega) hj h23.1 rfl
  · exact hterm (by omega) hj h23.2 rfl
  · omega

end BugInjection.Proofs.Computational.Tier1a.KyberFacts
