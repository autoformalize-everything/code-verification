/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat
import Symbolic.Proofs.SpecLemmas.ImageSymbolsProofDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.OldShape

/-!
# CLI Parameter and SPQR Override Bridges

Defines `interpOfParams interp P`, overriding the six SPQR and `libcrux_hmac` extern symbols using
`P.Q.K` and `P.C.F`, and proves that non-SPQR contracts, `ModelAgree`, `initDirs`, and `gamma` are
preserved and that `ModelHookBridge (interpOfParams interp P) P` holds whenever `ModelAgree interp P`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli

open DY DY.Comparse DY.Libsignal
open DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Refinement (sha256CompressFunction sha256CompressSymbol x25519AgreementSymbol
  x25519PublicKeySymbol x25519TorsionSymbol aesCbcEncryptSymbol aesCbcDecryptSymbol torsionShift)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol mlkem768FromSeedSymbol
  mlkem768ValidatePkSymbol mlkem768Encaps1Symbol mlkem768Encaps2Symbol mlkem768DecapsSymbol
  libcruxHmacSymbol)
open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoVerification.LibsignalSpqrV1
open CryptoVerification.E2E (PEParams UnreachedPqxdhPrimitives pqxdhSpqrModel)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (interpW cbcW)
open Symbolic.Swarm.TRREF.SpqrSemOf (mlkemOf hmacFnOf hmacFnOfSha bytesToVec spqrModelOf
  spqrV1WithMac_hmacFnOfSha)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (hmacWith keyToBytes32 toBEBytes)

/-! ## `interpOfParams` and non-SPQR symbol preservation -/

/-- Whether `sym` is one of the six SPQR / `libcrux_hmac` symbols overridden by `interpOfParams`. -/
@[expose] def isSpqrOrHmacSymbol (sym : String) : Bool :=
  sym == mlkem768FromSeedSymbol || sym == mlkem768ValidatePkSymbol ||
    sym == mlkem768Encaps1Symbol || sym == mlkem768Encaps2Symbol ||
    sym == mlkem768DecapsSymbol || sym == libcruxHmacSymbol

/-- Override `interp` on the six SPQR / `libcrux_hmac` symbols using `P.Q.K` and `P.C.F` at their
exact input shapes and byte lengths, falling back to `interp sym args` everywhere else. -/
@[expose] def interpOfParams (interp : ExternInterpretation) (P : PEParams) : ExternInterpretation :=
  fun sym args =>
    if sym == mlkem768FromSeedSymbol then
      match args with
      | [seed] =>
        if seed.length = 64 then some (P.Q.K.keyPair (bytesToVec 64 seed)).toList else interp sym args
      | _ => interp sym args
    else if sym == mlkem768ValidatePkSymbol then
      match args with
      | [hdr, ek] => if P.Q.K.validPk hdr ek then some [] else none
      | _ => interp sym args
    else if sym == mlkem768Encaps1Symbol then
      match args with
      | [hdr, rand] =>
        if rand.length = 32 then
          (P.Q.K.encaps1 hdr (bytesToVec 32 rand)).map fun (es, ek, ss) =>
            es.toList ++ ek.toList ++ ss.toList
        else interp sym args
      | _ => interp sym args
    else if sym == mlkem768Encaps2Symbol then
      match args with
      | [es, ek] =>
        if es.length = 2080 ∧ ek.length = 1152 then
          some (P.Q.K.encaps2 (bytesToVec 2080 es) (bytesToVec 1152 ek)).toList
        else interp sym args
      | _ => interp sym args
    else if sym == mlkem768DecapsSymbol then
      match args with
      | [dk, ct1, ct2] =>
        if dk.length = 2400 ∧ ct1.length = 960 ∧ ct2.length = 128 then
          some (P.Q.K.decaps (bytesToVec 2400 dk) (bytesToVec 960 ct1) (bytesToVec 128 ct2)).toList
        else interp sym args
      | _ => interp sym args
    else if sym == libcruxHmacSymbol then
      match args with
      | [key, data] => hmacFnOfSha P.C.F key data
      | _ => interp sym args
    else interp sym args

theorem interpOfParams_other (interp : ExternInterpretation) (P : PEParams)
    (sym : String) (args : List ByteString) (hsym : isSpqrOrHmacSymbol sym = false) :
    interpOfParams interp P sym args = interp sym args := by
  unfold isSpqrOrHmacSymbol at hsym; simp only [Bool.or_eq_false_iff] at hsym
  rcases hsym with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  simp only [interpOfParams, h1, h2, h3, h4, h5, h6]; rfl

@[simp] theorem sha256CompressFunction_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    sha256CompressFunction (interpOfParams interp P) = sha256CompressFunction interp := by
  funext st blk
  simp only [sha256CompressFunction, interpOfParams_other interp P sha256CompressSymbol _ (by decide)]

@[simp] theorem torsionShift_interpOfParams (interp : ExternInterpretation) (P : PEParams)
    (pt : ByteString) (t : Fin 8) :
    torsionShift (interpOfParams interp P) pt t = torsionShift interp pt t := by
  unfold torsionShift
  split <;> [rfl; rw [interpOfParams_other interp P x25519TorsionSymbol _ (by decide)]]

/-! ## `mlkemOf`, `hmacFnOf`, and `spqrModelOf` on `interpOfParams` -/

private theorem bytesToVec_toList {n : Nat} (v : List.Vector (BitVec 8) n) :
    bytesToVec n v.toList = v := by
  rcases v with ⟨l, hl⟩; apply Subtype.ext
  change (l ++ List.replicate n 0#8).take n = l
  rw [List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]

private theorem list_take_vec_append {n : Nat} (v : List.Vector (BitVec 8) n) (r : List (BitVec 8)) :
    (v.toList ++ r).take n = v.toList := by
  rw [List.take_append_of_le_length (by rw [List.Vector.toList_length]),
    List.take_of_length_le (by rw [List.Vector.toList_length])]

private theorem list_drop_vec_append {n : Nat} (v : List.Vector (BitVec 8) n) (r : List (BitVec 8)) :
    (v.toList ++ r).drop n = r := by
  rw [List.drop_append_of_le_length (by rw [List.Vector.toList_length]),
    List.drop_of_length_le (by rw [List.Vector.toList_length]), List.nil_append]

@[simp] theorem mlkemOf_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    mlkemOf (interpOfParams interp P) = P.Q.K := by
  unfold mlkemOf
  cases hK : P.Q.K with | mk kp e1 e2 dc vp =>
  congr 1
  · funext seed
    simp [interpOfParams, hK, bytesToVec_toList]
  · funext hdr rand
    have he1 : interpOfParams interp P mlkem768Encaps1Symbol [hdr, rand.toList] =
        (e1 hdr rand).map fun (es, ek, ss) => es.toList ++ ek.toList ++ ss.toList := by
      simp [interpOfParams, mlkem768Encaps1Symbol, mlkem768FromSeedSymbol,
        mlkem768ValidatePkSymbol, hK, bytesToVec_toList]
    rw [he1]; dsimp only
    rcases e1 hdr rand with _ | ⟨es, ek, ss⟩
    · rfl
    · simp only [Option.map_some]
      refine congrArg some (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
      · rw [List.append_assoc, list_take_vec_append, bytesToVec_toList]
      · rw [List.append_assoc, list_drop_vec_append, list_take_vec_append, bytesToVec_toList]
      · have hdrop : (es.toList ++ ek.toList ++ ss.toList).drop 3040 = ss.toList := by
          rw [show (3040 : Nat) = (es.toList ++ ek.toList).length by
              rw [List.length_append, List.Vector.toList_length, List.Vector.toList_length],
            List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
        rw [hdrop, bytesToVec_toList]
  · funext es ek
    simp [interpOfParams, mlkem768Encaps2Symbol, mlkem768FromSeedSymbol,
      mlkem768ValidatePkSymbol, mlkem768Encaps1Symbol, hK, bytesToVec_toList]
  · funext dk ct1 ct2
    simp [interpOfParams, mlkem768DecapsSymbol, mlkem768FromSeedSymbol,
      mlkem768ValidatePkSymbol, mlkem768Encaps1Symbol, mlkem768Encaps2Symbol, hK, bytesToVec_toList]
  · funext hdr ek
    have hv : interpOfParams interp P mlkem768ValidatePkSymbol [hdr, ek] =
        if vp hdr ek then some [] else none := by
      simp [interpOfParams, mlkem768ValidatePkSymbol, mlkem768FromSeedSymbol, hK]
    rw [hv]; by_cases hvp : vp hdr ek = true <;> simp [hvp]

@[simp] theorem hmacFnOf_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    hmacFnOf (interpOfParams interp P) = hmacFnOfSha P.C.F := by
  funext key data
  simp [hmacFnOf, interpOfParams, libcruxHmacSymbol, mlkem768FromSeedSymbol,
    mlkem768ValidatePkSymbol, mlkem768Encaps1Symbol, mlkem768Encaps2Symbol, mlkem768DecapsSymbol]

theorem spqrModelOf_interpOfParams_of_sha (interp : ExternInterpretation) (P : PEParams)
    (hF : P.C.F = sha256CompressFunction interp) :
    spqrModelOf (interpOfParams interp P) = pqxdhSpqrModel P := by
  unfold spqrModelOf pqxdhSpqrModel
  rw [sha256CompressFunction_interpOfParams, mlkemOf_interpOfParams, hmacFnOf_interpOfParams,
    ← hF, spqrV1WithMac_hmacFnOfSha]

theorem spqrModelOf_interpOfParams {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) :
    spqrModelOf (interpOfParams interp P) = pqxdhSpqrModel P :=
  spqrModelOf_interpOfParams_of_sha interp P hagree.1

/-! ## Invariance of contracts, `ModelAgree`, `initDirs`, and `gamma` -/

private theorem length_flatMap_toBEBytes4 :
    ∀ l : List (BitVec 32), (l.flatMap (toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, length_flatMap_toBEBytes4 ws, List.length_cons]
    have : (toBEBytes 4 w).length = 4 := by simp [toBEBytes]
    omega

private theorem externContractsHoldCli_congr_nonSpqr {i₁ i₂ : ExternInterpretation}
    (ho : ∀ sym args, isSpqrOrHmacSymbol sym = false → i₁ sym args = i₂ sym args)
    (hhmac : ∀ key data tag : ByteString,
      i₂ "libcrux_hmac::hmac" [key, data] = some tag → tag.length = 32)
    (h : ExternContractsHoldCli i₁) : ExternContractsHoldCli i₂ := by
  rcases h with ⟨hce, hcan, htor⟩
  have hts : ∀ pt t, torsionShift i₁ pt t = torsionShift i₂ pt t := fun pt t => by
    unfold torsionShift; split <;> [rfl; rw [ho x25519TorsionSymbol _ (by decide)]]
  have hAgr := fun args => ho x25519AgreementSymbol args (by decide)
  have hPub := fun args => ho x25519PublicKeySymbol args (by decide)
  have hEnc := fun args => ho aesCbcEncryptSymbol args (by decide)
  have hDec := fun args => ho aesCbcDecryptSymbol args (by decide)
  refine ⟨{
    x25519_agreement_commutes := fun a b => by
      simpa only [← hAgr, ← hPub] using hce.x25519_agreement_commutes a b
    x25519_agreement_length := fun s p => by simpa only [← hAgr] using hce.x25519_agreement_length s p
    x25519_public_key_length := fun s => by simpa only [← hPub] using hce.x25519_public_key_length s
    x25519_agreement_reads_u_coordinate := fun s p p' hp hp' hu => by
      simpa only [← hAgr] using hce.x25519_agreement_reads_u_coordinate s p p' hp hp' hu
    x25519_agreement_torsion_invariant := fun s p t => by
      simpa only [← hts, ← hAgr] using hce.x25519_agreement_torsion_invariant s p t
    x25519_agreement_zero_iff_low_order := fun s p hs hp => by
      simpa only [← hAgr] using hce.x25519_agreement_zero_iff_low_order s p hs hp
    x25519_public_key_not_low_order := fun s hs => by
      simpa only [← hPub] using hce.x25519_public_key_not_low_order s hs
    aes_cbc_decrypt_inverts_encrypt := fun pt k iv => by
      simpa only [← hEnc, ← hDec] using hce.aes_cbc_decrypt_inverts_encrypt pt k iv
    aes_cbc_encrypt_of_decrypt := fun c k iv p hk hiv hdec => by
      rw [← hDec] at hdec
      simpa only [← hEnc] using hce.aes_cbc_encrypt_of_decrypt c k iv p hk hiv hdec
    hmac_tag_length := hhmac },
    fun s => by rw [← hPub]; exact hcan s,
    fun s t k hk hu1 hu2 => by rw [← hPub, ← hts] at hu1; rw [← hPub] at hu2; exact htor s t k hk hu1 hu2⟩

theorem externContractsHoldCli_interpOfParams {interp : ExternInterpretation} (P : PEParams)
    (h : ExternContractsHoldCli interp) :
    ExternContractsHoldCli (interpOfParams interp P) := by
  refine externContractsHoldCli_congr_nonSpqr
    (fun sym args hsym => (interpOfParams_other interp P sym args hsym).symm) ?_ h
  intro key data tag htag
  have hh : interpOfParams interp P "libcrux_hmac::hmac" [key, data] =
      some (hmacWith P.C.F key data) :=
    congrFun (congrFun (hmacFnOf_interpOfParams interp P) key) data
  rw [hh] at htag; injection htag with htag'; subst htag'
  unfold hmacWith CryptoGames.HMAC.sha256With
  rw [length_flatMap_toBEBytes4, List.Vector.toList_length]

@[simp] theorem modelAgree_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    ModelAgree (interpOfParams interp P) P ↔ ModelAgree interp P := by
  unfold ModelAgree
  simp only [sha256CompressFunction_interpOfParams,
    interpOfParams_other interp P aesCbcEncryptSymbol _ (by decide),
    interpOfParams_other interp P aesCbcDecryptSymbol _ (by decide),
    interpOfParams_other interp P x25519AgreementSymbol _ (by decide),
    interpOfParams_other interp P x25519PublicKeySymbol _ (by decide),
    interpOfParams_other interp P kyberEncapsSymbol _ (by decide),
    interpOfParams_other interp P kyberDecapsSymbol _ (by decide)]

@[simp] theorem pubBytes_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    pubBytes (interpOfParams interp P) = pubBytes interp := by
  funext sk; simp only [pubBytes, interpOfParams_other interp P x25519PublicKeySymbol _ (by decide)]

@[simp] theorem initDirs_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    initDirs (interpOfParams interp P) = initDirs interp := by
  funext r p path; simp only [initDirs, commonFiles, bobPreKeyFiles, pubBytes_interpOfParams]

private theorem gAll_interpOfParams (interp : ExternInterpretation) (P : PEParams)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    concretizeAll (interpOfParams interp P) S g = concretizeAll interp S g := by
  have hall : allFuns (interpOfParams interp P) S g = allFuns interp S g := by
    funext id
    match id with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨6, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ => rfl
    | ⟨3, _⟩ =>
      dsimp only [allFuns]; apply congrArg DY.Bytes.PartialFunction.combine
      funext id' x rec; match id' with
      | ⟨0, _⟩ => simp only [dhFuns, concretizeDhPk,
          interpOfParams_other interp P x25519PublicKeySymbol _ (by decide)]
      | ⟨1, _⟩ => simp only [dhFuns, concretizeDh,
          interpOfParams_other interp P x25519AgreementSymbol _ (by decide)]
    | ⟨4, _⟩ =>
      dsimp only [allFuns]; apply congrArg DY.Bytes.PartialFunction.combine
      funext ⟨0, _⟩ x rec
      simp only [kdfFuns, concretizeKdf, sha256CompressFunction_interpOfParams]
    | ⟨5, _⟩ =>
      dsimp only [allFuns]; apply congrArg DY.Bytes.PartialFunction.combine
      funext ⟨0, _⟩ x rec
      simp only [symFuns, concretizeSym, interpOfParams_other interp P aesCbcEncryptSymbol _ (by decide)]
    | ⟨7, _⟩ =>
      dsimp only [allFuns]; apply congrArg DY.Bytes.PartialFunction.combine
      funext ⟨0, _⟩ x rec
      simp only [x25519Funs, concretizeVariant, torsionShift_interpOfParams]
    | ⟨8, _⟩ =>
      dsimp only [allFuns]; apply congrArg DY.Bytes.PartialFunction.combine
      funext id' x rec; match id' with
      | ⟨0, _⟩ | ⟨3, _⟩ => rfl
      | ⟨1, _⟩ => simp only [kemFuns, concretizeKemEncap,
          interpOfParams_other interp P kyberEncapsSymbol _ (by decide)]
      | ⟨2, _⟩ => simp only [kemFuns, concretizeKemSS,
          interpOfParams_other interp P kyberEncapsSymbol _ (by decide)]
  simp only [concretizeAll, hall]

@[simp] theorem gamma'_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    gamma' (interpOfParams interp P) = gamma' interp := by
  funext S g t; simp only [gamma', gAll_interpOfParams]

@[simp] theorem gamma_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    gamma (interpOfParams interp P) = gamma interp := by
  funext S g t; simp only [gamma, gamma'_interpOfParams]

@[simp] theorem kyberEncapsBytes_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    kyberEncapsBytes (interpOfParams interp P) = kyberEncapsBytes interp := by
  funext r e; simp only [kyberEncapsBytes, interpOfParams_other interp P kyberEncapsSymbol _ (by decide)]

@[simp] theorem kyberDecapsBytes_interpOfParams (interp : ExternInterpretation) (P : PEParams) :
    kyberDecapsBytes (interpOfParams interp P) = kyberDecapsBytes interp := by
  funext r ct; simp only [kyberDecapsBytes, interpOfParams_other interp P kyberDecapsSymbol _ (by decide)]

/-! ## `ModelHookBridge` from `ModelAgree` -/

/-- Pure default `UnreachedPqxdhPrimitives` witness (handshake models only read `PEParams` on reached paths). -/
@[expose] def Xof (_interp : ExternInterpretation) (_P : PEParams) : UnreachedPqxdhPrimitives :=
  { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
    scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
    isValidDhTriple := fun _ _ _ => false }

private theorem foldr_extractLsb'_getLsbD {w : Nat} (x : BitVec w) : ∀ (k offset i : Nat), i < w →
      ((List.ofFn fun j : Fin k => x.extractLsb' (8 * (offset + j.val)) 8).foldr
        (fun (b : BitVec 8) (acc : BitVec w) => (acc <<< 8) ||| b.setWidth w) 0).getLsbD i =
      (decide (i < 8 * k) && x.getLsbD (8 * offset + i))
  | 0, _, _, _ => by simp
  | k + 1, offset, i, hi => by
    rw [List.ofFn_succ]
    have htl : (fun j : Fin k => x.extractLsb' (8 * (offset + (j.succ).val)) 8) =
        (fun j : Fin k => x.extractLsb' (8 * (offset + 1 + j.val)) 8) := by
      funext j; congr 1; rw [Fin.val_succ]; omega
    rw [Fin.val_zero, Nat.add_zero, htl, List.foldr_cons]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, decide_eq_true (show i < 8 * (k + 1) by omega)]
    · rw [foldr_extractLsb'_getLsbD x k (offset + 1) (i - 8) (by omega),
        show 8 * (offset + 1) + (i - 8) = 8 * offset + i by omega]
      by_cases h : i < 8 * (k + 1) <;> simp [h8, h, show (i - 8 < 8 * k ↔ i < 8 * (k + 1)) by omega]

theorem crypto_eq_cryptoOf'_of_modelAgree {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) :
    P.C = cryptoOf' interp P.C.E P.C.D := by
  obtain ⟨hF, _, _, hX, hpub, _⟩ := hagree
  rcases hC : P.C with ⟨F, E, D, X, pub⟩
  rw [hC] at hF hX hpub; dsimp only [cryptoOf'] at hF hX hpub ⊢; subst hF
  have hX' : X = fun sec pub' => vec32 ((interp x25519AgreementSymbol [sec.toList, pub'.toList]).getD []) := by
    funext sec pub'; rw [hX sec pub', Option.getD_some]; exact (bytesToVec_toList _).symm
  have hpub' : pub = fun sec => vec32 ((interp x25519PublicKeySymbol [sec.toList]).getD []) := by
    funext sec; rw [hpub sec, Option.getD_some]; exact (bytesToVec_toList _).symm
  rw [hX', hpub']

theorem interpW_eq_cbcW_of_modelAgree {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) :
    interpW interp = cbcW P.C := by
  obtain ⟨_, henc, hdec, _⟩ := hagree
  have hb : ∀ iv : CryptoGames.CBC.Block, CryptoGames.CBC.bytesToBlock (blockToBytesLE iv) = iv :=
    fun iv => BitVec.eq_of_getLsbD_eq fun i hi => by
      simpa [blockToBytesLE, CryptoGames.CBC.bytesToBlock, show i < 8 * 16 from hi]
        using foldr_extractLsb'_getLsbD iv 16 0 i hi
  have hk : ∀ k : CryptoGames.CBC.AesKey, CryptoGames.HKDF.bytesToKey32 (keyToBytes32 k) = k :=
    fun k => BitVec.eq_of_getLsbD_eq fun i hi => by
      simpa [keyToBytes32, CryptoGames.HKDF.bytesToKey32, show i < 8 * 32 from hi]
        using foldr_extractLsb'_getLsbD k 32 0 i hi
  unfold interpW cbcW; congr 1
  · funext k iv pt
    rw [henc pt _ _ (by simp [keyToBytes32]) (by simp [blockToBytesLE]), Option.getD_some, hk, hb]
  · funext k iv ct
    rw [hdec ct _ _ (by simp [keyToBytes32]) (by simp [blockToBytesLE]), hk, hb]

theorem modelHookBridge_interpOfParams {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) :
    ModelHookBridge (interpOfParams interp P) P := by
  have hagree' := (modelAgree_interpOfParams interp P).mpr hagree
  exact ⟨crypto_eq_cryptoOf'_of_modelAgree hagree', interpW_eq_cbcW_of_modelAgree hagree',
    (spqrModelOf_interpOfParams hagree).symm⟩

end Symbolic.Swarm.CREF.Cli
