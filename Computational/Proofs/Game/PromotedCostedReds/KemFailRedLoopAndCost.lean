/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SessionIoFacts
public import Computational.Proofs.ReductionDsl.Ratchet.LibsignalSimDF -- proof-setup: allow-public-import

/-!
# Candidate Codec and Syntactic Description-Size Infrastructure

Defines the `(BitVec 512 × BitVec 256) ↔ SimKemSeed × SimKemEncRand` candidate codec,
syntactic `descBits` measures (`atomicExprDescBits`, `atomicCompDescBits`, `ratchetDescBudget`),
and size-to-`descBits` bounds used across promoted costed session reductions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost

open OracleSpec
open ReductionDsl (Sig Ty Var Ops Iface Expr Comp AtomicSort AtomicPureOp AtomicSymOp
  bits bytesToWordLE atomicSig atomicSessionOps)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open _root_.CryptoGames.Ratchet.LibsignalSim (SimKemSeed SimKemEncRand simDefaultKemCand)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes coinBytes_length)
open _root_.CryptoVerification.LibsignalAesCbc (toLEBytes)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget)
open _root_.CryptoVerification.E2E (Bytes)

/-! ## Candidate codec -/

section CandidateCodec

private theorem extractLsb'_zero_wordLE_cons (w : ℕ) (hw : 8 ≤ w) (b : BitVec 8) (acc : BitVec w) :
    ((acc <<< 8) ||| b.zeroExtend w).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hiw : i < w := by omega
  simp [hi, hiw]

private theorem extractLsb'_succ_wordLE_cons (w : ℕ) (b : BitVec 8) (acc : BitVec w) (j : ℕ)
    (hjw : 8 * (j + 2) ≤ w) :
    ((acc <<< 8) ||| b.zeroExtend w).extractLsb' (8 * (j + 1)) 8 =
      acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < w := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp [h1, h2, h3, hb]

theorem extractLsb'_bytesToWordLE (w : ℕ) (bs : Bytes) (j : ℕ)
    (hj : j < bs.length) (hjw : 8 * (j + 1) ≤ w) :
    (bytesToWordLE w bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      simpa [bytesToWordLE] using extractLsb'_zero_wordLE_cons w (by omega) b (bytesToWordLE w rest)
    | succ j =>
      have hcons : bytesToWordLE w (b :: rest) =
          (bytesToWordLE w rest <<< 8) ||| b.zeroExtend w := rfl
      rw [hcons, extractLsb'_succ_wordLE_cons w b (bytesToWordLE w rest) j (by omega),
        List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

/-- Map raw `(seed, rand) : BitVec 512 × BitVec 256` output of `SessionCostedReductions.kemFailRed`
to `(SimKemSeed × SimKemEncRand)` as in `StatementComposed.hiddenSaltMixtureBound`. -/
@[expose] def kemCandBvToVec (p : BitVec 512 × BitVec 256) : SimKemSeed × SimKemEncRand :=
  (⟨coinBytes p.1, coinBytes_length p.1⟩, keyToBytesVec32 p.2)

@[expose] def kemCandVecToBv (p : SimKemSeed × SimKemEncRand) : BitVec 512 × BitVec 256 :=
  (bytesToWordLE 512 p.1.toList, bytesToWordLE 256 p.2.toList)

theorem coinBytes_bytesToWordLE512 (bs : Bytes) (h : bs.length = 64) :
    coinBytes (bytesToWordLE 512 bs) = bs := by
  refine List.ext_getElem (by simp [coinBytes_length, h]) fun j _ h2 => ?_
  simp only [coinBytes, toLEBytes, List.getElem_ofFn]
  exact extractLsb'_bytesToWordLE 512 bs j h2 (by omega)

theorem keyToBytes32_bytesToWordLE256 (bs : Bytes) (h : bs.length = 32) :
    keyToBytes32 (bytesToWordLE 256 bs) = bs := by
  refine List.ext_getElem (by simp [keyToBytes32, h]) fun j _ h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToWordLE 256 bs j h2 (by omega)

theorem bytesToWordLE512_coinBytes (seed : BitVec 512) :
    bytesToWordLE 512 (coinBytes seed) = seed := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (extractLsb'_bytesToWordLE 512 (coinBytes seed) (i / 8)
      (by simp [coinBytes_length]; omega) (by omega))
  simp only [coinBytes, toLEBytes, List.getElem_ofFn, BitVec.getLsbD_extractLsb',
    Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and, Nat.div_add_mod] at hbyte
  exact hbyte

theorem bytesToWordLE256_keyToBytes32 (rand : BitVec 256) :
    bytesToWordLE 256 (keyToBytes32 rand) = rand := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (extractLsb'_bytesToWordLE 256 (keyToBytes32 rand) (i / 8)
      (by simp [keyToBytes32]; omega) (by omega))
  simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb',
    Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and, Nat.div_add_mod] at hbyte
  exact hbyte

@[simp] theorem kemCandBvToVec_zero :
    kemCandBvToVec (0#512, 0#256) = simDefaultKemCand := by
  unfold kemCandBvToVec simDefaultKemCand
  ext1
  · apply Subtype.ext
    refine List.ext_getElem (by simp [coinBytes_length, List.Vector.replicate]) fun i _ _ => ?_
    simp only [coinBytes, toLEBytes, List.getElem_ofFn, List.Vector.replicate, List.getElem_replicate]
    exact BitVec.eq_of_getLsbD_eq fun j hj => by simp [hj]
  · apply Subtype.ext
    refine List.ext_getElem (by simp [keyToBytesVec32, keyToBytes32, List.Vector.replicate]) fun i _ _ => ?_
    simp only [keyToBytesVec32, keyToBytes32, List.getElem_ofFn, List.Vector.replicate,
      List.getElem_replicate]
    exact BitVec.eq_of_getLsbD_eq fun j hj => by simp [hj]

@[simp] theorem kemCandBvToVec_kemCandVecToBv (p : SimKemSeed × SimKemEncRand) :
    kemCandBvToVec (kemCandVecToBv p) = p := by
  rcases p with ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
  unfold kemCandBvToVec kemCandVecToBv keyToBytesVec32
  ext1
  · exact Subtype.ext (coinBytes_bytesToWordLE512 s hs)
  · exact Subtype.ext (keyToBytes32_bytesToWordLE256 r hr)

@[simp] theorem kemCandVecToBv_kemCandBvToVec (p : BitVec 512 × BitVec 256) :
    kemCandVecToBv (kemCandBvToVec p) = p := by
  rcases p with ⟨seed, rand⟩
  unfold kemCandBvToVec kemCandVecToBv keyToBytesVec32
  exact Prod.ext (bytesToWordLE512_coinBytes seed) (bytesToWordLE256_keyToBytes32 rand)

end CandidateCodec

/-! ## Syntactic description-bit measures -/

section DescBits

@[expose] def atomicSortDescBits : AtomicSort → ℕ
  | .pbytes w | .bytes w => 2 * bits w + 4
  | .fin n => 2 * bits n + 4
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => 4

@[expose] def atomicTyDescBits {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → ℕ
  | .base b => atomicSortDescBits b + 4
  | .unit | .bool | .nat => 4
  | .opt t | .list t | .tbl t => atomicTyDescBits t + 4
  | .prod t u | .sum t u => atomicTyDescBits t + atomicTyDescBits u + 4

@[expose] def varIdx {S : Sig} : {Γ : List (Ty S)} → {t : Ty S} → Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

@[expose] def atomicPureOpDescBits : AtomicPureOp → ℕ
  | .pbytesLit w v => 8 * v.length + 2 * bits v.length + 2 * bits w + 8
  | .bytesLit w v => 8 * v.length + 2 * bits v.length + 2 * bits w + 8
  | .pbytesCat m n | .pbytesEq m n | .bytesCat m n | .bytesEq m n | .bytesLtOp m n =>
    2 * bits m + 2 * bits n + 8
  | .pbytesCons _ w | .bytesCons _ w => 2 * bits w + 16
  | .pbytesWiden w d | .bytesWiden w d => 2 * bits w + 2 * bits d + 8
  | .pbytesTakeK w k | .bytesTakeK w k => 2 * bits w + 2 * bits k + 8
  | .pbytesTake w | .pbytesDrop w | .pbytesLen w | .pbytesToBytes w
  | .bytesTake w | .bytesDrop w | .bytesLen w | .bytesToPbytes w => 2 * bits w + 8
  | .pu32Lit _ | .u32Lit _ => 40
  | .u8Lit _ => 16
  | .u64Lit _ => 72
  | .bv128Lit _ => 136
  | .bv256Lit _ => 264
  | .bv512Lit _ => 520
  | .finVal n | .finEq n => 2 * bits n + 8
  | .pbVarint | .bytesAppend8 | .bytesAppend16
  | .pu32OfNat | .pu32ToNat | .pu32Eq | .pu32ToU32 | .u32ToPu32
  | .u8OfNat | .u8ToNat | .u8Eq | .u8Lt
  | .u32OfNat | .u32ToNat | .u32Eq | .u32Lt | .u32Add | .u32Sub | .u32BeBytes
  | .u64OfNat | .u64ToNat | .u64Eq | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .u64LeBytes | .bytesToU64Le
  | .bv128Eq | .bv128Xor | .bv128ToBytes16 | .bytesToBv128
  | .bv256Eq | .bv256ToPbytes32 | .pbytesToBv256 | .bv256ToBytes32 | .bytesToBv256
  | .bv512ToBytes64 | .bv512ToPbytes64
  | .idKeyOfPbytes | .idKeySerialize | .idKeyEq
  | .pkOfPbytes | .pkDeserialize | .pkSerialize | .pkEq
  | .plainDefault | .plainToBytes | .bytesToPlain | .fitPlain | .plainEq
  | .checkShortCiphertext | .parsePreKeyWire | .partneredInnerBytes | .wireInnerBytes
  | .splitWhisperWire | .isValidSignalWire | .signalMsgParse | .wrapWhisperWire | .wrapPreKeyWire
  | .spqrParsePreamble | .spqrAssembleMsg | .spqrStateSplit | .spqrStateJoin
  | .ghostStateSplit | .ghostStateJoin | .encodeSessionRecord => 8

@[expose] def atomicSymOpDescBits : AtomicSymOp → ℕ
  | .hmacSha256Op w => 2 * bits w + 8
  | _ => 8

@[expose] def atomicSessionOpDescBits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl o))) => atomicPureOpDescBits o + 4
  | .inl (.inl (.inl (.inr (.inl _)))) => 8 + 5
  | .inl (.inl (.inl (.inr (.inr o)))) => atomicSymOpDescBits o + 5
  | .inl (.inl (.inr _)) => 8 + 3
  | .inl (.inr (.inl _)) => 8 + 3
  | .inl (.inr (.inr _)) => 8 + 3
  | .inr _ => 8 + 1

@[expose] def atomicExprDescBits {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (opBits : O.Op → ℕ) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → ℕ
  | _, _, .var v => 2 * bits (varIdx v) + 6
  | _, _, .unit => 6
  | _, _, .bool _ => 7
  | _, _, .nat n => 2 * bits n + 6
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .tget a b => atomicExprDescBits opBits a + atomicExprDescBits opBits b + 6
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a =>
    2 * bits k + atomicExprDescBits opBits a + 6
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => atomicExprDescBits opBits a + 6
  | _, _, .ite c a b | _, _, .tset c a b =>
    atomicExprDescBits opBits c + atomicExprDescBits opBits a + atomicExprDescBits opBits b + 6
  | _, .sum _ u, .inl a => atomicTyDescBits u + atomicExprDescBits opBits a + 6
  | _, .sum t _, .inr a => atomicTyDescBits t + atomicExprDescBits opBits a + 6
  | _, .opt t, .none => atomicTyDescBits t + 6
  | _, .list t, .nil => atomicTyDescBits t + 6
  | _, _, .caseOpt e n s =>
    atomicExprDescBits opBits e + atomicExprDescBits opBits n + atomicExprDescBits opBits s + 6
  | _, _, .caseSum e l r =>
    atomicExprDescBits opBits e + atomicExprDescBits opBits l + atomicExprDescBits opBits r + 6
  | _, _, .letE e b => atomicExprDescBits opBits e + atomicExprDescBits opBits b + 6
  | _, _, .op o a => opBits o + atomicExprDescBits opBits a + 6
  | _, _, .appendL k a b | _, _, .findB k a b | _, _, .anyB k a b | _, _, .mapB k a b =>
    2 * bits k + atomicExprDescBits opBits a + atomicExprDescBits opBits b + 6
  | _, _, .foldrB k l z f =>
    2 * bits k + atomicExprDescBits opBits l + atomicExprDescBits opBits z +
      atomicExprDescBits opBits f + 6

@[expose] def atomicCompDescBits {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opBits : O.Op → ℕ) (sBits : I.smp.Samp → ℕ) (qBits : I.Tag → ℕ) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Comp O I Γ t → ℕ
  | _, _, .ret e => atomicExprDescBits opBits e + 6
  | _, _, .bind c k =>
    atomicCompDescBits opBits sBits qBits c + atomicCompDescBits opBits sBits qBits k + 6
  | _, _, .ite b c d =>
    atomicExprDescBits opBits b + atomicCompDescBits opBits sBits qBits c +
      atomicCompDescBits opBits sBits qBits d + 6
  | _, _, .caseOpt e n s =>
    atomicExprDescBits opBits e + atomicCompDescBits opBits sBits qBits n +
      atomicCompDescBits opBits sBits qBits s + 6
  | _, _, .caseSum e l r =>
    atomicExprDescBits opBits e + atomicCompDescBits opBits sBits qBits l +
      atomicCompDescBits opBits sBits qBits r + 6
  | _, _, .sample s e => sBits s + atomicExprDescBits opBits e + 6
  | _, _, .query g e => qBits g + atomicExprDescBits opBits e + 6
  | _, _, .iter n e body =>
    2 * bits n + atomicExprDescBits opBits e + atomicCompDescBits opBits sBits qBits body + 6
  | _, _, .findM k l p | _, _, .anyM k l p | _, _, .mapM k l p =>
    2 * bits k + atomicExprDescBits opBits l + atomicCompDescBits opBits sBits qBits p + 6
  | _, _, .consumeFirstM k l p mk =>
    2 * bits k + atomicExprDescBits opBits l + atomicCompDescBits opBits sBits qBits p +
      atomicExprDescBits opBits mk + 6
  | _, _, .foldM k l z f =>
    2 * bits k + atomicExprDescBits opBits l + atomicExprDescBits opBits z +
      atomicCompDescBits opBits sBits qBits f + 6

@[expose] def descBitBudget (costBudget : ℕ) : ℕ :=
  2 ^ 23 + 2 ^ 13 * bits costBudget

/-- Per-session ratchet/SM description-bit budget at query bound `q` and epoch cap `qep`. -/
@[expose] def ratchetDescBudget (q qep : ℕ) : ℕ :=
  descBitBudget (ratchetCostBudget q qep + qep)

theorem two_mul_atomicPureOp_opSize_le (o : AtomicPureOp) :
    2 * o.opSize ≤ atomicPureOpDescBits o := by
  cases o <;> simp only [AtomicPureOp.opSize, atomicPureOpDescBits] <;> omega

theorem two_mul_atomicSessionOps_opSize_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    2 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).opSize o ≤
      atomicSessionOpDescBits o := by
  rcases o with (((o | (_ | _)) | _) | (_ | _)) | _
  · have := two_mul_atomicPureOp_opSize_le o
    change 2 * o.opSize ≤ atomicPureOpDescBits o + 4
    omega
  all_goals exact Nat.zero_le _

theorem atomicSessionOps_opSize_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).opSize o ≤
      atomicSessionOpDescBits o := by
  have := two_mul_atomicSessionOps_opSize_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o
  omega

theorem expr_size_le_atomicExprDescBits {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opBits : O.Op → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t)
    (hop : ∀ o, O.opSize o ≤ opBits o := by intro o; exact atomicSessionOps_opSize_le o) :
    e.size ≤ atomicExprDescBits opBits e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil
  | add _ _ ha hb | sub _ _ ha hb | lt _ _ ha hb | eqN _ _ ha hb | and _ _ ha hb
  | pair _ _ ha hb | cons _ _ ha hb | take _ _ ha hb | tget _ _ ha hb
  | appendL _ _ _ ha hb | findB _ _ _ ha hb | anyB _ _ _ ha hb | mapB _ _ _ ha hb
  | letE _ _ ha hb
  | mulK _ _ ha | divK _ _ ha | modK _ _ ha | not _ ha | fst _ ha | snd _ ha
  | inl _ ha | inr _ ha | some _ ha | len _ ha | tconst _ ha
  | ite _ _ _ hc ha hb | tset _ _ _ hc ha hb | caseOpt _ _ _ hc ha hb
  | caseSum _ _ _ hc ha hb | foldrB _ _ _ _ hc ha hb =>
    simp only [Expr.size, atomicExprDescBits]; omega
  | op o _ ha =>
    have := hop o
    simp only [Expr.size, atomicExprDescBits]; omega

theorem comp_size_le_atomicCompDescBits {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opBits : O.Op → ℕ) (sBits : I.smp.Samp → ℕ) (qBits : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t)
    (hop : ∀ o, O.opSize o ≤ opBits o := by intro o; exact atomicSessionOps_opSize_le o) :
    c.size ≤ atomicCompDescBits opBits sBits qBits c := by
  induction c with
  | bind _ _ ihc ihk =>
    simp only [Comp.size, atomicCompDescBits]; omega
  | ret e | sample _ e | query _ e =>
    have := expr_size_le_atomicExprDescBits opBits e hop
    simp only [Comp.size, atomicCompDescBits]; omega
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
    have := expr_size_le_atomicExprDescBits opBits e hop
    simp only [Comp.size, atomicCompDescBits]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := expr_size_le_atomicExprDescBits opBits e hop
    simp only [Comp.size, atomicCompDescBits]; omega
  | consumeFirstM _ e1 _ e2 ih | foldM _ e1 e2 _ ih =>
    have := expr_size_le_atomicExprDescBits opBits e1 hop
    have := expr_size_le_atomicExprDescBits opBits e2 hop
    simp only [Comp.size, atomicCompDescBits]; omega

theorem bits_two_mul_add_two_le_ratchetCostBudget (q qep : ℕ) :
    bits (2 * q + 2) ≤ bits (ratchetCostBudget q qep + qep) := by
  unfold bits ratchetCostBudget maxForwardJumps
  exact Nat.add_le_add_right (Nat.log_mono_right (by nlinarith)) 1

theorem bits_qep_le_ratchetCostBudget (q qep : ℕ) :
    bits qep ≤ bits (ratchetCostBudget q qep + qep) :=
  Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

end DescBits

end Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
