/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBvXor  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineLitBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineFinVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBeConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineKeySerOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesAppend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesLt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBv512Lit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineVarintOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlinePlainOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineParsePreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlinePartneredInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import

/-! # Generic macro-free op table (`CompMFTable`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompMFTable

open _root_.MainSecurity (RAMMacros BitCodec)
open _root_.ReductionDsl (Sig Ops AtomicPureOp atomicSig atomicPureOps)
open ExprCompile (ExtCode)
open ExprCompileOn (ExtOKOn)
open InlineOps (InlineTbl)
open InlineBlobEq (blobEqTbl blobEqTbl_OK blobEqTbl_covers inlineE inlineE_extOKOn)
open InlineWordOps2 (atomicL1bTbl atomicL1bTbl_OK atomicL1bTbl_cases atomicL1bTbl_x_le
  atomicL1bTbl_req_le atomicL1bTbl_len_le)
open InlineScalarOps (atomicScalarWordTbl)
open InlineCheckShortCt (atomicCheckShortCtTbl)
open InlineBvXor (atomicBvXorTbl)
open InlineTblBnd (TblBnd withInlineE_opTableOKSize_covers withInlineE_extR
  withInlineE_extL withInlineE_extWOp)
open CodeSizeCompile (ExtL)
open CodeSizeDepth (ExtWOp genW_mono_L)
open LoopBaseW (loopBase_extL loopBase_extWOp)
open DynSites (OpTableOKSize)
open CodeSizeReq (ExtR)
open Templates.BlobEqW (BlobEqSpec genW_blobEq atomicPureBlobEq? encode_eq_iff_of_lawful
  beq_eq_decide_encode blobEqExtra blobEqExtra_le_min blobEqExtra_pbytes_le blobEqExtra_bytes_le)
open MacroWord.Ser (sEnc)
open LoopBaseExt (loopBase)
open InlineLitOps (atomicLitTbl)
open InlineFinVal (atomicFinValTbl)
open InlineConvOps (atomicConvTbl)
open InlineBeConvOps (atomicBeConvTbl)
open InlineKeySerOps (atomicKeySerTbl)
open InlineKeyDeserOps (atomicKeyDeserTbl)
open InlineBytesOps (atomicBytesTbl)
open InlineBytesAppend (atomicBytesAppendTbl)
open InlineBytesLt (atomicBytesLtTbl)
open InlineDeconvOps (atomicDeconvTbl)
open InlineFixedLitOps (atomicFixedLitTbl)
open InlineBv512Lit (atomicBv512LitTbl)
open InlineVarintOps (atomicVarintTbl)
open InlineWordConvExtra (atomicWordConvExtraTbl)
open InlineSplitWhisperOps (atomicSplitWhisperTbl)
open InlinePlainOps (atomicPlainTbl)
open InlineWrapWhisper (atomicWrapWhisperTbl)
open InlineWrapPreKey (atomicWrapPreKeyTbl)
open InlineSpqrAssemble (atomicSpqrAssembleTbl)
open InlineSpqrPreamble (atomicSpqrPreambleTbl)
open InlineGhostStateSplit (atomicGhostStateFullTbl)
open InlineWireInner (atomicWireInnerTbl)
open InlineParsePreKey (atomicParsePreKeyTbl)
open InlinePartneredInner (atomicPartneredInnerTbl)
open InlineSpqrStateJoin (atomicSpqrStateJoinTbl)
open InlineSignalMsgParse (atomicSignalMsgParseTbl)

theorem tblBnd_mono_some {S : Sig} {O : Ops S} {t : InlineTbl O}
    {X X' : (o : O.Op) → (O.dom o).denote → Nat} {R R' L L' N : Nat} {W W' : O.Op → Nat}
    (h : TblBnd t X R L N W) (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L')
    (hW : ∀ o io, t o = some io → W o ≤ W' o) : TblBnd t X' R' L' N W' where
  x_le o io hio v := (h.x_le o io hio v).trans (hX o v)
  req_le o io hio ra := (h.req_le o io hio ra).trans (by omega)
  len_le o io hio la := (h.len_le o io hio la).trans (by omega)
  genW o io hio ga la ra La hA :=
    genW_mono_L (h.genW o io hio ga la ra La hA) (Nat.add_le_add_right (hW o io hio) La)

theorem tblBnd_mono_isSome {S : Sig} {O : Ops S} {t : InlineTbl O}
    {X X' : (o : O.Op) → (O.dom o).denote → Nat} {R R' L L' N : Nat} {W W' : O.Op → Nat}
    (h : TblBnd t X R L N W) (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L')
    (hW : ∀ o, (t o).isSome = true → W o ≤ W' o) : TblBnd t X' R' L' N W' :=
  tblBnd_mono_some h hX hR hL (fun o _ hio => hW o (by rw [hio]; rfl))

theorem orElse_covers_iff {S : Sig} {O : Ops S} {t1 t2 : InlineTbl O} {o : O.Op} :
    (t1.orElse t2).Covers o ↔ t1.Covers o ∨ t2.Covers o := by
  simp only [InlineTbl.Covers, InlineTbl.orElse]; cases t1 o <;> simp

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

abbrev compLitK : Nat := 128

@[expose] def compBlobEq? :
    (o : AtomicPureOp) → Option (BlobEqSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) o)
  | .pkEq => some ⟨.pk, .pk, rfl, rfl, beq_eq_decide_encode DslBitCodecProofs.lawfulBitCodec_publicKey⟩
  | .idKeyEq => some ⟨.idKey, .idKey, rfl, rfl, beq_eq_decide_encode DslBitCodecProofs.lawfulBitCodec_identityKey⟩
  | .finEq n => some ⟨.fin n, .fin n, rfl, rfl, beq_eq_decide_encode (MainSecurity.BitCodecProofs.lawfulBitCodec_fin n)⟩
  | .plainEq => some ⟨.plain, .plain, rfl, rfl, fun x y => decide_eq_decide.mpr
      (encode_eq_iff_of_lawful (MainSecurity.BitCodecProofs.lawfulBitCodec_vector ℓ
        (MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 8)) x y).symm⟩
  | o => atomicPureBlobEq? ℓ Pt o

@[expose] def compBlobEqTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) := blobEqTbl w (compBlobEq? ℓ Pt)

local infixr:65 " ⊕ₜ " => InlineTbl.orElse

@[expose] def compMFTbl0 (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (compBlobEqTbl ℓ Pt w ⊕ₜ atomicL1bTbl ℓ Pt w) ⊕ₜ
    (atomicScalarWordTbl ℓ Pt w ⊕ₜ atomicCheckShortCtTbl ℓ Pt ⊕ₜ atomicBvXorTbl ℓ Pt w)

@[expose] def compLitAllTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  atomicLitTbl ℓ Pt w compLitK ⊕ₜ atomicFixedLitTbl ℓ Pt w ⊕ₜ atomicBv512LitTbl ℓ Pt w

@[expose] def compPreKeyTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  atomicWireInnerTbl ℓ Pt w ⊕ₜ atomicParsePreKeyTbl ℓ Pt w ⊕ₜ atomicPartneredInnerTbl ℓ Pt w ⊕ₜ
    atomicSpqrStateJoinTbl ℓ Pt w ⊕ₜ atomicSignalMsgParseTbl ℓ Pt w

@[expose] def compMFTblX (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicFinValTbl ℓ Pt w ⊕ₜ atomicConvTbl ℓ Pt w ⊕ₜ atomicBeConvTbl ℓ Pt w ⊕ₜ
    atomicKeySerTbl ℓ Pt w ⊕ₜ atomicKeyDeserTbl ℓ Pt w ⊕ₜ atomicSplitWhisperTbl ℓ Pt w ⊕ₜ
    atomicPlainTbl ℓ Pt w ⊕ₜ atomicWrapWhisperTbl ℓ Pt w ⊕ₜ atomicSpqrAssembleTbl ℓ Pt w ⊕ₜ
    atomicSpqrPreambleTbl ℓ Pt w ⊕ₜ atomicWrapPreKeyTbl ℓ Pt w ⊕ₜ atomicGhostStateFullTbl ℓ Pt w ⊕ₜ
    compPreKeyTbl ℓ Pt w) ⊕ₜ
  (atomicBytesTbl ℓ Pt w ⊕ₜ atomicBytesLtTbl ℓ Pt w ⊕ₜ atomicDeconvTbl ℓ Pt w ⊕ₜ
    atomicVarintTbl ℓ Pt w ⊕ₜ atomicWordConvExtraTbl ℓ Pt w ⊕ₜ atomicBytesAppendTbl ℓ Pt w)

@[expose] def compMFTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (compMFTbl0 ℓ Pt w ⊕ₜ compLitAllTbl ℓ Pt w) ⊕ₜ compMFTblX ℓ Pt w

@[expose] def compEMF (w : Nat) : ExtCode (atomicPureOps ℓ Pt) := inlineE (compMFTbl ℓ Pt w)

theorem compMFTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (compMFTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  let j {t₁ t₂ : InlineTbl (atomicPureOps ℓ Pt)} :=
    InlineTbl.orElse_OK (w := w) (enc := @sEnc (atomicSig ℓ Pt) _) (B := B) (t₁ := t₁) (t₂ := t₂)
  have hpk : (compPreKeyTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
    j (InlineWireInner.atomicWireInnerTbl_OK ℓ Pt w B hw)
    (j (InlineParsePreKey.atomicParsePreKeyTbl_OK ℓ Pt w B hw)
    (j (InlinePartneredInner.atomicPartneredInnerTbl_OK ℓ Pt w B hw)
    (j (InlineSpqrStateJoin.atomicSpqrStateJoinTbl_OK ℓ Pt w B hw)
      (InlineSignalMsgParse.atomicSignalMsgParseTbl_OK ℓ Pt w B hw))))
  exact j (j
      (j (j (blobEqTbl_OK w B _) (atomicL1bTbl_OK ℓ Pt w B hw))
        (j (InlineScalarOps.atomicScalarWordTbl_OK ℓ Pt w B hw)
          (j (InlineCheckShortCt.atomicCheckShortCtTbl_OK ℓ Pt w B hw)
            (InlineBvXor.atomicBvXorTbl_OK ℓ Pt w B hw))))
      (j (InlineLitOps.atomicLitTbl_OK ℓ Pt w compLitK B hw0)
        (j (InlineFixedLitOps.atomicFixedLitTbl_OK ℓ Pt w B hw0)
          (InlineBv512Lit.atomicBv512LitTbl_OK ℓ Pt w B hw))))
    (j
      (j (InlineFinVal.atomicFinValTbl_OK ℓ Pt w B (by omega))
      (j (InlineConvOps.atomicConvTbl_OK ℓ Pt w B hw16)
      (j (InlineBeConvOps.atomicBeConvTbl_OK ℓ Pt w B hw)
      (j (InlineKeySerOps.atomicKeySerTbl_OK ℓ Pt w B hw16)
      (j (InlineKeyDeserOps.atomicKeyDeserTbl_OK ℓ Pt w B hw16)
      (j (InlineSplitWhisperOps.atomicSplitWhisperTbl_OK ℓ Pt w B hw16)
      (j (InlinePlainOps.atomicPlainTbl_OK ℓ Pt w B hw16)
      (j (InlineWrapWhisper.atomicWrapWhisperTbl_OK ℓ Pt w B hw16)
      (j (InlineSpqrAssemble.atomicSpqrAssembleTbl_OK ℓ Pt w B hw)
      (j (InlineSpqrPreamble.atomicSpqrPreambleTbl_OK ℓ Pt w B hw)
      (j (InlineWrapPreKey.atomicWrapPreKeyTbl_OK ℓ Pt w B hw)
      (j (InlineGhostStateSplit.atomicGhostStateFullTbl_OK ℓ Pt w B hw) hpk))))))))))))
      (j (InlineBytesOps.atomicBytesTbl_OK ℓ Pt w B hw16)
      (j (InlineBytesLt.atomicBytesLtTbl_OK ℓ Pt w B hw16)
      (j (InlineDeconvOps.atomicDeconvTbl_OK ℓ Pt w B hw16)
      (j (InlineVarintOps.atomicVarintTbl_OK ℓ Pt w B hw16)
      (j (InlineWordConvExtra.atomicWordConvExtraTbl_OK ℓ Pt w B hw16)
        (InlineBytesAppend.atomicBytesAppendTbl_OK ℓ Pt w B hw16)))))))

@[expose] def compSz (w : Nat) : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat
  | .bytesEq _ _, (x, y) | .pbytesEq _ _, (x, y) => min (List.length x) (List.length y) / w + 1
  | o, x => (atomicPureOps ℓ Pt).ioW o x

omit [BitCodec Pt] in
theorem encode_plain_length (x : List.Vector (BitVec 8) ℓ) : (BitCodec.encode x).length = 8 * ℓ := by
  obtain ⟨l, hl⟩ := x
  change (List.flatMap BitCodec.encode l).length = 8 * ℓ; rw [List.length_flatMap]
  have : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun _ => by simp [BitCodec.encode]
  simp only [this, List.map_const', List.sum_replicate, hl, smul_eq_mul]; omega

theorem encode_publicKey_length (k : CryptoGames.LibsignalSession.PublicKey) :
    (BitCodec.encode k).length = 256 := encode_plain_length 32 k.bytes

local notation "mfX(" w ")" =>
  (fun o v => 1377 * Ops.cost (atomicPureOps ℓ Pt) o + 1377 * compSz ℓ Pt w o v)

theorem compBlobEqTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compBlobEqTbl ℓ Pt w) mfX(w) 7 48 N (fun _ => 0) where
  x_le o io hio v := by
    have h256 : blobEqExtra w 256 256 ≤ 87 := by
      have := blobEqExtra_le_min w 256 256
      have : 256 / w ≤ 4 := (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by omega)
      simp only [Nat.min_self] at *; omega
    simp only [compBlobEqTbl, blobEqTbl] at hio
    cases o <;> simp only [compBlobEq?, atomicPureBlobEq?, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at hio <;> subst hio
    · obtain ⟨x, y⟩ := v; have := blobEqExtra_pbytes_le w x y
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      simp only [compSz]; omega
    · obtain ⟨x, y⟩ := v; have := blobEqExtra_bytes_le w x y
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      simp only [compSz]; omega
    · obtain ⟨x, y⟩ := v
      have hmin := blobEqExtra_le_min w (BitCodec.encode x).length (BitCodec.encode y).length
      have h1 : min (BitCodec.encode x).length (BitCodec.encode y).length / w ≤
          (BitCodec.encode x).length / 64 :=
        (Nat.div_le_div_right (Nat.min_le_left _ _)).trans (Nat.div_le_div_left hw (by norm_num))
      have h2 := DslBitCodecProofs.encode_nat_length_le x.val
      change blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤
        1377 * 2 + 1377 * ((1 + (_root_.ReductionDsl.bits x.val / 256 + 1) +
          (_root_.ReductionDsl.bits y.val / 256 + 1)) + 1)
      generalize (BitCodec.encode x).length = L at hmin h1 h2
      generalize _root_.ReductionDsl.bits x.val = B at h2 ⊢; omega
    · obtain ⟨x, y⟩ := v
      show blobEqExtra w (BitCodec.encode x.publicKey).length (BitCodec.encode y.publicKey).length ≤ _
      rw [encode_publicKey_length, encode_publicKey_length]; change _ ≤ 1377 * 2 + _; omega
    · obtain ⟨x, y⟩ := v
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      rw [encode_publicKey_length, encode_publicKey_length]; change _ ≤ 1377 * 2 + _; omega
    · obtain ⟨x, y⟩ := v
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      rw [encode_plain_length ℓ, encode_plain_length ℓ]
      have := blobEqExtra_le_min w (8 * ℓ) (8 * ℓ)
      have : (8 * ℓ) / w ≤ (8 * ℓ) / 64 := Nat.div_le_div_left hw (by norm_num)
      change _ ≤ 1377 * (ℓ / 32 + 2) + _; simp only [Nat.min_self] at *; omega
  req_le _ _ hio _ := by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hio
    show MacroExt.opReq _ ≤ _; simp only [MacroExt.opReq]; omega
  len_le _ _ hio _ := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hio; exact le_rfl
  genW _ _ hio ga la ra La hA := by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hio
    exact genW_mono_L (genW_blobEq hN hwN ga la ra La hA) (by omega)

theorem atomicL1bTbl_tblBnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicL1bTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 48 N (fun _ => 16) where
  x_le o io h v := atomicL1bTbl_x_le ℓ Pt w hw o io h v (s o v)
  req_le o io h ra := atomicL1bTbl_req_le ℓ Pt w hw o io h ra
  len_le o io h la := atomicL1bTbl_len_le ℓ Pt w hw o io h la
  genW o io h ga la ra La hA := by
    rcases atomicL1bTbl_cases ℓ Pt w o io h with h | h | h
    · exact genW_mono_L (InlineWordOps.atomicWordTbl_genW ℓ Pt w hN o io h ga la ra La hA) (by omega)
    · exact genW_mono_L (InlineWordOps2.atomicScalarTbl_genW ℓ Pt hN o io h ga la ra La hA) (by omega)
    · exact genW_mono_L (InlineWordOps2.atomicScalarEqTbl_genW ℓ Pt w hN hwN o io h ga la ra La hA) (by omega)

local macro "mk_compSz_ge " nm:ident tbl:ident : command =>
  `(theorem $nm (w : Nat) : ∀ o v, ($tbl ℓ Pt w o).isSome = true →
      (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v :=
    fun o _ h => by cases o <;> first | exact le_rfl | simp [$tbl:term] at h)

mk_compSz_ge compSz_bytes_ge atomicBytesTbl
mk_compSz_ge compSz_varint_ge atomicVarintTbl
mk_compSz_ge compSz_append_ge atomicBytesAppendTbl
omit [BitCodec Pt] in mk_compSz_ge compSz_plain_ge atomicPlainTbl
mk_compSz_ge compSz_wrapWhisper_ge atomicWrapWhisperTbl
omit [BitCodec Pt] in mk_compSz_ge compSz_wrapPreKey_ge atomicWrapPreKeyTbl
omit [BitCodec Pt] in mk_compSz_ge compSz_spqrJoin_ge atomicSpqrStateJoinTbl

theorem compMFTbl0_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compMFTbl0 ℓ Pt w) mfX(w) 7 48 N (fun _ => 16) :=
  .orElse (.orElse
      ((compBlobEqTbl_bnd ℓ Pt w hw hN hwN).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le 16))
      (atomicL1bTbl_tblBnd ℓ Pt w hw hN hwN (compSz ℓ Pt w)))
    (.orElse (InlineScalarOps.atomicScalarWordTbl_bnd ℓ Pt w hN (compSz ℓ Pt w))
      (.orElse (InlineCheckShortCt.atomicCheckShortCtTbl_bnd16 ℓ Pt hN (compSz ℓ Pt w))
        ((InlineBvXor.atomicBvXorTbl_bnd16 ℓ Pt w hN (compSz ℓ Pt w)).mono
          (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => le_rfl))))

private theorem compMFTblX_bnd_gen (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (W : AtomicPureOp → Nat) (h88 : ∀ o, 88 + 2 * (atomicPureOps ℓ Pt).cost o ≤ W o)
    (hWI : ∀ o, 800 ≤ W o)
    (hPPK : ∀ o io, atomicParsePreKeyTbl ℓ Pt w o = some io → 1000 ≤ W o)
    (hPIB : ∀ o io, atomicPartneredInnerTbl ℓ Pt w o = some io → 1000 ≤ W o)
    (hSJ : ∀ o, 40 ≤ W o) : TblBnd (compMFTblX ℓ Pt w) mfX(w) 7 4221 N W := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  let cs := compSz ℓ Pt w
  let m {t : InlineTbl (atomicPureOps ℓ Pt)} {L0 : Nat} {W0 : AtomicPureOp → Nat}
      (h : TblBnd t mfX(w) 7 L0 N W0) (hL : L0 ≤ 4221 := by decide)
      (hW : ∀ o, W0 o ≤ W o := by intro o; have := h88 o; omega) :=
    h.mono (fun _ _ => le_rfl) le_rfl hL hW
  have hpk : TblBnd (compPreKeyTbl ℓ Pt w) mfX(w) 7 4221 N W :=
    .orElse (m (InlineWireInner.atomicWireInnerTbl_bnd ℓ Pt w hN hwN cs (fun _ => le_rfl)) (hW := hWI))
    (.orElse (tblBnd_mono_some (InlineParsePreKey.atomicParsePreKeyTbl_bnd ℓ Pt w hN hwN cs (fun _ => le_rfl))
      (fun _ _ => le_rfl) le_rfl (by decide) hPPK)
    (.orElse (tblBnd_mono_some (InlinePartneredInner.atomicPartneredInnerTbl_bnd ℓ Pt w hN hwN cs (fun _ => le_rfl))
      (fun _ _ => le_rfl) le_rfl (by decide) hPIB)
    (.orElse (m (InlineSpqrStateJoin.atomicSpqrStateJoinTbl_bnd ℓ Pt w hw hN hwN cs
      (compSz_spqrJoin_ge ℓ Pt w)) (hL := le_rfl) (hW := hSJ))
      (m (InlineSignalMsgParse.atomicSignalMsgParseTbl_bnd ℓ Pt w hw hwN cs (fun _ => le_rfl) (fun _ => le_rfl))))))
  exact .orElse
    (.orElse (m (InlineFinVal.atomicFinValTbl_bnd ℓ Pt w hN hwN cs (fun _ _ => le_rfl)))
    (.orElse (m (InlineConvOps.atomicConvTbl_bnd ℓ Pt w hw16 hN hwN cs))
    (.orElse (m (InlineBeConvOps.atomicBeConvTbl_bnd16 ℓ Pt w hN cs))
    (.orElse (m (InlineKeySerOps.atomicKeySerTbl_bnd ℓ Pt w hw16 hN hwN cs))
    (.orElse (m (InlineKeyDeserOps.atomicKeyDeserTbl_bnd84 ℓ Pt w hw16 hN hwN cs))
    (.orElse (m (InlineSplitWhisperOps.atomicSplitWhisperTbl_bnd22 ℓ Pt w hN hwN cs (fun _ => le_rfl)))
    (.orElse (m (InlinePlainOps.atomicPlainTbl_bnd77 ℓ Pt w hw0 hN hwN cs (compSz_plain_ge ℓ Pt w)))
    (.orElse (m (InlineWrapWhisper.atomicWrapWhisperTbl_bnd ℓ Pt w hN hwN cs (compSz_wrapWhisper_ge ℓ Pt w)))
    (.orElse (m (InlineSpqrAssemble.atomicSpqrAssembleTbl_bnd ℓ Pt w hw hN hwN cs))
    (.orElse (m (InlineSpqrPreamble.atomicSpqrPreambleTbl_bnd0 ℓ Pt w hN hwN cs (fun _ => le_rfl)))
    (.orElse (m (InlineWrapPreKey.atomicWrapPreKeyTbl_bnd ℓ Pt w hw hN hwN cs (compSz_wrapPreKey_ge ℓ Pt w)))
    (.orElse (m (InlineGhostStateSplit.atomicGhostStateFullTbl_bnd0 ℓ Pt w hN hwN cs (fun _ => le_rfl) (fun _ => le_rfl)))
      hpk))))))))))))
    (.orElse (m (InlineBytesOps.atomicBytesTbl_bnd ℓ Pt w hN hwN cs (compSz_bytes_ge ℓ Pt w)))
    (.orElse (m (InlineBytesLt.atomicBytesLtTbl_bnd ℓ Pt w hN hwN cs (fun _ _ _ => le_rfl)))
    (.orElse (m (InlineDeconvOps.atomicDeconvTbl_bnd ℓ Pt w hw16 hN hwN cs))
    (.orElse (m (InlineVarintOps.atomicVarintTbl_bnd ℓ Pt w hN hwN cs (compSz_varint_ge ℓ Pt w)))
    (.orElse (m (InlineWordConvExtra.atomicWordConvExtraTbl_bnd ℓ Pt w hw hN hwN cs))
      (m (InlineBytesAppend.atomicBytesAppendTbl_bnd ℓ Pt w hN hwN cs (compSz_append_ge ℓ Pt w))))))))

theorem compMFTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compMFTbl ℓ Pt w) mfX(w) 7 4221 N (fun o => 88 + 770 * (atomicPureOps ℓ Pt).cost o) :=
  .orElse (.orElse
      ((compMFTbl0_bnd ℓ Pt w hw hN hwN).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by omega))
      (.orElse ((InlineLitOps.atomicLitTbl_tblBnd ℓ Pt w compLitK hw hN (compSz ℓ Pt w)).mono
        (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by omega))
      (.orElse ((InlineFixedLitOps.atomicFixedLitTbl_bnd_cost ℓ Pt w hw hN (compSz ℓ Pt w)).mono
        (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_add_left _ _))
        ((InlineBv512Lit.atomicBv512LitTbl_bnd_cost ℓ Pt w hw hN (compSz ℓ Pt w)).mono
          (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_add_left _ _)))))
    (compMFTblX_bnd_gen ℓ Pt w hw hN hwN _ (fun _ => by omega)
      (fun o => by
        have : 1 ≤ (atomicPureOps ℓ Pt).cost o := by
          cases o <;> simp only [AtomicPureOp.cost] <;> first | omega | (have := ‹PNat›.pos; omega)
        omega)
      (fun o _ ho => by cases o <;> simp [atomicParsePreKeyTbl] at ho; change 1000 ≤ 88 + 770 * 96; omega)
      (fun o _ ho => by cases o <;> simp [atomicPartneredInnerTbl] at ho; change 1000 ≤ 88 + 770 * 128; omega)
      (fun _ => by omega))

theorem compMFTbl_bnd_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compMFTbl ℓ Pt w) mfX(w) 7 4221 N (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  .orElse (.orElse
      ((compMFTbl0_bnd ℓ Pt w hw hN hwN).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by omega))
      (.orElse ((InlineLitOps.atomicLitTbl_tblBnd_K ℓ Pt w compLitK hw hN (compSz ℓ Pt w)).mono
        (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_trans (by decide) (Nat.le_add_right _ _)))
      (.orElse ((InlineFixedLitOps.atomicFixedLitTbl_bnd ℓ Pt w hw hN (compSz ℓ Pt w)).mono
        (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_trans (by decide) (Nat.le_add_right _ _)))
        ((InlineBv512Lit.atomicBv512LitTbl_bnd1540 ℓ Pt w hw hN (compSz ℓ Pt w)).mono
          (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_trans (by decide) (Nat.le_add_right _ _))))))
    (compMFTblX_bnd_gen ℓ Pt w hw hN hwN _ (fun _ => by omega) (fun _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ => by omega))

theorem compEMF_opTableOKSize (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (compEMF ℓ Pt w).opX (compMFTbl ℓ Pt w).Covers 1377 1377 (compSz ℓ Pt w) :=
  withInlineE_opTableOKSize_covers _ _ (compMFTbl_bnd ℓ Pt w hw (N := w) (by omega) le_rfl)

omit [BitCodec Pt] in
theorem loopBase_extR' : ExtR 7 (loopBase (atomicPureOps ℓ Pt)) where
  findB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  anyB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  mapB _ ra rb := by show max 5 (max ra (rb + 4)) ≤ _; omega
  foldrB _ ra rb rc := by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
  op _ ra := by show ra ≤ _; omega

theorem compEMF_extR (w : Nat) (hw : 64 ≤ w) : ExtR 7 (compEMF ℓ Pt w) :=
  withInlineE_extR _ _ (loopBase_extR' ℓ Pt) (compMFTbl_bnd ℓ Pt w hw (N := w) (by omega) le_rfl) le_rfl

theorem compEMF_extL (w : Nat) (hw : 64 ≤ w) {C : Nat} (hC : 4225 ≤ C) : ExtL C (compEMF ℓ Pt w) :=
  withInlineE_extL _ _ (loopBase_extL (atomicPureOps ℓ Pt) (by omega))
    (compMFTbl_bnd ℓ Pt w hw (N := w) (by omega) le_rfl) (by omega)

@[expose] def compOpW (o : AtomicPureOp) : Nat := 88 + 770 * (atomicPureOps ℓ Pt).cost o

theorem compEMF_extWOp (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (compOpW ℓ Pt) (compEMF ℓ Pt w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp (atomicPureOps ℓ Pt) hN _)
    (compMFTbl_bnd ℓ Pt w hw hN hwN) (fun _ => le_rfl)

theorem compEMF_extWOp_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (compEMF ℓ Pt w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp (atomicPureOps ℓ Pt) hN _)
    (compMFTbl_bnd_K ℓ Pt w hw hN hwN) (fun _ => le_rfl)

@[expose, simp] def baseMFOpB (K : Nat) : AtomicPureOp → Bool
  | .pbytesEq _ _ | .bytesEq _ _ | .pkEq | .idKeyEq | .finEq _ | .plainEq
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _ | .pbytesLen _ | .bytesLen _
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq | .bv128Xor
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _
  | .finVal _ | .pbVarint | .u64LeBytes | .bytesToU64Le | .u32BeBytes
  | .pbytesCons _ _ | .bytesCons _ _ | .pbytesTakeK _ _ | .bytesTakeK _ _ | .pbytesTake _
  | .bytesTake _ | .pbytesDrop _ | .bytesDrop _ | .pbytesCat _ _ | .bytesCat _ _
  | .bytesAppend8 | .bytesAppend16 | .bytesLtOp _ _
  | .bv128ToBytes16 | .bv256ToBytes32 | .bv512ToBytes64 | .bv256ToPbytes32 | .bv512ToPbytes64
  | .bytesToBv128 | .bytesToBv256 | .pbytesToBv256 | .idKeyOfPbytes | .pkOfPbytes
  | .idKeySerialize | .pkSerialize | .pkDeserialize | .checkShortCiphertext
  | .splitWhisperWire | .plainDefault | .plainToBytes | .fitPlain | .bytesToPlain | .wrapWhisperWire => true
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ K)
  | _ => false

@[expose] def compMFOpB : AtomicPureOp → Bool
  | .wrapPreKeyWire | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes
  | .signalMsgParse | .isValidSignalWire | .spqrAssembleMsg | .spqrParsePreamble
  | .spqrStateJoin | .ghostStateJoin | .ghostStateSplit => true
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ compLitK)
  | o => baseMFOpB compLitK o

@[expose] def BaseCovers (w K : Nat) (o : AtomicPureOp) : Prop :=
  (compMFTbl0 ℓ Pt w).Covers o ∨
  (atomicLitTbl ℓ Pt w K ⊕ₜ atomicFixedLitTbl ℓ Pt w ⊕ₜ atomicBv512LitTbl ℓ Pt w).Covers o ∨
  (atomicFinValTbl ℓ Pt w ⊕ₜ atomicConvTbl ℓ Pt w ⊕ₜ atomicBeConvTbl ℓ Pt w ⊕ₜ
    atomicKeySerTbl ℓ Pt w ⊕ₜ atomicKeyDeserTbl ℓ Pt w ⊕ₜ atomicSplitWhisperTbl ℓ Pt w ⊕ₜ
    atomicPlainTbl ℓ Pt w ⊕ₜ atomicWrapWhisperTbl ℓ Pt w).Covers o ∨
  (atomicBytesTbl ℓ Pt w ⊕ₜ atomicBytesLtTbl ℓ Pt w ⊕ₜ atomicDeconvTbl ℓ Pt w ⊕ₜ
    atomicVarintTbl ℓ Pt w ⊕ₜ atomicWordConvExtraTbl ℓ Pt w ⊕ₜ atomicBytesAppendTbl ℓ Pt w).Covers o

theorem baseMFOpB_covers (w K : Nat) (hw : 64 ≤ w) (hK : K ≤ 128) (o : AtomicPureOp)
    (h : baseMFOpB K o = true) : BaseCovers ℓ Pt w K o := by
  simp only [BaseCovers, compMFTbl0, atomicL1bTbl, orElse_covers_iff]
  cases o <;> simp only [baseMFOpB, Bool.false_eq_true, decide_eq_true_eq] at h
  case pbytesEq | bytesEq | pkEq | idKeyEq | finEq | plainEq =>
    exact Or.inl (Or.inl (Or.inl (blobEqTbl_covers w _ rfl)))
  case pu32OfNat | u8OfNat | u32OfNat | u64OfNat | pu32ToU32 | u32ToPu32 =>
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (InlineWordOps2.atomicScalarTbl_covers ℓ Pt (by simp))))))
  case pu32ToNat | u8ToNat | u8Lt | u32ToNat | u32Lt | u32Add | u32Sub | u64ToNat | u64Lt | u64Add | u64Sub | u64Trunc8 =>
    exact Or.inl (Or.inr (Or.inl (InlineScalarOps.atomicScalarWordTbl_covers ℓ Pt w (by simp))))
  case pu32Eq | u8Eq | u32Eq | u64Eq | bv128Eq | bv256Eq =>
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (InlineWordOps2.atomicScalarEqTbl_covers ℓ Pt w (by simp))))))
  case pbytesLit m v =>
    simp only [InlineLitOps.atomicLitTbl_covers_pbytesLit ℓ Pt w K hw m v (by omega) h, true_or, or_true]
  case bytesLit m v =>
    simp only [InlineLitOps.atomicLitTbl_covers_bytesLit ℓ Pt w K hw m v (by omega) h, true_or, or_true]
  all_goals simp only [
    InlineWordOps.atomicWordTbl_covers_pbytesWiden ℓ Pt w, InlineWordOps.atomicWordTbl_covers_bytesWiden ℓ Pt w,
    InlineWordOps.atomicWordTbl_covers_pbytesToBytes ℓ Pt w, InlineWordOps.atomicWordTbl_covers_bytesToPbytes ℓ Pt w,
    InlineWordOps.atomicWordTbl_covers_pbytesLen ℓ Pt w, InlineWordOps.atomicWordTbl_covers_bytesLen ℓ Pt w,
    InlineBvXor.atomicBvXorTbl_covers_bv128Xor ℓ Pt w, InlineVarintOps.atomicVarintTbl_covers_pbVarint ℓ Pt w,
    InlineWordConvExtra.atomicWordConvExtraTbl_covers_u64LeBytes ℓ Pt w,
    InlineWordConvExtra.atomicWordConvExtraTbl_covers_bytesToU64Le ℓ Pt w,
    InlineBeConvOps.atomicBeConvTbl_covers_u32BeBytes ℓ Pt w, InlineFinVal.atomicFinValTbl_covers ℓ Pt w,
    InlineConvOps.atomicConvTbl_covers_bv128ToBytes16 ℓ Pt w, InlineConvOps.atomicConvTbl_covers_bv256ToBytes32 ℓ Pt w,
    InlineConvOps.atomicConvTbl_covers_bv512ToBytes64 ℓ Pt w, InlineConvOps.atomicConvTbl_covers_bv256ToPbytes32 ℓ Pt w,
    InlineConvOps.atomicConvTbl_covers_bv512ToPbytes64 ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesCons ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesCons ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesTakeK ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesTakeK ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesTake ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesTake ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesDrop ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesDrop ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesCat ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesCat ℓ Pt w,
    InlineBytesAppend.atomicBytesAppendTbl_covers_bytesAppend8 ℓ Pt w,
    InlineBytesAppend.atomicBytesAppendTbl_covers_bytesAppend16 ℓ Pt w,
    InlineBytesLt.atomicBytesLtTbl_covers ℓ Pt w, InlineDeconvOps.atomicDeconvTbl_covers_bytesToBv128 ℓ Pt w,
    InlineDeconvOps.atomicDeconvTbl_covers_bytesToBv256 ℓ Pt w,
    InlineDeconvOps.atomicDeconvTbl_covers_pbytesToBv256 ℓ Pt w,
    InlineDeconvOps.atomicDeconvTbl_covers_idKeyOfPbytes ℓ Pt w, InlineDeconvOps.atomicDeconvTbl_covers_pkOfPbytes ℓ Pt w,
    InlineKeySerOps.atomicKeySerTbl_covers_idKeySerialize ℓ Pt w,
    InlineKeySerOps.atomicKeySerTbl_covers_pkSerialize ℓ Pt w,
    InlineKeyDeserOps.atomicKeyDeserTbl_covers_pkDeserialize ℓ Pt w,
    InlineCheckShortCt.atomicCheckShortCtTbl_covers ℓ Pt,
    InlineSplitWhisperOps.atomicSplitWhisperTbl_covers_splitWhisperWire ℓ Pt w,
    InlinePlainOps.atomicPlainTbl_covers_plainDefault ℓ Pt w, InlinePlainOps.atomicPlainTbl_covers_plainToBytes ℓ Pt w,
    InlinePlainOps.atomicPlainTbl_covers_fitPlain ℓ Pt w, InlinePlainOps.atomicPlainTbl_covers_bytesToPlain ℓ Pt w,
    InlineWrapWhisper.atomicWrapWhisperTbl_covers_wrapWhisperWire ℓ Pt w,
    InlineFixedLitOps.atomicFixedLitTbl_covers_pu32Lit ℓ Pt w hw,
    InlineFixedLitOps.atomicFixedLitTbl_covers_u8Lit ℓ Pt w hw,
    InlineFixedLitOps.atomicFixedLitTbl_covers_u32Lit ℓ Pt w hw,
    InlineFixedLitOps.atomicFixedLitTbl_covers_u64Lit ℓ Pt w hw,
    InlineFixedLitOps.atomicFixedLitTbl_covers_bv128Lit ℓ Pt w hw,
    InlineFixedLitOps.atomicFixedLitTbl_covers_bv256Lit ℓ Pt w hw,
    InlineBv512Lit.atomicBv512LitTbl_covers_bv512Lit ℓ Pt w hw, true_or, or_true]

theorem compMFOpB_covers (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (h : compMFOpB o = true) :
    (compMFTbl ℓ Pt w).Covers o := by
  by_cases hb : baseMFOpB compLitK o = true
  · have hbc := baseMFOpB_covers ℓ Pt w compLitK hw le_rfl o hb
    simp only [BaseCovers, orElse_covers_iff] at hbc
    simp only [compMFTbl, compLitAllTbl, compMFTblX, orElse_covers_iff]
    rcases hbc with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · rcases h3 with hc | hc | hc | hc | hc | hc | hc | hc <;> simp only [hc, true_or, or_true]
    · exact Or.inr (Or.inr h4)
  · simp only [compMFTbl, compMFTblX, compPreKeyTbl, orElse_covers_iff]
    cases o <;> simp only [compMFOpB, baseMFOpB, Bool.false_eq_true, not_true_eq_false] at h hb
    all_goals first | exact absurd h hb | simp only [
      InlineWrapPreKey.atomicWrapPreKeyTbl_covers_wrapPreKeyWire ℓ Pt w,
      InlineSpqrAssemble.atomicSpqrAssembleTbl_covers_spqrAssembleMsg ℓ Pt w,
      InlineSpqrPreamble.atomicSpqrPreambleTbl_covers_spqrParsePreamble ℓ Pt w,
      InlineGhostStateSplit.atomicGhostStateFullTbl_covers_ghostStateJoin ℓ Pt w,
      InlineGhostStateSplit.atomicGhostStateFullTbl_covers_ghostStateSplit ℓ Pt w,
      InlineWireInner.atomicWireInnerTbl_covers_wireInnerBytes ℓ Pt w,
      InlineParsePreKey.atomicParsePreKeyTbl_covers_parsePreKeyWire ℓ Pt w,
      InlinePartneredInner.atomicPartneredInnerTbl_covers_partneredInnerBytes ℓ Pt w,
      InlineSpqrStateJoin.atomicSpqrStateJoinTbl_covers_spqrStateJoin ℓ Pt w,
      InlineSignalMsgParse.atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w,
      InlineSignalMsgParse.atomicSignalMsgParseTbl_covers_isValidSignalWire ℓ Pt w, true_or, or_true]

theorem compEMF_extOKOn_opB (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => compMFOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  have h := inlineE_extOKOn (compMFTbl ℓ Pt w) hB (compMFTbl_OK ℓ Pt w B hw)
  { h with op_ok := fun o a ga la ra Xa hP ha => h.op_ok o a ga la ra Xa (compMFOpB_covers ℓ Pt w hw o hP) ha }

end Computational.Proofs.WordRAM.Compile.CompMFTable
