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
public import Computational.Proofs.WordRAM.Compile.PqDynSites  -- proof-setup: allow-public-import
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
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import

/-!
# The PQXDH macro-free op table (`PqMFTable`)

Untrusted, proofs-only. Assembled inline table `pqMFTbl` and macro-free expression code
`pqEMF w := inlineE (pqMFTbl w)` for PQXDH ops (`ℓ = 0`, `Pt = Empty`).
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqMFTable

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (AtomicPureOp pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl_OK inlineE inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicL1bTbl_OK)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl
  atomicScalarWordTbl_OK atomicScalarWordTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl
  atomicCheckShortCtTbl_OK atomicCheckShortCtTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl atomicBvXorTbl_OK
  atomicBvXorTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize_covers
  withInlineE_extR withInlineE_extL withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp genW_mono_L)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_OK
  atomicLitTbl_tblBnd atomicLitTbl_tblBnd_K)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl atomicFinValTbl_OK
  atomicFinValTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl atomicConvTbl_OK
  atomicConvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl atomicBeConvTbl_OK
  atomicBeConvTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (atomicKeySerTbl atomicKeySerTbl_OK
  atomicKeySerTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (atomicKeyDeserTbl
  atomicKeyDeserTbl_OK atomicKeyDeserTbl_bnd84)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl atomicBytesTbl_OK
  atomicBytesTbl_bnd capK genW_cons genW_drop genW_cat genW_takeN genW_take)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (atomicBytesAppendTbl
  atomicBytesAppendTbl_OK atomicBytesAppendTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (atomicBytesLtTbl atomicBytesLtTbl_OK
  atomicBytesLtTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl atomicDeconvTbl_OK
  atomicDeconvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl
  atomicFixedLitTbl_OK atomicFixedLitTbl_bnd atomicFixedLitTbl_bnd_cost)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl atomicBv512LitTbl_OK
  atomicBv512LitTbl_bnd1540 atomicBv512LitTbl_bnd_cost)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (atomicVarintTbl atomicVarintTbl_OK
  atomicVarintTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl
  atomicWordConvExtraTbl_OK atomicWordConvExtraTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl
  atomicSplitWhisperTbl_OK atomicSplitWhisperTbl_bnd22)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (atomicPlainTbl atomicPlainTbl_OK
  atomicPlainTbl_bnd77)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl
  atomicWrapWhisperTbl_OK atomicWrapWhisperTbl_bnd)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compBlobEqTbl_bnd
  atomicL1bTbl_tblBnd tblBnd_mono_isSome loopBase_extR' BaseCovers baseMFOpB baseMFOpB_covers)

abbrev pqLitK : Nat := 36

@[expose] def pqMFTbl0 (w : Nat) : InlineTbl pqAtomicOps :=
  ((compBlobEqTbl 0 Empty w).orElse (atomicL1bTbl 0 Empty w)).orElse
    ((atomicScalarWordTbl 0 Empty w).orElse
      ((atomicCheckShortCtTbl 0 Empty).orElse (atomicBvXorTbl 0 Empty w)))

@[expose] def pqLitAllTbl (w : Nat) : InlineTbl pqAtomicOps :=
  (atomicLitTbl 0 Empty w pqLitK).orElse
    ((atomicFixedLitTbl 0 Empty w).orElse (atomicBv512LitTbl 0 Empty w))

@[expose] def pqMFTblX (w : Nat) : InlineTbl pqAtomicOps :=
  ((atomicFinValTbl 0 Empty w).orElse
    ((atomicConvTbl 0 Empty w).orElse
      ((atomicBeConvTbl 0 Empty w).orElse
        ((atomicKeySerTbl 0 Empty w).orElse
          ((atomicKeyDeserTbl 0 Empty w).orElse
            ((atomicSplitWhisperTbl 0 Empty w).orElse
              ((atomicPlainTbl 0 Empty w).orElse (atomicWrapWhisperTbl 0 Empty w)))))))).orElse
    ((atomicBytesTbl 0 Empty w).orElse
      ((atomicBytesLtTbl 0 Empty w).orElse
        ((atomicDeconvTbl 0 Empty w).orElse
          ((atomicVarintTbl 0 Empty w).orElse
            ((atomicWordConvExtraTbl 0 Empty w).orElse (atomicBytesAppendTbl 0 Empty w))))))

@[expose] def pqMFTbl (w : Nat) : InlineTbl pqAtomicOps :=
  ((pqMFTbl0 w).orElse (pqLitAllTbl w)).orElse (pqMFTblX w)

@[expose] def pqEMF (w : Nat) : ExtCode pqAtomicOps := inlineE (pqMFTbl w)

theorem pqMFTbl_OK (w B : Nat) (hw : 64 ≤ w) : (pqMFTbl w).OK w (@sEnc pqAtomicSig _) B :=
  let o {t₁ t₂} := @InlineTbl.orElse_OK _ _ w B (@sEnc pqAtomicSig _) t₁ t₂
  o (o (o (o (blobEqTbl_OK w B _) (atomicL1bTbl_OK 0 Empty w B hw))
          (o (atomicScalarWordTbl_OK 0 Empty w B hw)
             (o (atomicCheckShortCtTbl_OK 0 Empty w B hw) (atomicBvXorTbl_OK 0 Empty w B hw))))
       (o (atomicLitTbl_OK 0 Empty w pqLitK B (by omega))
          (o (atomicFixedLitTbl_OK 0 Empty w B (by omega)) (atomicBv512LitTbl_OK 0 Empty w B hw))))
    (o (o (atomicFinValTbl_OK 0 Empty w B (by omega))
          (o (atomicConvTbl_OK 0 Empty w B (by omega))
             (o (atomicBeConvTbl_OK 0 Empty w B hw)
                (o (atomicKeySerTbl_OK 0 Empty w B (by omega))
                   (o (atomicKeyDeserTbl_OK 0 Empty w B (by omega))
                      (o (atomicSplitWhisperTbl_OK 0 Empty w B (by omega))
                         (o (atomicPlainTbl_OK 0 Empty w B (by omega))
                            (atomicWrapWhisperTbl_OK 0 Empty w B (by omega)))))))))
       (o (atomicBytesTbl_OK 0 Empty w B (by omega))
          (o (atomicBytesLtTbl_OK 0 Empty w B (by omega))
             (o (atomicDeconvTbl_OK 0 Empty w B (by omega))
                (o (atomicVarintTbl_OK 0 Empty w B (by omega))
                   (o (atomicWordConvExtraTbl_OK 0 Empty w B (by omega))
                      (atomicBytesAppendTbl_OK 0 Empty w B (by omega))))))))

theorem pqEMF_extOKOn (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (pqMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  inlineE_extOKOn (pqMFTbl w) hB (pqMFTbl_OK w B hw)

theorem pqMFTbl0_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl0 w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 48 N
      (fun _ => 16) :=
  TblBnd.orElse
    (TblBnd.orElse
      ((compBlobEqTbl_bnd 0 Empty w hw hN hwN).mono (fun o _ => by cases o <;> exact le_rfl)
        le_rfl le_rfl (fun _ => Nat.zero_le 16))
      (atomicL1bTbl_tblBnd 0 Empty w hw hN hwN (pqSz w)))
    (TblBnd.orElse (atomicScalarWordTbl_bnd 0 Empty w hN (pqSz w))
      (TblBnd.orElse (atomicCheckShortCtTbl_bnd16 0 Empty hN (pqSz w))
        ((atomicBvXorTbl_bnd16 0 Empty w hN (pqSz w)).mono
          (fun o _ => by cases o <;> exact le_rfl) le_rfl (by decide) (fun _ => le_rfl))))

theorem pqSz_bytes_ge (w : Nat) : ∀ o v, (atomicBytesTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact le_rfl | simp [atomicBytesTbl] at h

theorem pqSz_varint_ge (w : Nat) : ∀ o v, (atomicVarintTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact le_rfl | simp [atomicVarintTbl] at h

theorem pqSz_append_ge (w : Nat) : ∀ o v, (atomicBytesAppendTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact le_rfl | simp [atomicBytesAppendTbl] at h

theorem pqSz_plain_ge (w : Nat) : ∀ o v, (atomicPlainTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact le_rfl | simp [atomicPlainTbl] at h

theorem pqSz_wrapWhisper_ge (w : Nat) : ∀ o v, (atomicWrapWhisperTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact le_rfl | simp [atomicWrapWhisperTbl] at h

theorem bits_capK_le_w {w k : Nat} (hw : 1 ≤ w) : _root_.ReductionDsl.bits (capK w k) ≤ w := by
  apply bits_le_of_lt_two_pow hw; unfold capK
  have := Nat.one_le_pow w 2 (by decide); have := Nat.min_le_right k (2 ^ w - 1); omega

theorem atomicBytesTbl_bnd_386 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (atomicBytesTbl 0 Empty w)
      (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 87 N (fun _ => 386) := by
  have hb0 := atomicBytesTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_bytes_ge w)
  refine ⟨hb0.x_le, hb0.req_le, hb0.len_le, fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first
    | exact genW_mono_L (genW_cons hN hwN _ ga la ra La hA) (by omega)
    | exact genW_mono_L (genW_drop hN hwN ga la ra La hA) (by omega)
    | exact genW_mono_L (genW_cat hN hwN ga la ra La hA) (by omega)
    | exact genW_mono_L (genW_takeN hN hwN ga la ra La hA) (by omega)
    | (rename_i n k
       have hbk : _root_.ReductionDsl.bits (capK w (k : Nat)) ≤ 192 :=
         (bits_capK_le_w (by omega)).trans hw192
       exact genW_mono_L (genW_take hN hwN _ ga la ra La hA)
         (by show La + (2 * _root_.ReductionDsl.bits (capK w (k : Nat)) + 2) ≤ 386 + La; omega))

theorem pqMFTbl_bnd_gen (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (W : AtomicPureOp → Nat) (h88 : ∀ o, 88 ≤ W o)
    (hLit : TblBnd (pqLitAllTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W)
    (hPlain : TblBnd (atomicPlainTbl 0 Empty w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W)
    (hWrap : TblBnd (atomicWrapWhisperTbl 0 Empty w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W)
    (hBytes : TblBnd (atomicBytesTbl 0 Empty w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W :=
  let m {t L0 W0} (h : TblBnd t (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 L0 N W0)
      (hL : L0 ≤ 94) (hW : ∀ o, W0 o ≤ W o) := h.mono (fun _ _ => le_rfl) le_rfl hL hW
  let le88 (c : Nat) (hc : c ≤ 88) : ∀ o, c ≤ W o := fun o => le_trans hc (h88 o)
  TblBnd.orElse (TblBnd.orElse (m (pqMFTbl0_bnd w hw hN hwN) (by decide) (le88 16 (by decide))) hLit)
    (TblBnd.orElse
      (TblBnd.orElse (m (atomicFinValTbl_bnd 0 Empty w hN hwN (pqSz w) (fun _ _ => le_rfl)) (by decide) (fun _ => Nat.zero_le _))
      (TblBnd.orElse (m (atomicConvTbl_bnd 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) h88)
      (TblBnd.orElse (m (atomicBeConvTbl_bnd16 0 Empty w hN (pqSz w)) (by decide) (le88 16 (by decide)))
      (TblBnd.orElse (m (atomicKeySerTbl_bnd 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) h88)
      (TblBnd.orElse (m (atomicKeyDeserTbl_bnd84 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) h88)
      (TblBnd.orElse (m (atomicSplitWhisperTbl_bnd22 0 Empty w hN hwN (pqSz w) (fun _ => le_rfl)) (by decide) (le88 22 (by decide)))
      (TblBnd.orElse hPlain hWrap)))))))
      (TblBnd.orElse hBytes
      (TblBnd.orElse (m (atomicBytesLtTbl_bnd 0 Empty w hN hwN (pqSz w) (fun _ _ _ => le_rfl)) (by decide) (le88 44 (by decide)))
      (TblBnd.orElse (m (atomicDeconvTbl_bnd 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) h88)
      (TblBnd.orElse (m (atomicVarintTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_varint_ge w)) (by decide) (le88 22 (by decide)))
      (TblBnd.orElse (m (atomicWordConvExtraTbl_bnd 0 Empty w hw hN hwN (pqSz w)) (by decide) h88)
        (m (atomicBytesAppendTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_append_ge w)) le_rfl (le88 36 (by decide)))))))))

private theorem pqLitAllTbl_bnd_1954 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) :
    TblBnd (pqLitAllTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N (fun _ => 1954) :=
  TblBnd.orElse
    ((atomicLitTbl_tblBnd_K 0 Empty w pqLitK hw hN (pqSz w)).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by decide))
    (TblBnd.orElse
      ((atomicFixedLitTbl_bnd 0 Empty w hw hN (pqSz w)).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by decide))
      ((atomicBv512LitTbl_bnd1540 0 Empty w hw hN (pqSz w)).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by decide)))

private theorem pqMFTbl_bnd_cost (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (A B : Nat) (hA : 88 ≤ A) (hB : 2 ≤ B)
    (hLit : TblBnd (pqLitAllTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun o => A + B * pqAtomicOps.cost o)) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun o => A + B * pqAtomicOps.cost o) :=
  pqMFTbl_bnd_gen w hw hN hwN _ (fun _ => le_trans hA (Nat.le_add_right _ _)) hLit
    ((atomicPlainTbl_bnd77 0 Empty w (by omega) hN hwN (pqSz w) (pqSz_plain_ge w)).mono
      (fun _ _ => le_rfl) le_rfl (by decide) (fun o => Nat.add_le_add hA (Nat.mul_le_mul_right _ hB)))
    ((atomicWrapWhisperTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_wrapWhisper_ge w)).mono
      (fun _ _ => le_rfl) le_rfl (by decide)
      (fun o => by have := Nat.mul_le_mul_right (pqAtomicOps.cost o) hB; dsimp only [pqAtomicOps] at this ⊢; omega))
    ((atomicBytesTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_bytes_ge w)).mono
      (fun _ _ => le_rfl) le_rfl (by decide) (fun o => Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hB)))

theorem pqMFTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun o => 88 + 770 * pqAtomicOps.cost o) :=
  pqMFTbl_bnd_cost w hw hN hwN 88 770 le_rfl (by decide)
    (TblBnd.orElse ((atomicLitTbl_tblBnd 0 Empty w pqLitK hw hN (pqSz w)).mono
        (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by show 62 * pqAtomicOps.cost _ ≤ _; omega))
      (TblBnd.orElse ((atomicFixedLitTbl_bnd_cost 0 Empty w hw hN (pqSz w)).mono
          (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_add_left _ _))
        ((atomicBv512LitTbl_bnd_cost 0 Empty w hw hN (pqSz w)).mono
          (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.le_add_left _ _))))

theorem pqEMF_opTableOKSize (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (pqEMF w).opX (pqMFTbl w).Covers 1377 1377 (pqSz w) :=
  withInlineE_opTableOKSize_covers _ _ (pqMFTbl_bnd w hw (N := w) (by omega) le_rfl)

theorem loopBase_extR : ExtR 7 (loopBase pqAtomicOps) := loopBase_extR' 0 Empty

theorem pqEMF_extR (w : Nat) (hw : 64 ≤ w) : ExtR 7 (pqEMF w) :=
  withInlineE_extR _ _ loopBase_extR (pqMFTbl_bnd w hw (N := w) (by omega) le_rfl) le_rfl

theorem pqEMF_extL (w : Nat) (hw : 64 ≤ w) {C : Nat} (hC : 98 ≤ C) : ExtL C (pqEMF w) :=
  withInlineE_extL _ _ (loopBase_extL pqAtomicOps (by omega))
    (pqMFTbl_bnd w hw (N := w) (by omega) le_rfl) (by omega)

theorem pqMFTbl_bnd_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun o => 1954 + 2 * pqAtomicOps.cost o) :=
  pqMFTbl_bnd_cost w hw hN hwN 1954 2 (by decide) le_rfl
    ((pqLitAllTbl_bnd_1954 w hw hN).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.le_add_right _ _))

theorem pqMFTbl_bnd_1954 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N (fun _ => 1954) :=
  pqMFTbl_bnd_gen w hw hN hwN _ (fun _ => by decide) (pqLitAllTbl_bnd_1954 w hw hN)
    (tblBnd_mono_isSome (atomicPlainTbl_bnd77 0 Empty w (by omega) hN hwN (pqSz w) (pqSz_plain_ge w))
      (fun _ _ => le_rfl) le_rfl (by decide) (fun o hs => by cases o <;> first | decide | simp [atomicPlainTbl] at hs))
    (tblBnd_mono_isSome (atomicWrapWhisperTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_wrapWhisper_ge w))
      (fun _ _ => le_rfl) le_rfl (by decide) (fun o hs => by cases o <;> first | decide | simp [atomicWrapWhisperTbl] at hs))
    ((atomicBytesTbl_bnd_386 w hw hw192 hN hwN).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by decide))

theorem pqEMF_extWOp_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (fun o => 1954 + 2 * pqAtomicOps.cost o) (pqEMF w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp pqAtomicOps hN _) (pqMFTbl_bnd_K w hw hN hwN) (fun _ => le_rfl)

@[expose] def pqMFOpB : AtomicPureOp → Bool
  | .pbytesEq _ _ | .bytesEq _ _ | .pkEq | .idKeyEq | .finEq _ | .plainEq => true
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _
  | .pbytesLen _ | .bytesLen _ => true
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32 => true
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8 => true
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq | .bv128Xor => true
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ pqLitK)
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => true
  | .finVal _ | .pbVarint | .u64LeBytes | .bytesToU64Le | .u32BeBytes => true
  | .pbytesCons _ _ | .bytesCons _ _ | .pbytesTakeK _ _ | .bytesTakeK _ _ | .pbytesTake _
  | .bytesTake _ | .pbytesDrop _ | .bytesDrop _ | .pbytesCat _ _ | .bytesCat _ _
  | .bytesAppend8 | .bytesAppend16 | .bytesLtOp _ _ => true
  | .bv128ToBytes16 | .bv256ToBytes32 | .bv512ToBytes64 | .bv256ToPbytes32 | .bv512ToPbytes64
  | .bytesToBv128 | .bytesToBv256 | .pbytesToBv256 | .idKeyOfPbytes | .pkOfPbytes
  | .idKeySerialize | .pkSerialize | .pkDeserialize | .checkShortCiphertext
  | .splitWhisperWire | .plainDefault | .plainToBytes | .fitPlain | .bytesToPlain
  | .wrapWhisperWire => true
  | _ => false

theorem pqMFOpB_covers (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (h : pqMFOpB o = true) :
    (pqMFTbl w).Covers o := by
  have hbc := baseMFOpB_covers 0 Empty w pqLitK hw (by decide) o (by cases o <;> exact h)
  simp only [BaseCovers] at hbc
  rcases hbc with h1 | h2 | h3 | h4
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl h1)))
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr h2)))
  · exact InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h3)))
  · exact InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr h4)))

theorem pqEMF_extOKOn_opB (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  let h := pqEMF_extOKOn w B hw hB M
  { h with op_ok := fun o a ga la ra Xa hP ha => h.op_ok o a ga la ra Xa (pqMFOpB_covers w hw o hP) ha }

end Computational.Proofs.WordRAM.Compile.PqMFTable
