/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineBytesAppend
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineDeconvOps
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.InlineScalarOps
import Computational.Proofs.WordRAM.Compile.InlineBvXor
import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineBv512Lit
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWireInner
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin

/-! # Touched-address sidecar for assembled macro-free op tables (`MFTables`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables

open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ops atomicSig atomicPureOps pqAtomicSig pqAtomicOps
  reductionSizeBudget)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFTbl compEMF compMFOpB
  compMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqLitK pqMFTbl pqEMF pqMFOpB pqMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFTbl pqAuthEMF pqAuthMFOpB
  pqAuthMFOpB_covers)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compOpSizeCap compUncoveredOp
  compBaseMFTbl compFullTbl compFullEMF compFullTbl_covers_of_opSize_le_cap)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InlineTbl.OKT InlineTbl.orElse_OKT
  ExtOKOnT extOKOnT_withInlineE_covers)

theorem extOKOnT_mono_pred {S : Sig} {O : Ops S} {P Q : O.Op → Prop} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {E : ExtCode O}
    (h : ExtOKOnT P w M enc B E) (hQP : ∀ o, Q o → P o) :
    ExtOKOnT Q w M enc B E where
  findB_ok := h.findB_ok
  anyB_ok := h.anyB_ok
  mapB_ok := h.mapB_ok
  foldrB_ok := h.foldrB_ok
  op_ok o a ga la ra Xa hQ ha := h.op_ok o a ga la ra Xa (hQP o hQ) ha

local infixr:65 " ⊕ᵀ " => InlineTbl.orElse_OKT

private theorem mfTbl0_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (CompMFTable.compMFTbl0 ℓ Pt w) :=
  (Touched.Inline.BlobEq.blobEqTbl_OKT w B _ ⊕ᵀ InlineWordOps2.atomicL1bTbl_OKT ℓ Pt w B hw) ⊕ᵀ
    (InlineScalarOps.atomicScalarWordTbl_OKT ℓ Pt w B hw ⊕ᵀ
      InlineCheckShortCt.atomicCheckShortCtTbl_OKT ℓ Pt w B hw ⊕ᵀ
      InlineBvXor.atomicBvXorTbl_OKT ℓ Pt w B hw)

private theorem mfTblX_right_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B
      ((InlineBytesOps.atomicBytesTbl ℓ Pt w).orElse
        ((InlineBytesLt.atomicBytesLtTbl ℓ Pt w).orElse
          ((InlineDeconvOps.atomicDeconvTbl ℓ Pt w).orElse
            ((InlineVarintOps.atomicVarintTbl ℓ Pt w).orElse
              ((InlineWordConvExtra.atomicWordConvExtraTbl ℓ Pt w).orElse
                (InlineBytesAppend.atomicBytesAppendTbl ℓ Pt w)))))) :=
  InlineBytesOps.atomicBytesTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineBytesLt.atomicBytesLtTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineDeconvOps.atomicDeconvTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineVarintOps.atomicVarintTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineWordConvExtra.atomicWordConvExtraTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineBytesAppend.atomicBytesAppendTbl_OKT ℓ Pt w B (by omega)

section CompMF
variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem compMFTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compMFTbl ℓ Pt w) :=
  (mfTbl0_OKT ℓ Pt w B hw ⊕ᵀ
    (InlineLitOps.atomicLitTbl_OKT ℓ Pt w compLitK B (by omega) ⊕ᵀ
      InlineFixedLitOps.atomicFixedLitTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
      InlineBv512Lit.atomicBv512LitTbl_OKT ℓ Pt w B hw)) ⊕ᵀ
  ((InlineFinVal.atomicFinValTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineConvOps.atomicConvTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineBeConvOps.atomicBeConvTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineKeySerOps.atomicKeySerTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineKeyDeserOps.atomicKeyDeserTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineSplitWhisperOps.atomicSplitWhisperTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlinePlainOps.atomicPlainTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineWrapWhisper.atomicWrapWhisperTbl_OKT ℓ Pt w B (by omega) ⊕ᵀ
    InlineSpqrAssemble.atomicSpqrAssembleTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineSpqrPreamble.atomicSpqrPreambleTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineWrapPreKey.atomicWrapPreKeyTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineGhostStateSplit.atomicGhostStateFullTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineWireInner.atomicWireInnerTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineParsePreKey.atomicParsePreKeyTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlinePartneredInner.atomicPartneredInnerTbl_OKT ℓ Pt w B hw ⊕ᵀ
    InlineSpqrStateJoin.atomicSpqrStateJoinTbl_OKT ℓ Pt w B hw ⊕ᵀ
    Touched.Inline.SignalMsgParse.atomicSignalMsgParseTbl_OKT ℓ Pt w B hw) ⊕ᵀ
    mfTblX_right_OKT ℓ Pt w B hw)

theorem compEMF_extOKOnT_opB (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt))) :
    ExtOKOnT (fun o => compMFOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  extOKOnT_mono_pred
    (extOKOnT_withInlineE_covers _ _ hLoop (compMFTbl_OKT ℓ Pt w B hw))
    (compMFOpB_covers ℓ Pt w hw)

theorem compBaseMFTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compBaseMFTbl ℓ Pt w) :=
  compMFTbl_OKT ℓ Pt w B hw ⊕ᵀ InlineLitOps.atomicLitTbl_OKT ℓ Pt w compOpSizeCap B (by omega)

theorem compFullTbl_OKT (w B : Nat) (hw : 64 ≤ w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compFullTbl ℓ Pt w extraTbl) :=
  compBaseMFTbl_OKT ℓ Pt w B hw ⊕ᵀ hextra

theorem compFullEMF_extOKOnT_cap (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt)))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  extOKOnT_mono_pred
    (extOKOnT_withInlineE_covers _ _ hLoop (compFullTbl_OKT ℓ Pt w B hw extraTbl hextra))
    (compFullTbl_covers_of_opSize_le_cap ℓ Pt w hw extraTbl hCov)

theorem compFullEMF_extOKOnT (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt)))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  extOKOnT_mono_pred (compFullEMF_extOKOnT_cap ℓ Pt w B hw M extraTbl hLoop hextra hCov)
    fun _ hsz => le_trans hsz (by unfold compOpSizeCap; omega)

end CompMF

private theorem pqMFTbl_OKT_aux (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqMFTbl w) :=
  (mfTbl0_OKT 0 Empty w B hw ⊕ᵀ
    (InlineLitOps.atomicLitTbl_OKT 0 Empty w pqLitK B (by omega) ⊕ᵀ
      InlineFixedLitOps.atomicFixedLitTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
      InlineBv512Lit.atomicBv512LitTbl_OKT 0 Empty w B hw)) ⊕ᵀ
  ((InlineFinVal.atomicFinValTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
    InlineConvOps.atomicConvTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
    InlineBeConvOps.atomicBeConvTbl_OKT 0 Empty w B hw ⊕ᵀ
    InlineKeySerOps.atomicKeySerTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
    InlineKeyDeserOps.atomicKeyDeserTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
    InlineSplitWhisperOps.atomicSplitWhisperTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
    InlinePlainOps.atomicPlainTbl_OKT 0 Empty w B (by omega) ⊕ᵀ
    InlineWrapWhisper.atomicWrapWhisperTbl_OKT 0 Empty w B (by omega)) ⊕ᵀ
    mfTblX_right_OKT 0 Empty w B hw)

theorem pqEMF_extOKOnT_opB (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc pqAtomicSig _) B (loopBase pqAtomicOps)) :
    ExtOKOnT (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  extOKOnT_mono_pred
    (extOKOnT_withInlineE_covers _ _ hLoop (pqMFTbl_OKT_aux w B hw))
    (pqMFOpB_covers w hw)

theorem pqAuthEMF_extOKOnT_opB (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc pqAtomicSig _) B (loopBase pqAtomicOps)) :
    ExtOKOnT (fun o => pqAuthMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  extOKOnT_mono_pred
    (extOKOnT_withInlineE_covers _ _ hLoop
      (pqMFTbl_OKT_aux w B hw ⊕ᵀ
        InlineSpqrAssemble.atomicSpqrAssembleTbl_OKT 0 Empty w B hw ⊕ᵀ
        InlineSpqrPreamble.atomicSpqrPreambleTbl_OKT 0 Empty w B hw ⊕ᵀ
        InlineWrapPreKey.atomicWrapPreKeyTbl_OKT 0 Empty w B hw ⊕ᵀ
        InlineWireInner.atomicWireInnerTbl_OKT 0 Empty w B hw ⊕ᵀ
        InlineParsePreKey.atomicParsePreKeyTbl_OKT 0 Empty w B hw))
    (pqAuthMFOpB_covers w hw)

end Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables
