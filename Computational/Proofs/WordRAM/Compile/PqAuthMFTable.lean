/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineParsePreKey  -- proof-setup: allow-public-import

/-! # Macro-free PQXDH + Auth expression table (`PqAuthMFTable`, L5) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqAuthMFTable

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (AtomicPureOp pqAtomicOps pqAtomicSig)
open ExprCompile (ExtCode)
open ExprCompileOn (ExtOKOn)
open InlineOps (InlineTbl)
open InlineBlobEq (inlineE inlineE_extOKOn)
open InlineTblBnd (TblBnd withInlineE_extR
  withInlineE_extWOp withInlineE_opTableOKSize_covers)
open CodeSizeDepth (ExtWOp)
open CodeSizeReq (ExtR)
open DynSites (OpTableOKSize)
open LoopBaseW (loopBase_extWOp)
open MacroWord.Ser (sEnc)
open PqDynSites (pqSz)
open InlineSpqrAssemble (atomicSpqrAssembleTbl
  atomicSpqrAssembleTbl_OK atomicSpqrAssembleTbl_bnd atomicSpqrAssembleTbl_covers_spqrAssembleMsg)
open InlineSpqrPreamble (atomicSpqrPreambleTbl
  atomicSpqrPreambleTbl_OK atomicSpqrPreambleTbl_bnd0 atomicSpqrPreambleTbl_covers_spqrParsePreamble)
open InlineWrapPreKey (atomicWrapPreKeyTbl
  atomicWrapPreKeyTbl_OK atomicWrapPreKeyTbl_bnd atomicWrapPreKeyTbl_covers_wrapPreKeyWire)
open InlineWireInner (atomicWireInnerTbl
  atomicWireInnerTbl_OK atomicWireInnerTbl_bnd atomicWireInnerTbl_covers_wireInnerBytes)
open InlineParsePreKey (atomicParsePreKeyTbl
  atomicParsePreKeyTbl_OK atomicParsePreKeyTbl_bnd atomicParsePreKeyTbl_covers_parsePreKeyWire)
open CompMFTable (tblBnd_mono_isSome orElse_covers_iff)
open PqMFTable (loopBase_extR pqMFOpB pqMFOpB_covers
  pqMFTbl pqMFTbl_OK pqMFTbl_bnd_K pqMFTbl_bnd_1954)

/-- The 5 `Auth` inline operator tables omitted from `pqMFTbl`. -/
@[expose] def pqAuthExtraTbl (w : Nat) : InlineTbl pqAtomicOps :=
  (atomicSpqrAssembleTbl 0 Empty w).orElse ((atomicSpqrPreambleTbl 0 Empty w).orElse
    ((atomicWrapPreKeyTbl 0 Empty w).orElse
      ((atomicWireInnerTbl 0 Empty w).orElse (atomicParsePreKeyTbl 0 Empty w))))

/-- Combined PQXDH + Auth inline table (`pqMFTbl`, then `pqAuthExtraTbl`). -/
@[expose] def pqAuthMFTbl (w : Nat) : InlineTbl pqAtomicOps := (pqMFTbl w).orElse (pqAuthExtraTbl w)

/-- Macro-free PQXDH + Auth expression code. -/
@[expose] def pqAuthEMF (w : Nat) : ExtCode pqAtomicOps := inlineE (pqAuthMFTbl w)

/-- Recognizer for the 5 extra `Auth` pure operators. -/
@[expose] def pqAuthExtraOpB : AtomicPureOp → Bool
  | .spqrAssembleMsg | .spqrParsePreamble | .wrapPreKeyWire | .wireInnerBytes | .parsePreKeyWire => true
  | _ => false

/-- Ops covered by `pqAuthMFTbl` (`pqMFOpB` plus the 5 `Auth` operators). -/
@[expose] def pqAuthMFOpB (o : AtomicPureOp) : Bool := pqMFOpB o || pqAuthExtraOpB o

theorem pqAuthMFOpB_of_pqMFOpB {o : AtomicPureOp} (h : pqMFOpB o = true) :
    pqAuthMFOpB o = true := by simp [pqAuthMFOpB, h]

/-- `pqAuthMFOpB` is sound for `pqAuthMFTbl` at every `64 ≤ w`. -/
theorem pqAuthMFOpB_covers (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (h : pqAuthMFOpB o = true) :
    (pqAuthMFTbl w).Covers o := by
  simp only [pqAuthMFOpB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact InlineTbl.orElse_covers (Or.inl (pqMFOpB_covers w hw o h))
  · refine InlineTbl.orElse_covers (Or.inr ?_)
    simp only [pqAuthExtraTbl, orElse_covers_iff]
    cases o <;> simp only [pqAuthExtraOpB, Bool.false_eq_true] at h
    all_goals simp only [atomicSpqrAssembleTbl_covers_spqrAssembleMsg,
      atomicSpqrPreambleTbl_covers_spqrParsePreamble, atomicWrapPreKeyTbl_covers_wrapPreKeyWire,
      atomicWireInnerTbl_covers_wireInnerBytes, atomicParsePreKeyTbl_covers_parsePreKeyWire,
      true_or, or_true]

/-- Macro-free correctness on `pqAuthMFOpB` under any `M : RAMMacros`. -/
theorem pqAuthEMF_extOKOn_opB (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => pqAuthMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  have hOK := InlineTbl.orElse_OK (pqMFTbl_OK w B hw)
    (InlineTbl.orElse_OK (atomicSpqrAssembleTbl_OK 0 Empty w B hw)
      (InlineTbl.orElse_OK (atomicSpqrPreambleTbl_OK 0 Empty w B hw)
        (InlineTbl.orElse_OK (atomicWrapPreKeyTbl_OK 0 Empty w B hw)
          (InlineTbl.orElse_OK (atomicWireInnerTbl_OK 0 Empty w B hw)
            (atomicParsePreKeyTbl_OK 0 Empty w B hw)))))
  have h := inlineE_extOKOn (pqAuthMFTbl w) hB hOK
  { h with op_ok := fun o a ga la ra Xa hP ha => h.op_ok o a ga la ra Xa (pqAuthMFOpB_covers w hw o hP) ha }

/-- Static bounds of the 5 extra `Auth` tables (`≤ 1000` wide bits, length `+1060`). -/
theorem pqAuthExtraTbl_bnd_1000 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqAuthExtraTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 1060 N
      (fun _ => 1000) :=
  TblBnd.orElse
    ((atomicSpqrAssembleTbl_bnd 0 Empty w hw hN hwN (pqSz w)).mono
      (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by decide))
    (TblBnd.orElse
      ((atomicSpqrPreambleTbl_bnd0 0 Empty w hN hwN (pqSz w) (fun _ => le_rfl)).mono
        (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.zero_le _))
      (TblBnd.orElse
        (tblBnd_mono_isSome
          (atomicWrapPreKeyTbl_bnd 0 Empty w hw hN hwN (pqSz w)
            (fun o _ h => by cases o <;> first | exact le_rfl | simp [atomicWrapPreKeyTbl] at h))
          (fun _ _ => le_rfl) le_rfl le_rfl
          (fun o hs => by cases o <;> first | decide | simp [atomicWrapPreKeyTbl] at hs))
        (TblBnd.orElse
          ((atomicWireInnerTbl_bnd 0 Empty w hN hwN (pqSz w) (fun _ => le_rfl)).mono
            (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => by decide))
          ((atomicParsePreKeyTbl_bnd 0 Empty w hN hwN (pqSz w) (fun _ => le_rfl)).mono
            (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => le_rfl)))))

private theorem pqAuthMFTbl_bnd_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqAuthMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 1060 N
      (fun o => 1954 + 2 * pqAtomicOps.cost o) :=
  TblBnd.orElse
    ((pqMFTbl_bnd_K w hw hN hwN).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => le_rfl))
    ((pqAuthExtraTbl_bnd_1000 w hw hN hwN).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => by omega))

/-- Op time of `pqAuthEMF` on `(pqAuthMFTbl w).Covers`: `(1377, 1377, pqSz w)`. -/
theorem pqAuthEMF_opTableOKSize (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (pqAuthEMF w).opX (pqAuthMFTbl w).Covers 1377 1377 (pqSz w) :=
  withInlineE_opTableOKSize_covers _ _ (pqAuthMFTbl_bnd_K w hw (N := w) (by omega) le_rfl)

/-- Op time of `pqAuthEMF` on `pqAuthMFOpB`: `(1377, 1377, pqSz w)`. -/
theorem pqAuthEMF_opTableOKSize_opB (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (pqAuthEMF w).opX (fun o => pqAuthMFOpB o = true) 1377 1377 (pqSz w) :=
  fun o ho x => pqAuthEMF_opTableOKSize w hw o (pqAuthMFOpB_covers w hw o ho) x

/-- Register window of `pqAuthEMF` (`ExtR 7`). -/
theorem pqAuthEMF_extR (w : Nat) (hw : 64 ≤ w) : ExtR 7 (pqAuthEMF w) :=
  withInlineE_extR _ _ loopBase_extR (pqAuthMFTbl_bnd_K w hw (N := w) (by omega) le_rfl) le_rfl

/-- Constant `1954` wide-bit bound of `pqAuthEMF` (`64 ≤ w ≤ 192`). -/
theorem pqAuthEMF_extWOp_1954 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) : ExtWOp N (fun _ => 1954) (pqAuthEMF w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp pqAtomicOps hN _)
    (TblBnd.orElse
      ((pqMFTbl_bnd_1954 w hw hw192 hN hwN).mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => le_rfl))
      ((pqAuthExtraTbl_bnd_1000 w hw hN hwN).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => by decide)))
    (fun _ => le_rfl)

end Computational.Proofs.WordRAM.Compile.PqAuthMFTable
