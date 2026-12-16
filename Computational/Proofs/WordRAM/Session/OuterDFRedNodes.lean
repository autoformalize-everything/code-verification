/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerFB, outerHB, outerDst, outerPrimCap, and *_opCap_queryR appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaPrngAnsCap, and *_opCap QueryCodes appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedNodesCka  -- proof-setup: allow-public-import fig8SrcNodes and SrcNodesLe appear in exported signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import sessionCostedReductionsBounded and v1SessionRedsHaltedClamped appear in exported signatures

/-!
# Structural `hLay` for the lifted `OuterDF` families (`Session/OuterDFRedNodes`)

**Not trusted.** Provides `outerHLay_of_nodes`, `outerHLay_of_srcNodes`, `*_opCap_queryR`,
per-family `*_srcNodes_of_bounds` / `*_hLay_of_bounds` / `v1Clamped_*_hLay`, and session-level
`sessSpqr_compReq_le_nodes_of_req` / `OuterSessHLayAt` at the concrete `outerDFParams` frame.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes SessionCostedReductions sessionCostedReductionsBounded
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow wordsFor)
open ReductionDsl (CostedReduction FSAEADTag GameCodec Iface Ty atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig ckaTargetIface fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFRedNodes

open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd loopBase_extR')
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE
  withInlineE_opReq_none withInlineE_opReq_some)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessBaseExtCodeC_extRC sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes fig8SrcNodes_fits32
  compNodes_phases_le_fig8SrcNodes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8RedNodesCka (SrcNodesLe)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsSessQueryCode_tight_queryR)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCode_opCap_queryR outerDst
  outerFB outerHB)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfSessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeOfChal_opCap_queryR
  prngSessQueryCode_opCap sessOpAnsCap sessOpOfBaseTag)

/-! ## §1. Generic `hLay` from lifted node bounds -/

/-- **Generic `OuterDF` `hLay`** at `outerFB` / `outerHB` / `outerDst`: lifted phases with
`compNodes ≤ N` and a `QueryR C_R` query code with `C_R * N + 4 ≤ 2 ^ 36`. -/
theorem outerHLay_of_nodes {ℓ w n C_R N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hC : 7 ≤ C_R) (hN : C_R * N + 4 ≤ 2 ^ 36)
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hNodes :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init ≤ N ∧ compNodes R_re.handle ≤ N ∧ compNodes R_re.finish ≤ N) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  intro hw0 f E_sess EC_re R_re
  have hI' := (sess_compReq_le_nodes hWin.1 hC qc hqc R_re.init).trans (Nat.mul_le_mul_left C_R hNodes.1)
  have hH' := (sess_compReq_le_nodes hWin.1 hC qc hqc R_re.handle).trans (Nat.mul_le_mul_left C_R hNodes.2.1)
  have hF' := (sess_compReq_le_nodes hWin.1 hC qc hqc R_re.finish).trans (Nat.mul_le_mul_left C_R hNodes.2.2)
  have h36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ?_⟩ <;>
    simp only [f, E_sess, EC_re, outerFB, outerHB, outerDst] <;> omega

/-! ## §2. `QueryR 32` for the lifted `outerDFParams` query codes -/

section OpCapQueryR

variable {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {capOp : SessionPrim.SessOp → ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `QueryR C_R` (`3 ≤ C_R`) for `ckaSessQueryCode_opCap`. -/
theorem ckaOpCap_queryR {capChal : ℕ} [Inhabited Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R) : QueryR C_R
    (reSampQC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 hC _ _ fun _ => hC

/-- `QueryR C_R` (`3 ≤ C_R`) for `prngSessQueryCode_opCap`. -/
theorem prngOpCap_queryR {capChal : ℕ} (hw0 : 0 < w) (hC : 3 ≤ C_R) : QueryR C_R (reSampQC
    (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
    (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 hC _ _ fun _ => hC

/-- `QueryR C_R` (`3 ≤ C_R`) for `fsSessQueryCode_opCap`. -/
theorem fsOpCap_queryR {capNat : ℕ} (hw0 : 0 < w) (hC : 3 ≤ C_R) {capTag : FSAEADTag → ℕ} :
    QueryR C_R (reSampQC
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat)) where
  req_le g :=
    (fsSessQueryCode_tight_queryR (capPrim := match sessOpOfBaseTag g with | some o => capOp o | none => 0)
      (capTag := capTag) (capNat := capNat) hw0 hC).req_le g

end OpCapQueryR

/-! ## §3. Source node bounds from `sessionCostedReductionsBounded` (any bundle) -/

section OfBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
  (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
include hWin hW hB

theorem B_fs_srcNodes_of_bounds2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ)
    (hj : j < q) (stage la : Bool) : SrcNodesLe (R.B_fs stage la j (some (t - 2)) t) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW ((hB.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la)

theorem B_fs_srcNodes_of_bounds3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ)
    (hj : j < q) (stage la : Bool) : SrcNodesLe (R.B_fs stage la j (some (t - 3)) t) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW ((hB.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la)

theorem B_fs_u_srcNodes_of_bounds (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    SrcNodesLe (R.B_fs_u stage la j tL par t) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (((hB.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la)

end OfBounds

/-! ## §4. `v1SessionRedsHaltedClamped` `challSimDF` `hLay` -/

/-- `hLay` at the `outerDFParams` frame for `(v1SessionRedsHaltedClamped …).challSimDF`. -/
theorem v1Clamped_challSimDF_hLay {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) [Inhabited Pt] :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT
        (v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  have hSrc : SrcNodesLe
      (v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF fig8SrcNodes :=
    compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      (v1SessionRedsHaltedClamped_bounded ℓ C K idA idB Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.1
  obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := Fig8DFG Pt ℓ)
    (pos_of_ramWordWindow hWin) _
  exact outerHLay_of_nodes (n := n) (N := 32 * fig8SrcNodes) hWin (by decide) fig8SrcNodes_fits32 _
    (dfSessQueryCode_opCap_queryR (pos_of_ramWordWindow hWin) (by decide) _ _) _
    ⟨hI.trans (Nat.mul_le_mul_left 32 hSrc.1), hH.trans (Nat.mul_le_mul_left 32 hSrc.2.1),
      hF.trans (Nat.mul_le_mul_left 32 hSrc.2.2)⟩

/-! ## §7. Session-level (`sessSpqrExtCode`) `compReq` bound & generic `OuterSessHLayAt` -/

private theorem withInlineE_orElse' {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (t₁ t₂ : InlineTbl O) :
    withInlineE E (t₁.orElse t₂) = withInlineE (withInlineE E t₂) t₁ := by
  cases E; dsimp only [withInlineE, InlineTbl.orElse]; congr 1 <;> (funext o; cases t₁ o <;> rfl)

/-- Frame-window upper bound `compReq ≤ C_R * compNodes cm` for `sessSpqrExtCode` from the
minimal per-entry requirement `io.req ra ≤ ra + C_R` on `extraTbl` (`64 ≤ w`, `7 ≤ C_R`). -/
theorem sessSpqr_compReq_le_nodes_of_req {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hC : 7 ≤ C_R) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hReq : ∀ o (io : InlineOp (atomicPureOps ℓ Pt) o), extraTbl o = some io → ∀ ra, io.req ra ≤ ra + C_R)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : ReductionDsl.Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ C_R * compNodes cm := by
  have hBase := loopBase_extR' ℓ Pt
  have hExtra : ExtR C_R (withInlineE (loopBase (atomicPureOps ℓ Pt)) extraTbl) :=
    { findB := fun K ra rb => (hBase.findB K ra rb).trans (by omega)
      anyB := fun K ra rb => (hBase.anyB K ra rb).trans (by omega)
      mapB := fun K ra rb => (hBase.mapB K ra rb).trans (by omega)
      foldrB := fun K ra rb rc => (hBase.foldrB K ra rb rc).trans (by omega)
      op := fun o ra => by
        cases ho : extraTbl o with
        | some io => rw [withInlineE_opReq_some _ _ ho]; exact hReq o io ho ra
        | none => rw [withInlineE_opReq_none _ _ ho]; exact (hBase.op o ra).trans (by omega) }
  have hMF : ExtR C_R (withInlineE (loopBase (atomicPureOps ℓ Pt)) ((compMFTbl ℓ Pt w).orElse extraTbl)) := by
    rw [withInlineE_orElse']
    exact withInlineE_extR _ _ hExtra (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl) hC
  exact compReq_le_nodes _ _ (by omega)
    (sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR hMF))))
    (sessBaseExtCodeC_extRC (by omega) hC qc hqc) cm

end Computational.Proofs.WordRAM.Session.OuterDFRedNodes
