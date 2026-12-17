/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets  -- proof-setup: allow-public-import Fig8BaseQCCaps, fig8AnsCap, fig8DFAnsCap appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import f8SessQueryCodeAll_opCap, dfSessQueryCodeAll_opCap, sessOpAnsCap appear in exported theorems
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst

/-!
# Query-code caps for the all-tag sim query codes (`Session/SimQCCaps`)

**Not trusted.** Proves `Fig8BaseQCCaps` (`QueryW (2^192)`, `QueryL 4225` on the
`sessSmallTag`-clamped code, `QueryR 32`) for `f8SessQueryCodeAll_opCap` and
`dfSessQueryCodeAll_opCap` via a shared generic all-tag helper.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (SMTagDF Sig Ty atomicSig fig8SmIface fig8SmIfaceDF)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC dfSessQueryCode fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode
  dfSessQueryCode_queryL dfSessQueryCode_queryW primW_codeQueryN sLayPtDesLen_eq
  sLayPtPlainLen sessSmallTag sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8FB fig8HB fig8TS
  fig8_hWidth)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8SessQueryCode_tight
  f8SessQueryCode_tight_queryL f8SessQueryCode_tight_queryW mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI blobBodyK blobLenK
  kFlatSer kserBase kserBool kserListGen kserListInner kserListOuter kserNat kserOpt
  kserPrefixed kserProd kserSum kserUnit listBodyK listBodyK_length listCodeK
  mkSessPrimTagCodePt mkSessQueryCodeAll natBodyK natBodyK_length navCodeK navStepK preK
  putBitK putBitK_length rdBitK spqrChainAddEpochDomSer spqrChainKSer spqrDirKSer
  spqrEpochLinkKSer tailK wrBlobK wrConstK wrConstK_length wrConstSeqK wrNatK zeroArmK)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCodeAll_opCap_queryR
  f8SessQueryCodeAll_opCap_queryR outerDFDelta outerDFTD outerDFTS outerDF_hWidth outerFB
  outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalQC_tight dfSessQueryCodeAll_opCap
  f8ChalQC_tight35 f8SessQueryCodeAll_opCap mkSessQueryCodeAll_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap sessOpOfBaseTag)

namespace Computational.Proofs.WordRAM.Session.SimQCCaps

/-! ## §1. `SmallP` & length bounds for `spqrChainAddEpochDomSer` -/

private def KSP {S : Sig} {lvl w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (N : ℕ)
    (A : KSerI lvl w enc lenR t π) : Prop :=
  ∀ o, o + A.len ≤ N → SmallP N (A.code o)

section KSerBounds

variable {S : Sig} {w N : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private theorem sp_putBitK (hw : w ≤ N) (h1 : 1 ≤ N) {o : ℕ} (ho : o + 19 ≤ N) :
    SmallP N (putBitK w lenR o) := by
  simp [putBitK, preK, zeroArmK, tailK, iteC, SmallP, SmallF]; omega

private theorem sp_wrConstK (hw : w ≤ N) (h1 : 1 ≤ N) (b : Bool) {o : ℕ} (ho : o + 20 ≤ N) :
    SmallP N (wrConstK w lenR b o) :=
  ⟨by simp only [SmallF]; split <;> omega, sp_putBitK hw h1 (by omega)⟩

private theorem sp_wrConstSeqK (hw : w ≤ N) (h1 : 1 ≤ N) :
    ∀ (bs : List Bool) (o : ℕ), o + 20 * bs.length ≤ N → SmallP N (wrConstSeqK w lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho; simp only [wrConstSeqK, smallP_append]
      exact ⟨sp_wrConstK hw h1 b (by omega), sp_wrConstSeqK hw h1 bs (o + 20) (by omega)⟩

private theorem sp_navCodeK (h1 : 1 ≤ N) (π : List Bool) : SmallP N (navCodeK π) := by
  refine ⟨trivial, ?_⟩
  induction π with
  | nil => trivial
  | cons b π ih =>
      rw [List.flatMap_cons, smallP_append]
      exact ⟨by cases b <;> simp [navStepK, SmallP, SmallF, h1], ih⟩

private theorem sp_wrNatK (hw : w ≤ N) (h1 : 1 ≤ N) {o : ℕ} (ho : o + 86 ≤ N) :
    SmallP N (wrNatK w lenR o) := by
  unfold wrNatK; refine ⟨by simp [SmallF], ?_⟩; simp only [smallP_append]
  refine ⟨?_, sp_wrConstK hw h1 false (by omega), sp_wrConstK hw h1 false (by omega)⟩
  refine sp_loopC (lB := 43) (natBodyK_length w lenR _) (by omega) ?_
  simp only [natBodyK, smallP_append]
  exact ⟨sp_wrConstK hw h1 true (by omega), by simp [SmallP, SmallF, h1],
    sp_putBitK hw h1 (by omega), by simp [SmallP, SmallF, h1]⟩

private theorem sp_wrBlobK (hw : w ≤ N) (h1 : 1 ≤ N) {o : ℕ} (ho : o + 40 ≤ N) :
    SmallP N (wrBlobK w lenR o) := by
  unfold wrBlobK; simp only [smallP_append]
  refine ⟨⟨by simp [SmallP, SmallF, h1], by simp [blobLenK, SmallP, SmallF, h1]⟩, ?_⟩
  refine sp_loopC (lB := 32) (by simp [blobBodyK, rdBitK, blobLenK, putBitK_length]) (by omega) ?_
  simp only [blobBodyK, smallP_append]
  exact ⟨by simp [rdBitK, SmallP, SmallF]; omega, sp_putBitK hw h1 (by omega),
    by simp [blobLenK, SmallP, SmallF, h1]⟩

private theorem ksp_prod {lvl : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSP N A) (hB : KSP N B) : KSP N (kserProd h13 A B) := fun o ho => by
  change o + (A.len + B.len) ≤ N at ho
  exact smallP_append.2 ⟨hA o (by omega), hB _ (by omega)⟩

private theorem ksp_opt {lvl : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (hw : w ≤ N) (h1 : 1 ≤ N) {A : KSerI lvl w enc lenR t (π ++ [false])} (hA : KSP N A) :
    KSP N (kserOpt h13 A) := fun o ho => by
  change o + ((navCodeK π).length + (1 + ((20 + A.len) + 2 + 20))) ≤ N at ho
  refine smallP_append.2 ⟨sp_navCodeK h1 π, Nat.zero_le _,
    sp_iteC (lE := 20 + A.len) (lT := 20) (by simp [wrConstK_length, A.code_length])
      (wrConstK_length _ _ _ _) (by omega)
      (smallP_append.2 ⟨sp_wrConstK hw h1 true (by omega), hA _ (by omega)⟩)
      (sp_wrConstK hw h1 false (by omega))⟩

private theorem ksp_listCode {lvlIn : ℕ} {t : Ty S} (hw : w ≤ N) (h1 : 1 ≤ N)
    (sR sRem : Fin numRegs) {E : KSerI lvlIn w enc lenR t [false]} (hE : KSP N E)
    (π : List Bool) (o : ℕ) (ho : o + ((navCodeK π).length + E.len + 54) ≤ N) :
    SmallP N (listCodeK w lenR sR sRem E π o) := by
  unfold listCodeK; dsimp only; simp only [smallP_append]
  refine ⟨sp_navCodeK h1 π, by simp [SmallP, SmallF, h1], ?_,
    sp_wrConstK hw h1 false (by omega), by simp [SmallP, SmallF]⟩
  refine sp_loopC (lB := E.len + 25) (listBodyK_length w lenR sRem E _) (by omega) ?_
  simp only [listBodyK, smallP_append]
  exact ⟨sp_wrConstK hw h1 true (by omega), hE _ (by omega), by simp [SmallP, SmallF, h1]⟩

private theorem ksp_kFlatSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) :
    ∀ (t : Ty S) (h : _) (π : List Bool), KSP N (kFlatSer (w := w) (enc := enc) h13 t h π)
  | .base b, _, π => fun o ho => by
      change o + ((navCodeK π).length + 41) ≤ N at ho
      exact smallP_append.2 ⟨sp_navCodeK h1 π, trivial, sp_wrBlobK hw h1 (by omega)⟩
  | .unit, _, _ => fun _ _ => trivial
  | .bool, _, π => fun o ho => by
      change o + ((navCodeK π).length + 20) ≤ N at ho
      exact smallP_append.2 ⟨sp_navCodeK h1 π, trivial, sp_putBitK hw h1 (by omega)⟩
  | .nat, _, π => fun o ho => by
      change o + ((navCodeK π).length + 87) ≤ N at ho
      exact smallP_append.2 ⟨sp_navCodeK h1 π, trivial, sp_wrNatK hw h1 (by omega)⟩
  | .opt t, h, π => ksp_opt h13 hw h1 (ksp_kFlatSer h13 hw h1 t h _)
  | .prod t u, h, π =>
      ksp_prod h13 (ksp_kFlatSer h13 hw h1 t (Bool.and_eq_true_iff.1 h).1 _)
        (ksp_kFlatSer h13 hw h1 u (Bool.and_eq_true_iff.1 h).2 _)
  | .sum t u, h, π => fun o ho => by
      let A := kFlatSer (w := w) (enc := enc) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true])
      let B := kFlatSer (w := w) (enc := enc) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true])
      have hA : KSP N A := ksp_kFlatSer h13 hw h1 t (Bool.and_eq_true_iff.1 h).1 _
      have hB : KSP N B := ksp_kFlatSer h13 hw h1 u (Bool.and_eq_true_iff.1 h).2 _
      change o + ((navCodeK π).length + (2 + ((20 + B.len) + 2 + (20 + A.len)))) ≤ N at ho
      refine smallP_append.2 ⟨sp_navCodeK h1 π, smallP_append.2 ⟨by simp [SmallP, SmallF], ?_⟩⟩
      exact sp_iteC (lE := 20 + B.len) (lT := 20 + A.len)
        (by simp only [List.length_append, wrConstK_length]; exact congrArg (20 + ·) (B.code_length _))
        (by simp only [List.length_append, wrConstK_length]; exact congrArg (20 + ·) (A.code_length _))
        (by omega)
        (smallP_append.2 ⟨sp_wrConstK hw h1 true (by omega), hB _ (by omega)⟩)
        (smallP_append.2 ⟨sp_wrConstK hw h1 false (by omega), hA _ (by omega)⟩)
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

end KSerBounds

section Chain

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : ℕ} {lenR : Fin numRegs}

private theorem sp_spqrChainAddEpochDomSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N)
    (pre : List Bool) (o : ℕ)
    (ho : o + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).len ≤ N) :
    SmallP N ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).code o) := by
  have hF := fun t h π => ksp_kFlatSer (w := w) (enc := aEnc ℓ Pt) (lenR := lenR) h13 hw h1 t h π
  have hDir : ∀ π, KSP N (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := fun _ =>
    ksp_prod h13 (hF _ _ _) (ksp_prod h13 (hF _ _ _)
      (ksp_prod h13 (fun o' ho' => ksp_listCode hw h1 _ _ (hF _ _ _) _ o' ho') (hF _ _ _)))
  have hLink : ∀ π, KSP N (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := fun _ =>
    ksp_prod h13 (ksp_opt h13 hw h1 (hDir _)) (ksp_opt h13 hw h1 (hDir _))
  have hChain : ∀ π, KSP N (spqrChainKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := fun _ =>
    ksp_prod h13 (hF _ _ _) (ksp_prod h13 (hF _ _ _)
      (ksp_prod h13 (fun o' ho' => ksp_listCode hw h1 _ _ (hLink _) _ o' ho') (hF _ _ _)))
  unfold spqrChainAddEpochDomSer at ho ⊢
  change o + ((20 * _ + _) + 3) ≤ N at ho
  exact smallP_append.2 ⟨smallP_append.2 ⟨sp_wrConstSeqK hw h1 _ o (by omega),
    ksp_prod (π := []) h13 (hChain [false]) (hF _ _ [true]) _ (by
      change o + 20 * _ + _ ≤ N; omega)⟩, by simp [SmallP, SmallF, h1, hw]⟩

private theorem spqrChainAddEpochDomSer_len (h13 : 13 ≤ lenR.val) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false]).len ≤ 1800 := by
  have ht : (Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits
      (.spqr .spqrChainAddEpoch)).length ≤ 24 := by decide +kernel
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    spqrEpochLinkKSer, spqrDirKSer, kserOpt, KSerI.liftLvl, kserListOuter, kserListInner,
    kserListGen, kFlatSer, kserBase, List.length_append]
  simp [navCodeK, navStepK]; omega

end Chain

/-! ## §2. Shared All-Tag `Fig8BaseQCCaps` Combinator & `#51`/`#52` Instances -/

private theorem primW_mkSessPrimTagCodePt {ℓ w N cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcap : cap ≤ N) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hS0 : ∀ o, o + S0.len ≤ N → SmallP N (S0.code o))
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    let e := mkSessPrimTagCodePt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod
    PrimW N e.1 e.2.1 e.2.2.1 :=
  primW_codeQueryN
    (fun o ho => ⟨nwSerCode_length _ regX o,
      sp_nwSerCode _ regX o (by omega) hwN ho (hS0 (o + 5) (by omega))⟩)
    (fun _ ho => sp_pqLenGuardBlk hcap ho)
    (fun o ho => ⟨sLayPtDesCode_length w hw0 _ hcod o,
      sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hcod o ho⟩)

private theorem chain_primW_and_len {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    {capOp : SessOp → ℕ} (hcap : capOp (.spqr .spqrChainAddEpoch) ≤ N)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (h) :
    let qc := mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC
    PrimW N (qc.gQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩))
      (qc.lQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩))
      (qc.rQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) ∧
    qc.lQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) + 6 ≤ 4225 := by
  have hlen := spqrChainAddEpochDomSer_len (ℓ := ℓ) (Pt := Pt) (w := w) regQ_ge13
  have hcod : sLayPtPlainLen (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch) ≤ 1300 := by
    dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
      ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
      ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
      ReductionDsl.BV256, sLayPtPlainLen, aSortDesLen]; omega
  dsimp only [mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll]
  split_ifs with ho
  · exact absurd ho (by decide)
  · refine ⟨primW_mkSessPrimTagCodePt hw0 hwN h512 hPtN hℓN hcap hI _
      (fun o' ho' => sp_spqrChainAddEpochDomSer regQ_ge13 hwN (by omega) [false] o' ho') _, ?_⟩
    dsimp only [mkSessPrimTagCodePt]; rw [sLayPtDesLen_eq]
    have hcod' : sLayPtPlainLen
        ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT
          decT lam I).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) ≤ 1300 := hcod
    omega

private theorem sessOpAnsCap_le_192 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (o : SessOp) :
    sessOpAnsCap ℓ o ≤ 2 ^ 192 := by
  have h1 := sessOpAnsCap_le_primCap ℓ o
  have h2 : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
  omega

private theorem qcAll_caps_of_other {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I)
    (hR : QueryR 32 (reSampQC
      (Computational.Proofs.WordRAM.Session.Fig8Compile.sessReSampFn
        ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
      (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC)))
    (hOther : ∀ g, (∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩) →
      let qc := mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) chalQC
      PrimW (2 ^ 192) (qc.gQ g) (qc.lQ g) (qc.rQ g) ∧
      (clampQueryCode sessSmallTag qc).lQ g + 6 ≤ 4225) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hCh := fun h => chain_primW_and_len (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (capOp := sessOpAnsCap ℓ) hw0 hwN h512 hPtN hℓN
    (sessOpAnsCap_le_192 hℓ _) hI chalQC h
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, hR⟩
  · by_cases hg : ∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩
    · rcases hg with ⟨h, rfl⟩; exact (hCh h).1
    · exact (hOther g (fun h heq => hg ⟨h, heq⟩)).1
  · by_cases hg : ∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩
    · rcases hg with ⟨h, rfl⟩; exact (hCh h).2
    · exact (hOther g (fun h heq => hg ⟨h, heq⟩)).2

private theorem nonChain_fields_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ) (chalQC₁ chalQC₂ : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hNe : ∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩)
    (hChal : ∀ g₀, g = .inr (.inr g₀) →
      chalQC₁.gQ g₀ = chalQC₂.gQ g₀ ∧ chalQC₁.lQ g₀ = chalQC₂.lQ g₀ ∧
      chalQC₁.rQ g₀ = chalQC₂.rQ g₀)
    (cap : ℕ) (hCap : match sessOpOfBaseTag g with | some o => capOp o = cap | none => True) :
    let q₁ := mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC₁
    let q₂ := mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC₂
    q₁.gQ g = q₂.gQ g ∧ q₁.lQ g = q₂.lQ g ∧ q₁.rQ g = q₂.rQ g := by
  rcases g with (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
  · exact nomatch hh
  · dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩
  · cases o <;> (dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩)
  · cases o <;> (dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩)
  · dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩
  · cases o <;> (dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩)
  · cases o with
    | spqrChainAddEpoch => exact absurd rfl (hNe hh)
    | _ => dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hh
    · exact nomatch hh
    · exact nomatch hh
    · exact nomatch hh
    · exact nomatch hh
    · dsimp only [sessOpOfBaseTag] at hCap; subst hCap; exact ⟨rfl, rfl, rfl⟩
  · exact hChal g₀ rfl

theorem qcSimF8_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  have hf8Ans : ∀ g₀, fig8AnsCap ℓ q n g₀ ≤ 2 ^ 192 := by
    have htot := (Nat.lt_of_lt_of_le (fig8_hWidth hWin hℓ hW)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2)).le
    have hQM : sessQueryMaxF8 ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q :=
      ((Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q := by
      dsimp only [fig8TS, fig8StepTS]
      have hk : 0 < 2 * (9 * w + 160) := Nat.mul_pos (by decide) (Nat.add_pos_right _ (by decide))
      exact (Nat.le_mul_of_pos_left _ hk).trans
        ((Nat.le_add_left _ (192 * n)).trans
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
    have hB : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
      (Nat.add_le_add hQM hTS).trans htot
    intro g₀; refine le_trans ?_ hB
    clear hW htot hQM hTS hB
    cases g₀ <;> dsimp only [fig8AnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  refine qcAll_caps_of_other hWin hℓ hPt (fig8SmWireBij ℓ Pt) _
    (f8SessQueryCodeAll_opCap_queryR hw0 (by decide : 32 ≤ 32) _ _) fun g hNe => ?_
  let cap := match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcap : cap ≤ 2 ^ 192 := by
    dsimp only [cap]; cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hEq :
      let q₁ := mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) w hw0 (sessOpAnsCap ℓ)
        (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat)
      let q₂ := f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 cap (fig8AnsCap ℓ q n) fig8CapNat
      q₁.gQ g = q₂.gQ g ∧ q₁.lQ g = q₂.lQ g ∧ q₁.rQ g = q₂.rQ g := by
    have h1 := nonChain_fields_eq hw0 (fig8SmWireBij ℓ Pt) (sessOpAnsCap ℓ)
      (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat)
      (Fig8TightCodecs.f8ChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat)
      g hNe (fun g₀ _ => by cases g₀ <;> exact ⟨rfl, rfl, rfl⟩) cap
      (by dsimp only [cap]; cases sessOpOfBaseTag g <;> trivial)
    exact h1
  obtain ⟨hg, hl, hr⟩ := hEq
  refine ⟨?_, ?_⟩
  · have hB := (f8SessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 (hPt.trans h512) (by omega) hcap hf8Ans hf8Cap).primW g
    dsimp only [reSampQC] at hB; rw [hg, hl, hr]; exact hB
  · have hB := (f8SessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (capPrim := cap) (capTag := fig8AnsCap ℓ q n) (capNat := fig8CapNat) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hB ⊢; rw [hl]; exact hB

private theorem dfDl_le (ℓ n q : ℕ) :
    4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
  dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega

theorem qcSimDF_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  have hdfAns : ∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192 := by
    have htot := (Nat.lt_of_lt_of_le (outerDF_hWidth (qep := qep) hWin hℓ hW)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2)).le
    have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by
      unfold Hmax at htot; omega
    have hB : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 := by
      have h1 : sessQueryMaxF8 ℓ n ≤ outerHB ℓ n := by
        dsimp only [outerHB, outerFB]
        exact (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
      exact (Nat.add_le_add h1 (dfDl_le ℓ n q)).trans hHD
    intro g₀; refine le_trans ?_ hB
    clear hW htot hD hHD hB
    cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  refine qcAll_caps_of_other hWin hℓ hPt (fig8SmDFWireBij ℓ Pt) _
    (dfSessQueryCodeAll_opCap_queryR hw0 (by decide : 32 ≤ 32) _ _) fun g hNe => ?_
  let cap := match g with
    | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀
    | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcap : cap ≤ 2 ^ 192 := by
    rcases g with g₁ | (g₂ | g₀)
    · dsimp only [cap]; cases sessOpOfBaseTag (.inl g₁) with
      | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
    · dsimp only [cap]; cases sessOpOfBaseTag (.inr (.inl g₂)) with
      | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
    · exact hdfAns g₀
  have hChal : ∀ g₀ : SMTagDF,
      (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat).gQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n g₀) fig8CapNat).gQ g₀ ∧
      (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat).lQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n g₀) fig8CapNat).lQ g₀ ∧
      (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n g₀) fig8CapNat).rQ g₀ :=
    fun g₀ => by cases g₀ <;> exact ⟨rfl, rfl, rfl⟩
  have hEq :
      let q₁ := mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) w hw0 (sessOpAnsCap ℓ)
        (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat)
      let q₂ := dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 cap fig8CapNat
      q₁.gQ g = q₂.gQ g ∧ q₁.lQ g = q₂.lQ g ∧ q₁.rQ g = q₂.rQ g := by
    dsimp only [dfSessQueryCode]
    exact nonChain_fields_eq hw0 (fig8SmDFWireBij ℓ Pt) (sessOpAnsCap ℓ)
      (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 cap fig8CapNat) g hNe
      (fun g₀ hg => by subst hg; exact hChal g₀) cap
      (by rcases g with g₁ | (g₂ | g₀)
          · dsimp only [cap]; cases sessOpOfBaseTag (.inl g₁) <;> trivial
          · dsimp only [cap]; cases sessOpOfBaseTag (.inr (.inl g₂)) <;> trivial
          · trivial)
  obtain ⟨hg, hl, hr⟩ := hEq
  refine ⟨?_, ?_⟩
  · have hB := (dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 (hPt.trans h512) (by omega) hcap hf8Cap).primW g
    dsimp only [reSampQC] at hB ⊢; rw [hg, hl, hr]; exact hB
  · have hB := (dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := cap) (capNat := fig8CapNat)
      hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hB ⊢; rw [hl]; exact hB

end Computational.Proofs.WordRAM.Session.SimQCCaps
