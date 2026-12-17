/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import dfTightChalWeight, sLayPtK, tagQuerySlope, and liftReC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap  -- proof-setup: allow-public-import smRTFitsTS, SOKD, sessGateHooks, and sessPhaseCodecCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerFB, outerHB, outerDst, outerDFXS, outerSessTD, outerSessTS, outerSessXI, outerSessXS, outerSessXF, f8SessQueryCodeAll_tight, and dfSessQueryCodeAll_tight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, fig8ChalAnsA_opCap, dfChalAnsA_opCap, f8SessQueryCodeAll_opCap, and dfSessQueryCodeAll_opCap appear in exported theorems
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# Shared `simFig8` / `simDeliverForge` Phase-Codec, `1600`-Factor `DynKit`, All-Tag `XQ`, & `OuterSimPkg` Bridge (`OuterDFSimBridge`)

**Not trusted.** Provides shared Word-RAM simulation infrastructure for `simFig8` (`SESS-ODF-1`)
and `simDeliverForge` (`SESS-ODF-2`):
1. Tight `66`-slope `SessG ℓ` phase deserializer (`leftTagTD65`, `smQTagLay_noList`,
   `smQT_phaseDesOK_tight`, `outerSessTD_covers`).
2. `1600`-factor `sessSpqrExtCode` kit (`sessSpqrExtCode_opTableOKSize_1600`,
   `sessSpqrExtCode_extR_split`, `sessSpqrDynKit1600`, `sessCw1600`, `liftSessReC`, `liftSessReE`,
   `liftSessReC_bind`, `sessSpqr_liftSessReC_compReq_le_size`, `liftSessReC_cost_le`).
3. All-32-tag `XQ + 6` bounds (`f8TightChalWeight`, `f8ChalQC_tight_XQ_le`, `sessAllQuerySlope`,
   `mkSessQueryCodeAll_opCap_prim_XQ_le`).
4. Shared `OuterSimPkg`, `OuterSimPkg.of_sessOK`, `simFig8_sessAdvSimHoles_of_pkg`, and
   `simDeliverForge_sessAdvSimHoles_of_pkg`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G SessG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMProgram
  RAMWidthOK RAMWordWindow ramQueryIOK ramTime ramTime0 ramTimeK wordsFor)
open ReductionDsl (Comp CostedReduction Expr Iface Ops SMTag Sig Ty atomicPureOps
  atomicSessionOps atomicSig e2eSessionCodec fig8SmIface fig8SmIfaceDF smQenc smQT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl PostLe TEmbed WireBij liftC
  liftC_cost_le postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (curveTbl grpTbl ptDecTbl ptEncTbl sessTbl
  sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compSz
  loopBase_extR')
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (withInlineE_extR
  withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax LayoutOK fits_mono regC regSt regT
  regX)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.Native.Des (TagW ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListTag)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth)
open Computational.Proofs.WordRAM.Native.Layout (TagLay TagOK tagPay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer_bits_inr
  fig8SmDom_tyFlat regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessBaseExtCodeC_extRC)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8Cod_adm_ne_cr
  sharedWF_f8_imp_fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams dropSamplePtC
  dropSamplePtC_cost isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl reSampEC
  sessBaseIface sessBaseWireBij sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampEC_sessBaseExtCodeC_eq reSampQC
  sessBaseExtCodeC sessPureOpSz sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles
  atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (layConst65_sLayPt_eq
  noListLay_sLayPt_eq ntag_cost_65 sLayPtC65 tagConst65)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8
  sessionClassesAbs sharedWF_df sharedWF_f8)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfDefault_chalAns_at
  sharedWF_df_imp_dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (chalQC_cr_XQ_le
  chalQC_ndesTD65_XQ_le flatTimeUpper mkSessQueryCodeAll_cap_prim_XQ_le_exact
  prefixedChalSer_time_le prim_sLayPtK_le_3000 sLayPtK tagQuerySlope)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (leftTagBits
  leftTagPhaseDesCode leftTagPhaseDesLen ndesLeftTagCode ndesLeftTagCode_length ndesLeftTagLen
  ndesLeftTag_ok nw_desFOKN_bs qfree_ndesLeftTagCode rdLeftTagTime rdLeftTagTime_le
  sessPhaseCodecCode smQTagLay smQTagLay_depth smQTagLay_tagOK smQTagLay_tagW smQTPhaseDesCode
  smQTPhaseDesLen smQT_natLeavesFit smQ_bits_eq smQenc_layEnc_len_le smRTFitsTS
  valFitsW_of_natLeavesFit)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (exprCalls_true
  sessPhaseCodec_natHoles_of_stepDes sitesOK_true withInlineE_orElse)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB sessRedGenOK1_spqrExtCode
  sessSpqrExtCode sessSpqrExtCode_extOKOn_false
  v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
  v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCodeAll_opCap_queryR
  f8ChalQC_tight35 f8SessQueryCodeAll_opCap_queryR fits_fig8AnsCap fits_fig8CapNat
  fits_fig8DFAnsCap fits_outerPrimCap outerDFParams outerDst outerFB outerHB outerSessTD
  outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap
  dfSessQueryCodeAll_opCap dfSessQueryCodeAll_opCap_ok f8SessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap_ok fig8ChalAnsA_opCap fits_sessOpAnsCap mkSessQueryCodeAll_opCap
  sessAdvSimHoles_of_redHolesRB_opCap sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8Default_chalAns_at sessCw)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_stepN_des
  desFOK_of_constZero_desFOKN keep_regSt nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessClass_allGameQueries
  sessClass_queryBound)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compNodes_liftC_le
  exprNodes_inlOps exprNodes_inrOps nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimBridge

/-! ## §1. Tight `66`-Slope `SessG ℓ` Phase Deserializer -/

section TightSessPhaseCodec

/-- Tight `66`-slope step/space budget on list-free `TagLay` chains (`NoListTag T = true`). -/
@[expose] def leftTagTD65 {S : Sig} {t : Ty S} (T : TagLay t) (w n : ℕ) : ℕ :=
  66 * n + tagConst65 T + 26 * TagLay.depth T + w + 17

private theorem leftTagPhaseDesOK_tight {S : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (T : TagLay t) (hT : TagW w T)
    (hnl : NoListTag T = true) (hdep : TagLay.depth T < 2 ^ w) {ι : Type}
    {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB tBudget : ℕ)
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = leftTagBits (TagLay.depth T) (T.idx v) ++ tagPay enc T v ∧
      TagOK enc T v ∧ ValFitsW w enc t v ∧ 4 + leftTagTD65 T w bs.length ≤ tBudget)
    (hT3 : 3 ≤ tBudget) (hc : BlockAt p o (leftTagPhaseDesCode enc w hw T hT o)) :
    DesOK (spec := spec) w M enc p o (leftTagPhaseDesLen enc w hw T hT) HB tBudget t In := by
  have hrest : BlockAt p (o + 3) ([.const regQ 0] ++
      (nwP w regC regQ ++ (ndesLeftTagCode enc hw T hT (o + 4 + 8) ++ [.load regX rR]))) := by
    simpa [desPrologue] using hc.right
  have hFOKN : DesFOKN (spec := spec) w M enc p (o + 4)
      (8 + ndesLeftTagLen enc hw T hT + 1) HB regC regQ regT regX (· = regSt) t
      (leftTagTD65 T w) In := by
    refine nw_desFOKN_bs (ndesLeftTagCode enc hw T hT) (ndesLeftTagLen enc hw T hT)
      (ndesLeftTagCode_length enc hw T hT) (qfree_ndesLeftTagCode enc hw T hT)
      (ntag w enc hw T hT).alloc
      (fun v => rdLeftTagTime (TagLay.depth T) (T.idx v) + (ntag w enc hw T hT).time v)
      hw M p (o + 4) HB regC regQ regT regX (· = regSt) (leftTagTD65 T w) In
      nwRegs_regC_regQ regX_ne_regHp keep_regSt (fun bs v hin hbD => ?_)
      (by simpa [Nat.add_assoc] using hrest.right)
    obtain ⟨hbs, hl, hv, _⟩ := hIn bs v hin
    refine ⟨?_, hbs ▸ ndesLeftTag_ok hw enc M p T hT hdep (o + 4 + 8) v hl hv hbD⟩
    have hcost := ntag_cost_65 (enc := enc) hw T hT hnl v
    have hrt := rdLeftTagTime_le (TagLay.depth T) (T.idx v)
    have hpayLe : (tagPay enc T v).length ≤ bs.length := by rw [hbs, List.length_append]; omega
    have := Nat.mul_le_mul_left 65 hpayLe; unfold leftTagTD65; omega
  have hDOK := DesFOK.toDesOK (tD := fun n => 1 + leftTagTD65 T w n) (T := tBudget - 3)
    hc.left (desFOK_of_constZero_desFOKN hw hrest.left hFOKN (by decide)) rfl
    (fun bs v hin => by have := (hIn bs v hin).2.2.2; omega)
  simpa [leftTagPhaseDesLen, show 3 + (tBudget - 3) = tBudget by omega] using hDOK

theorem smQTagLay_noList (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    NoListTag (smQTagLay ℓ Pt) = true := by
  dsimp only [smQTagLay, NoListTag]; repeat rw [noListLay_sLayPt_eq]
  rfl

/-- Tight `66`-slope `Phase.DesOK` for `smQTPhaseDesCode` on `(SessG ℓ).Domain` queries. -/
theorem smQT_phaseDesOK_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : ℕ} (hw3 : 3 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB tD : ℕ) (In : List Bool → (smQT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (hIn : ∀ bs v, In bs v → ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
      Fits w (bs.length + 4) ∧ 4 + leftTagTD65 (smQTagLay ℓ Pt) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD) (hc : BlockAt p o (smQTPhaseDesCode ℓ Pt w (by omega) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (smQTPhaseDesLen ℓ Pt w (by omega)) HB tD
      (smQT (ℓ := ℓ) (Pt := Pt)) In := by
  have hdep : TagLay.depth (smQTagLay ℓ Pt) < 2 ^ w := by
    rw [smQTagLay_depth]
    exact lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  refine leftTagPhaseDesOK_tight (by omega) (aEnc ℓ Pt) (smQTagLay ℓ Pt) (smQTagLay_tagW ℓ Pt w)
    (smQTagLay_noList ℓ Pt) hdep M p o HB tD In (fun bs v hin => ?_) hT3 hc
  obtain ⟨q, rfl, rfl, hf, htD⟩ := hIn bs v hin
  exact ⟨(smQ_bits_eq (Pt := Pt) q).symm, smQTagLay_tagOK hPt _,
    valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _
      (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
      (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono hf (smQenc_layEnc_len_le q)),
    htD⟩

/-- `outerSessTD n = 70 * n + 2 ^ 20` covers both `w + 72` and
`4 + leftTagTD65 (smQTagLay ℓ Pt) w n` across `w ≤ 192`. -/
theorem outerSessTD_covers {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    w + 72 ≤ outerSessTD n ∧ 4 + leftTagTD65 (smQTagLay ℓ Pt) w n ≤ outerSessTD n := by
  have hc : tagConst65 (smQTagLay ℓ Pt) ≤ 1000 := by
    dsimp only [smQTagLay, tagConst65]; repeat rw [layConst65_sLayPt_eq _ _ rfl]
    simp only [sLayPtC65]; omega
  have hd := smQTagLay_depth ℓ Pt
  dsimp only [outerSessTD, leftTagTD65]; rw [hd]; omega

end TightSessPhaseCodec

/-! ## §2. Unconditional `1600`-Factor `sessSpqrExtCode` Kit -/

section SpqrSplitKit1600

/-- Unconditional `OpTableOKSize` (`1600` factor) on `(fun _ => True)` for
`sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` (`64 ≤ w`). -/
theorem sessSpqrExtCode_opTableOKSize_1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpTableOKSize (sessSpqrExtCode C K Dh encPt encT decT lam w
        (atomicSpqrStateSplitTbl ℓ Pt w)).opX (fun _ => True) 1600 1600
      (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w) := by
  have hExtra := withInlineE_opTableOKSize (P := fun _ => True) (loopBase (atomicPureOps ℓ Pt))
    (atomicSpqrStateSplitTbl ℓ Pt w) (fun _ _ _ => Nat.zero_le _)
    (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (N := w) le_rfl (compSz ℓ Pt w) (fun _ => le_rfl))
  have hMFBnd := (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
    (fun o v => by
      show 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v ≤
        1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v; omega)
    le_rfl le_rfl (fun _ => le_rfl)
  have hMF := withInlineE_opTableOKSize (P := fun _ => True)
    (withInlineE (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w))
    (compMFTbl ℓ Pt w) (fun o _ x => hExtra o (Or.inr trivial) x) hMFBnd
  rintro ((((o₁ | _) | _) | _) | _) _ x
  · change (withInlineE (loopBase (atomicPureOps ℓ Pt))
        ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))).opX o₁ x ≤ _
    rw [withInlineE_orElse]; exact hMF o₁ (Or.inr trivial) x
  all_goals exact Nat.zero_le _

/-- Unconditional `ExtR 7` for `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)`. -/
theorem sessSpqrExtCode_extR_split {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ExtR 7 (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) := by
  have hExtra := withInlineE_extR (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w)
    (loopBase_extR' ℓ Pt)
    (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (N := w) le_rfl (compSz ℓ Pt w) (fun _ => le_rfl))
    le_rfl
  have hMF : ExtR 7 (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))) := by
    change ExtR 7 (withInlineE (loopBase (atomicPureOps ℓ Pt))
      ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w)))
    rw [withInlineE_orElse]
    exact withInlineE_extR _ _ hExtra (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl) le_rfl
  exact sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR hMF)))

/-- Concrete `1600`-factor `AtomicT1.DynKit` for
`sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` (`64 ≤ w ≤ 192`). -/
@[expose] noncomputable def sessSpqrDynKit1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (_hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    DynKit w M (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) :=
  DynKit.ofSize
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by omega)) hfin
    (sessSpqrExtCode_opTableOKSize_1600 hw64 C K Dh encPt encT decT lam) (fun _ _ => 6)
    (fun g x => qc.XQ g x + 6) (fun _ _ => True) (fun e ρ _ => exprCalls_true e ρ)
    (fun s' _ e ρ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      change (atomicSampCodeR w hw0 rfl).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl).XS
          s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by rw [reSampEC_sessBaseExtCodeC_eq w (by omega) qc]; exact le_rfl)

/-- Static per-operator fuel charge `2 * sessCw` covering `sessSpqrDynKit1600`. -/
@[expose] def sessCw1600 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (L G Nb K : ℕ)
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op) : ℕ :=
  2 * sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K o

/-- Lifted re-sampled `atomicSessionOps` computation matching `(reSampR f (liftSessBaseRed … R)).*`. -/
@[expose] def liftSessReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c))

@[expose] def liftSessReE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  liftSessReC C K Dh encPt encT decT lam I hw0 (.ret e)

theorem liftSessReC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ a)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) b) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c k) =
      .bind (liftSessReC C K Dh encPt encT decT lam I hw0 c)
        (liftSessReC C K Dh encPt encT decT lam I hw0 k) := rfl

private theorem opQTbl_sum_post_exprNodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      have hmap : ∀ (x : Option (OpQ O₁ T' o)) (hx : x.isSome = true)
          (hm : (x.map fun io => OpQ.mk (O := Ops.sum O₁ O₂) (o := Sum.inl o)
            io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).isSome = true),
          exprNodes (((x.map fun io => OpQ.mk (O := Ops.sum O₁ O₂) (o := Sum.inl o)
            io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).get hm).post) =
            exprNodes ((x.get hx).post) := fun x hx hm => by
        cases x with | none => exact nomatch hx | some io => exact exprNodes_inlOps io.post
      exact (hmap (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      have hmap : ∀ (x : Option (OpQ O₂ T' o)) (hx : x.isSome = true)
          (hm : (x.map fun io => OpQ.mk (O := Ops.sum O₁ O₂) (o := Sum.inr o)
            io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).isSome = true),
          exprNodes (((x.map fun io => OpQ.mk (O := Ops.sum O₁ O₂) (o := Sum.inr o)
            io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).get hm).post) =
            exprNodes ((x.get hx).post) := fun x hx hm => by
        cases x with | none => exact nomatch hx | some io => exact exprNodes_inrOps io.post
      exact (hmap (t₂ o) ho h).le.trans (h₂ o ho)

private theorem compNodes_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    compNodes (I := withBaseSmp J) (dropSamplePtC c h) = compNodes (I := withAtomicSmp J) c := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [dropSamplePtC, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => simp only [dropSamplePtC, compNodes, ih h]

private theorem compNodes_reSampC_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : compNodes (reSampC f c) = compNodes c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [reSampC, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => simp only [reSampC, compNodes, ih]

/-- `compReq ≤ 1024 * cm.size` for `liftSessReC` compiled with `sessSpqrExtCode` and `QueryR 32`. -/
theorem sessSpqr_liftSessReC_compReq_le_size {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type}
    {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR 32 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc))
      (liftSessReC C K Dh encPt encT decT lam I (by omega) cm) ≤ 1024 * cm.size := by
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  have hE7 := sessSpqrExtCode_extR_split (ℓ := ℓ) hw64 C K Dh encPt encT decT lam
  have hE32 : ExtR 32 (sessSpqrExtCode C K Dh encPt encT decT lam w
      (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    ⟨fun K ra rb => (hE7.findB K ra rb).trans (by omega),
     fun K ra rb => (hE7.anyB K ra rb).trans (by omega),
     fun K ra rb => (hE7.mapB K ra rb).trans (by omega),
     fun K ra rb rc => (hE7.foldrB K ra rb rc).trans (by omega),
     fun o ra => (hE7.op o ra).trans (by omega)⟩
  have hPost : ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTblL ℓ Pt W C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
    opQTbl_sum_post_exprNodes_local _ _
      (opQTbl_sum_post_exprNodes_local _ _ (opQTbl_sum_post_exprNodes_local _ _
        (opQTbl_sum_post_exprNodes_local _ _ (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes_local _ _
            (fun o _ => by cases o; dsimp only [ptEncTbl, Option.get, exprNodes]; omega)
            (fun _ _ => by dsimp only [symTbl, Option.get, exprNodes]; omega)))
        (fun _ _ => by dsimp only [grpTbl, Option.get, exprNodes]; omega))
        (opQTbl_sum_post_exprNodes_local _ _
          (fun o _ => by cases o; dsimp only [ptDecTbl, Option.get, exprNodes]; omega)
          (fun o _ => by cases o <;> (dsimp only [curveTbl, Option.get, exprNodes]; omega))))
      (fun _ _ => by dsimp only [spqrTbl, Option.get, exprNodes]; omega)
  have h1 := compReq_le_nodes _ (reSampEC f (sessBaseExtCodeC w hw0 qc)) (by decide : 4 ≤ 32) hE32
    (sessBaseExtCodeC_extRC hw0 (by decide) qc hqc) (liftSessReC C K Dh encPt encT decT lam I hw0 cm)
  have h2 := compNodes_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) hPost cm
  have h3 := compNodes_le_size cm
  dsimp only [liftSessReC, f] at h1
  rw [compNodes_reSampC_local] at h1; erw [compNodes_dropSamplePtC_local] at h1
  exact h1.trans ((Nat.mul_le_mul_left 32 h2).trans (by omega))

/-- Static `.cost` amplification across `liftSessReC` (`≤ 20 * cm.cost`). -/
theorem liftSessReC_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    (liftSessReC C K Dh encPt encT decT lam I hw0 cm).cost ≤ 20 * cm.cost := by
  have hPostLe : PostLe (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
      rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o
    omega
  dsimp only [liftSessReC]; rw [cost_reSampC]
  exact (dropSamplePtC_cost (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _
    (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) cm)).le.trans
    (liftC_cost_le atomicSessionOps_cost_pos hPostLe cm)

end SpqrSplitKit1600

/-! ## §3. All-32-Tag `XQ + 6` Bounds -/

section AllTagQueryWeights

/-- Per-tag challenger weight for `f8ChalQC_tight35`. -/
@[expose] def f8TightChalWeight (w : ℕ) (capTag : SMTag → ℕ) : SMTag → ℕ
  | .cr => 9000 * capTag .cr + w + 60000
  | g₀ => 68 * capTag g₀ + w + 6000

/-- Tight `XQ + 6` bound across all 5 tags of `f8ChalQC_tight35`. -/
theorem f8ChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hw192 : w ≤ 192)
    (capTag : SMTag → ℕ) (g₀ : SMTag) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        f8TightChalWeight w capTag g₀ := by
  have hSer := prefixedChalSer_time_le (w := w) ([true] ++ fig8SmChalPrefix g₀) _
    (fig8SmDom_tyFlat (ℓ := ℓ) (Pt := Pt) g₀) x
    (by cases g₀ <;> simp only [flatTimeUpper] <;> omega)
    (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x)
  cases g₀ with
  | tr | ch | dl | ij =>
      exact chalQC_ndesTD65_XQ_le (fig8Cod_adm_ne_cr _ (by decide))
        (by simp only [sLayPtC65]; omega) hSer
  | cr =>
      have hqCr : (BitCodec.encode (.inr (Fig8WireBij.fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by cases x <;> rfl
      exact chalQC_cr_XQ_le hw192 (by omega) hSer

/-- Wire-length slope for `mkSessQueryCodeAll_cap` (`4097` on `.spqrChainAddEpoch`, `97` else). -/
abbrev sessAllQuerySlope := @tagQuerySlope

/-- Per-`SessOp` `XQ + 6` bound for `mkSessQueryCodeAll_opCap` (all 32 primitive/sampler tags). -/
theorem mkSessQueryCodeAll_opCap_prim_XQ_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (capOp : SessionPrim.SessOp → ℕ) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (o : SessionPrim.SessOp) (ho : sessOpOfBaseTag g = some o)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 capOp chalQC).XQ g x + 6 ≤
      sessAllQuerySlope g *
        (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * capOp o + w + 40000) := by
  have hne : ∀ g₀, g ≠ .inr (.inr g₀) := fun g₀ hg => by subst hg; cases ho
  have hK := prim_sLayPtK_le_3000 g hne
  have hAll := mkSessQueryCodeAll_cap_prim_XQ_le_exact (cap := capOp o) hI hw0 chalQC g hne x
  dsimp only [mkSessQueryCodeAll_opCap]; rw [ho]
  dsimp only [sessAllQuerySlope] at hAll ⊢
  have hK' : sLayPtK ((Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) ≤
      3000 := hK
  have hcap := Nat.mul_le_mul_right (capOp o) (Nat.add_le_add_right hK' 2)
  exact hAll.trans (by omega)

end AllTagQueryWeights

/-! ## §4. Shared `OuterSimPkg` & `simFig8`/`simDeliverForge` Bridges -/

section OuterSimBridge

/-- Wire-length predicate on `(SessG ℓ).Domain` queries enforced by `(sessionClassesAbs …).sess`. -/
@[expose] def Q_sess (ℓ n : ℕ) (t : (SessG ℓ).Domain) : Prop := (BitCodec.encode t).length ≤ n

/-- Quadratic + linear word-width headroom tailored to `outerSessXS`. -/
theorem sessionRAMTimeMax_fits_outerSess {ℓ w n qep q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ) := by
  unfold RAMWidthOK at hW
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2)
    (show Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w by omega)
  have hRatch : 97000000 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN
    have hJ : maxForwardJumps = 25000 := rfl; rw [hJ]
    have := Nat.mul_le_mul_left ((q + 3) ^ 2)
      (show 97000000 ≤ 2 ^ 12 * (25000 + (Nat.log 2 (qep + 1) + 1)) by omega)
    nlinarith
  have hTimeGe : 65536 * 97000000 * (q + 3) ^ 2 + 1024 * (q + 3) * (n + 1) ≤
      sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
  have hmul : 65 * (2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1)) ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    have := Nat.mul_le_mul (show 2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1) ≤
      2 * sessionRAMTimeMax ℓ qep q n + n + 1 by nlinarith) (show 65 ≤ w + 1 by omega)
    nlinarith
  have hHmax : Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ ≤ 65 * (2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1)) := by
    dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8, outerSessTD, outerSessXS, outerSessTS]
    nlinarith
  exact lt_of_le_of_lt (hHmax.trans hmul) hp

/-- Every `(SessG ℓ).Domain` query `t` with `Q_sess ℓ n t` satisfies `ValFitsW w`. -/
theorem valFitsW_smQenc {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw64 : 64 ≤ w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (SessG ℓ).Domain) (ht : Q_sess ℓ n t) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) := by
  have hn4 : (BitCodec.encode t).length + 4 ≤
      Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
        outerSessTS ℓ := by
    dsimp only [Q_sess] at ht; dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8]; omega
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _
    (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono
      (fits_mono hn4 (sessionRAMTimeMax_fits_outerSess hw64 hℓ hW)) (smQenc_layEnc_len_le t))

/-- Shared run-local simulation package for `SessG ℓ` reductions (`simFig8` and `simDeliverForge`). -/
structure OuterSimPkg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (xI xS xF tS : ℕ)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool) where
  Reach : ℕ → R.σ.denote → Prop
  qinVal : ∀ t, Q_sess ℓ n t →
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t)
  sizeBound : R.size ≤ 2 ^ 25
  costBound : R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
    R.finish.cost ≤ 2 ^ 28 * (q + 2)
  reachVal : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s
  reachInit :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons () .nil)), Reach q v.2
  reachStep :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k s, k < q → Reach (k + 1) s → ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), Reach k v.2
  fitsInit :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons () .nil)
  fitsStep :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k t s, k < q → Q_sess ℓ n t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k s (b : Bool), k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))
  xInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ X, CompXB Ans E_spqr EC_re R_re.init X ∧ X (.cons () .nil) ≤ xI
  xStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ X, CompXB Ans E_spqr EC_re R_re.handle X ∧
      ∀ k t s, k < q → Q_sess ℓ n t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
        ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) →
        X (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ xS
  xFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ X, CompXB Ans E_spqr EC_re R_re.finish X ∧
      ∀ k s (b : Bool), k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s →
        X (.cons s (.cons b .nil)) ≤ xF
  outFitsTS :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k t s, k < q → Q_sess ℓ n t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), smRTFitsTS ℓ Pt tS t v.1

/-- Master `SessOK → OuterSimPkg` constructor. -/
noncomputable def OuterSimPkg.of_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type}
    {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q xI xS xF tS : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hSize : R.size ≤ 2 ^ 25)
    (hCost : R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R.finish.cost ≤ 2 ^ 28 * (q + 2))
    (Reach : ℕ → R.σ.denote → Prop)
    (hQinVal : ∀ t, Q_sess ℓ n t →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
      (fun _ => True) (liftSessReC C K Dh encPt encT decT lam I (by omega) R.init)
      (fun _ v => Reach q v.2) xI)
    (hHandle : ∀ k < q, ∀ t, Q_sess ℓ n t →
      SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc t)
        (liftSessReC C K Dh encPt encT decT lam I (by omega) R.handle)
        (fun _ v => Reach k v.2 ∧ smRTFitsTS ℓ Pt tS t v.1) xS)
    (hFin : ∀ k ≤ q,
      SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftSessReC C K Dh encPt encT decT lam I (by omega) R.finish) (fun _ _ => True) xF) :
    OuterSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc xI xS xF tS R :=
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
  let kit := sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc
  { Reach, qinVal := hQinVal, sizeBound := hSize, costBound := hCost, reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs =>
      (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit := let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_true Ans R_re.init _)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep := let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_true Ans R_re.handle _)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin := let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_true Ans R_re.finish _)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outFitsTS := fun k t s hk ht hR hs hq v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv).2 }

private theorem outerSimPkg_to_sessAdvSimHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    [∀ t, Inhabited (W t)] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {WFit : (t : W.Domain) → W.Range t → Prop}
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcR : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (hqcOK :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @Computational.Proofs.WordRAM.Compile.CompCompileOn.QueryCodeOKOn _
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) Ans 35 (fun _ => True)
        (reSampQC f qc))
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y → Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps (fun o => sessOkOpB o = true) R)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ) R) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC := sessBaseExtCodeC w hw0 qc
    let cc := sessPhaseCodecCode ℓ Pt w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ)
    let p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
      { B := 35, E := E_spqr, EC,
        rc := nativeRC E_spqr EC RL cc (outerFB ℓ n) (outerHB ℓ n) outerDst
          (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }
    SessAdvUnliftSimHoles WFit hI (gameOf (SessG ℓ)) w q (sessionClassesAbs Pt ℓ w n q).sess p R := by
  intro hw0 RL E_spqr EC cc p
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  let EC_re := reSampEC f EC; let R_re := reSampR f RL
  let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
  have hPt512 : ∀ x : Pt, (BitCodec.encode x).length ≤ 512 := by
    obtain ⟨k, hk, h⟩ := hPtF; exact fun x => (h x).le.trans hk
  have hGen := sessRedGenOK1_spqrExtCode hWin.1 hWin.2 (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hWin.1)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) hI qc R hOps hqcOK
  obtain ⟨XI, hXI, hbI⟩ := pkg.xInit; obtain ⟨XS, hXS, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF, hbF⟩ := pkg.xFin
  have hSz := pkg.sizeBound; have hCost := pkg.costBound
  have mkLay : ∀ {Γ t} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I) Γ t), cm.size ≤ 2 ^ 25 →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst
        (compReq E_spqr EC_re (liftSessReC C K Dh encPt encT decT lam I hw0 cm)) := fun cm hs => by
    have hReq := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hWin.1 qc hqcR cm
    refine ⟨by decide, by dsimp only [outerHB]; omega, ?_⟩
    dsimp only [E_spqr, EC_re, EC, f, hw0, outerHB, outerDst]; omega
  have hWidth := sessionRAMTimeMax_fits_outerSess hWin.1 hℓ hW
  have hcI := liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R.init
  have hcS := liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R.handle
  have hcF := liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R.finish
  obtain ⟨htDb, htDq⟩ := outerSessTD_covers (ℓ := ℓ) (Pt := Pt) (n := n) hWin.2
  have hHBq : 1 + wordsFor w n ≤ outerHB ℓ n := by
    have hwf : wordsFor w n ≤ n + w := by
      unfold wordsFor; simp only [hw0.ne', ↓reduceIte]
      exact (Nat.div_le_self (n + w - 1) w).trans (Nat.sub_le _ _)
    have := hWin.2; dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega
  have hfQ : Fits w (n + 4) := fits_mono (by
    have hn : n + 4 ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega
    dsimp only [Hmax]; omega) hWidth
  obtain ⟨hdI, hdS, hdF, hsI, hsS, hsF⟩ := sessPhaseCodec_natHoles_of_stepDes (ℓ := ℓ) (Pt := Pt)
    (w := w) (Nat.le_trans (by decide : 3 ≤ 64) hWin.1) RAMMacros.none (ptBitsOf_spec hPtF).2
    E_spqr EC_re R_re (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q)
    outerSessXF Δ q n (outerSessTD n) (outerSessTS ℓ) htDb (by dsimp only [outerSessTS]; omega)
    ((advWire ℓ Pt W (gameOf (SessG ℓ)) () ()).withBridge (wireBridgeT J_re))
    rfl rfl rfl rfl rfl
    ((hGen.init hXI).1 [1] outerDst (1 + cc.desLen .unit + 5))
    ((hGen.handle hXS).1 [0, 1] outerDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5))
    ((hGen.finish hXF).1 [0, 1] outerDst (cc.desLen .bool + 5))
    (by dsimp only [outerHB]; omega) hHBq hfQ
    (smQT_phaseDesOK_tight (Nat.le_trans (by decide : 3 ≤ 64) hWin.1) (ptBitsOf_spec hPtF).2
      RAMMacros.none _ 0 (outerHB ℓ n) (outerSessTD n) _
      (fun bs v ⟨q₀, hbs, hv, hle⟩ => ⟨q₀, hbs, hv,
        fits_mono (show bs.length + 4 ≤ n + 4 by rw [hbs]; omega) hfQ, by
          have : leftTagTD65 (smQTagLay ℓ Pt) w bs.length ≤ leftTagTD65 (smQTagLay ℓ Pt) w n := by
            unfold leftTagTD65; rw [hbs]; omega
          omega⟩)
      (by omega) (blockAt_stepN_des w E_spqr EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF))
  have hNat : @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans (Q_sess ℓ n) E_spqr EC_re R_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ
      ((advWire ℓ Pt W (gameOf (SessG ℓ)) () ()).withBridge (wireBridgeT J_re))
      pkg.Reach () q :=
    { hw0, extOK := sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen, xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := mkLay R.init (by dsimp only [CostedReduction.size] at hSz; omega)
      layStep := mkLay R.handle (by dsimp only [CostedReduction.size] at hSz; omega)
      layFin := mkLay R.finish (by dsimp only [CostedReduction.size] at hSz; omega)
      width := hWidth
      ΔInit := by
        have hci : R_re.init.cost ≤ 2 ^ 33 * (q + 2) := hcI.trans (by omega)
        dsimp only [cc, Δ, sessPhaseCodecCode, outerSessXI, outerSessXS]; omega
      ΔStep := by
        have hcs : R_re.handle.cost ≤ 2 ^ 33 * (q + 2) := hcS.trans (by omega)
        dsimp only [cc, Δ, sessPhaseCodecCode]; omega
      ΔFin := by
        have hcf : R_re.finish.cost ≤ 2 ^ 33 * (q + 2) := hcF.trans (by omega)
        dsimp only [cc, Δ, sessPhaseCodecCode, outerSessXF, outerSessXS]; omega
      desInit := hdI, desStep := hdS, desFin := hdF, serInit := hsI
      serStep := fun k t s hk ht hR => by
        obtain ⟨Out, hSer, hDec⟩ := hsS t
        exact ⟨smRTFitsTS ℓ Pt (outerSessTS ℓ) t, Out,
          fun v hv => pkg.outFitsTS k t s hk ht hR
            (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht) v hv,
          hSer, fun bs v _ hOut => hDec bs v.1 hOut⟩
      serFin := fun _ _ _ _ _ => by
        obtain ⟨P_out, Out, hP, hSer, hDec⟩ := hsF
        exact ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hOut => hDec bs v hOut⟩
      fitsInit := pkg.fitsInit
      fitsStep := fun k t _ s hk ht _ hR =>
        pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR)
          (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR => pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := pkg.reachInit, reachStep := pkg.reachStep }
  have hRB := hNat.toRB (by decide)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 23 hWin.2) 30).trans (by decide))
  erw [nativeRC_reSampR_eq f E_spqr EC RL cc (outerFB ℓ n) (outerHB ℓ n) outerDst
    (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF] at hRB
  exact sessAdvSimHoles_of_redHolesRB_opCap hI (gameOf (SessG ℓ)) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).sess p rfl R Ans (Q_sess ℓ n) _ pkg.Reach hRB hPrimA hPt512
    hChDflt hChWFit (fun X hX => ⟨sessClass_queryBound X hX, sessClass_allGameQueries X hX⟩)

private theorem sessAnsPred_opCap_prim_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x' : _) (y : _)
    (o : SessionPrim.SessOp) (ho : sessOpOfBaseTag g' = some o)
    (hy : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (sessOpAnsCap ℓ) A_chal g' x' y := by
  rcases g' with _ | (⟨s, h⟩ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]; exact hy
  · rcases s with _ | _ | (_ | _ | _ | _) <;> first
      | (injection ho with hEq; subst hEq; exact hy) | exact nomatch h
  · cases ho

/-- One-call `OuterSimPkg → SessAdvUnliftSimHoles` for `simFig8` (`SESS-ODF-1`). -/
theorem simFig8_sessAdvSimHoles_of_pkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      n q (fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (f8SessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8AnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8) :
    SessAdvUnliftSimHoles (sharedWF_f8 Pt ℓ w n q) (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simFig8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  dsimp only [outerDFParams, OuterDFSliceInst.outerDFParamsAt]
  exact outerSimPkg_to_sessAdvSimHoles (WFit := sharedWF_f8 Pt ℓ w n q)
    (Ans := fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    hWin hPtF hℓ hW (fig8SmWireBij ℓ Pt)
    (f8SessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat)
    (f8SessQueryCodeAll_opCap_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) le_rfl (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n))
    (f8SessQueryCodeAll_opCap_ok (B := 35) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin)
      (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ)) (fits_fig8AnsCap hWin hℓ hq32 hW)
      (fits_fig8CapNat hWin) hLawfulPt (ptBitsOf_spec hPtF).2 RAMMacros.none)
    (sessAnsPred_opCap_prim_local (fig8SmWireBij ℓ Pt) _)
    (fun g₀ x' => f8Default_chalAns_at (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := 0) (capTag := fig8AnsCap ℓ q n) g₀
      (by cases g₀ <;> simp only [fig8AnsCap] <;> omega) x')
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8
    (v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit C K idA idB Dh encPt encT decT lam qep q)
    pkg

/-- One-call `OuterSimPkg → SessAdvUnliftSimHoles` for `simDeliverForge` (`SESS-ODF-2`). -/
theorem simDeliverForge_sessAdvSimHoles_of_pkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfSessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).simDeliverForge) :
    SessAdvUnliftSimHoles (sharedWF_df Pt ℓ w n q) (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).simDeliverForge := by
  dsimp only [outerDFParams, OuterDFSliceInst.outerDFParamsAt]
  exact outerSimPkg_to_sessAdvSimHoles (WFit := sharedWF_df Pt ℓ w n q)
    (Ans := dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    hWin hPtF hℓ hW (fig8SmDFWireBij ℓ Pt)
    (dfSessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat)
    (dfSessQueryCodeAll_opCap_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) le_rfl (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n))
    (dfSessQueryCodeAll_opCap_ok (B := 35) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin)
      (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ)) (fits_fig8DFAnsCap hWin hℓ hq32 hW)
      (fits_fig8CapNat hWin) hLawfulPt (ptBitsOf_spec hPtF).2 RAMMacros.none)
    (sessAnsPred_opCap_prim_local (fig8SmDFWireBij ℓ Pt) _)
    (dfDefault_chalAns_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (capPrim := 0) (capTag := fig8DFAnsCap ℓ q n)
      (fun g₀ => by cases g₀ <;> simp only [fig8DFAnsCap] <;> omega))
    (fun g₀ x' y hy => sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
      q).simDeliverForge
    (v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit C K idA idB Dh encPt encT decT lam
      qep q) pkg

end OuterSimBridge

end Computational.Proofs.WordRAM.Session.OuterDFSimBridge
