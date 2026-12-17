/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap and fig8DFQueryFit appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import dfChalAnsA_at appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg and dfSessQueryCode_tight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerPrimCap and dfSessQueryCode_tight appear in exported signatures
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChallSimDFReachVal
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.KitDFSimBridge
import Computational.Proofs.WordRAM.Session.KitLiftRe
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.SessKitSOK
import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim
import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt
import ProofLib.Solvers

/-!
# Consolidated Deliver-Forge `#53` (`challSimDF`) Mirror-Simulator Proof (`SessRestRegimeChallSimDF`)

**Not trusted.** Unified `#53` (`SESS-ODF-3`, `challSimDF`) assembly over `SessRestRegimeChallSim*`:
polymorphic DF query certificates, source `SrcOK` for all 6 handlers, `KitSessTriple` lifting,
and closed `challSimDF_dfSimPkg` for `v1SessionRedsHaltedClamped.challSimDF`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Pos Record SMOp challSimDF'PaperProg mAcceptE mAcceptE_eval_trunc
  mAfterCorrE mAfterCorrE_eval mB mChallContainsE mCorrAllowedPaperE mEpMgmtE mEpoch mIdx mMk
  mRecordE mRecordE_eval mSafeChE mirrorDec mirrorEnc mirrorTy otherE pGet partyDec partyEnc
  partyEnc_other partyEnc_partyDec posEnc recEnc recPos simChallC'DFPaper simCorrCDFPaper
  simDeliverCDF simDeliverForgeCDF simHandleC'DFPaper simInitCDF simInjectCDF simTransmitC'DFPaper
  smIfaceDF smQDF smRDF smRrTy)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr PlainT SMTagDF Ty Var atomicFig8Ops atomicSessionOps atomicSig
  boolToParty fig8CtOfV fig8CtT fig8CtV fig8SmCodecDF fig8SmIfaceDF fig8StT lpubOfV lpubT
  partyToBool smRrDec smRrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimDF

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fig8CtOfV_fig8CtV lctEqBody)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux guardRed_pos mapCtx
  mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callAdaptR callAdaptR_eval
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8AdaptQDF fig8AdaptRDF
  fig8MsgT fig8SplitIn_eval smDFToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle
  smOpMacro_eval)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFReachVal (encode_ch_to_tr_strip_le
  encode_tr_strip_le)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8SmRTSer
  fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (boolToParty_partyToBool fig8DFToQ
  fig8SmDFWireBij lpubOfV_lpubV)
open Computational.Proofs.WordRAM.Session.KitDFSimBridge (DFSimPkg.of_kitTriple)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fig8DFQueryFit
  sessQueryMaxF8 sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at df_gsuppFiniteAll_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dfSessQueryCode_tight dfSessQueryCode_tight_weightBnd dfTightChalWeight
  valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_challSimDF_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple
  kitSOK_compilePureAuxRed_finish kitSOK_compilePureAuxRed_handle kitSOK_compilePureAuxRed_init)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim (LeafKit MirrorReach
  MirrorRegimeAt SmAuxT SmSrcSig SrcInv SrcLeaf SrcOK.bind_src SrcOK.caseOpt_src SrcOK.caseSum_src
  SrcOK.conseq_src SrcOK.ite_src SrcOK.query_src SrcOK.ret_src SrcPost caseSum_src_drop
  envHd_eq_get0 epMgmt_some_of_eval exprFitsW_of_isWire exprWork_of_isWire fits_mono'
  fits_pGet_succ idKeyLit_exprFitsW idKeyLit_exprWork_le isWireExpr isWireExpr_liftReX
  isWireExpr_renameM liftQFree_compilePureAuxExpr_of liftQFree_of_isWire mIdx_pGet_eval opsAll
  opsAll_mAcceptE opsAll_mChallContainsE opsAll_mEpMgmtE opsAll_mRecordE opsAll_of_opFree
  opsAll_pGet sessOK_callQueryVar sessOK_kitLiftE_qFree smLiftQFreeOp srcFitsW_ite_of
  srcFitsW_mAcceptE srcFitsW_mAfterCorrE srcFitsW_mChallContainsE srcFitsW_mCorrAllowedPaperE
  srcFitsW_mEpMgmtE srcFitsW_mRecordE srcFitsW_mSafeChE srcFitsW_pGet srcLeaf_opFree
  srcOK_sample_smBitDF toVal_surj_sm valFitsW_smAux valFitsW_toVal_mirrorEnc)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt (LctEqOK
  deliverEqCtBudget_le_pow30 deliverFitIO_of_fits deliverLctEqBound deliverPtEqBound
  exprWork_lctEqBody_sessDynKit_le fig8Ct_bytes_len_le_encode srcOK_caseOpt_mInTransitE
  tightW_q_ptEq_le)

/-! ## §1. DF Shorthands, Query Lengths, & `OutP` Bridges -/

private abbrev SmDFIface (ℓ : ℕ) (Pt : Type) :=
  smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)
private abbrev SmDFQ (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smQDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)
private abbrev SmDFR (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smRDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)
private abbrev SmDFRrT (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smRrTy Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

private def dfTightQPre {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (Lq : ℕ) (g : SMTagDF) {α : Type}
    (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) (_a : α) : Prop :=
  (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ g x) :
    (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤ Lq

private def smMsgOK (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (m : LibsignalMsgPublicPart × Plain ℓ) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (fig8MsgT ℓ Pt) (toDenSM ℓ Pt .msg m)

private def smCtOK (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] (c : Fig8C Pt) : Prop :=
  ValFitsW w (aEnc ℓ Pt) fig8CtT (toDenSM ℓ Pt .ct c) ∧
    (BitCodec.encode c).length ≤ fig8DFAnsCap ℓ q n .tr

private def dfToSrcQ {ℓ : ℕ} {Pt : Type} : (Fig8DFG Pt ℓ).Domain → (SmDFQ ℓ Pt).denote
  | .inl (.inl (.inl (.inl (.inl (p, m, r))))) => .inl (.inl (.inl (.inl (.inl (partyToBool p, m, r)))))
  | .inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))) => .inl (.inl (.inl (.inl (.inr (partyToBool p, m₀, m₁, r)))))
  | .inl (.inl (.inl (.inr (p, c)))) => .inl (.inl (.inl (.inr (partyToBool p, c))))
  | .inl (.inl (.inr (p, c))) => .inl (.inl (.inr (partyToBool p, c)))
  | .inl (.inr p) => .inl (.inr (partyToBool p))
  | .inr (p, c₁, c₂) => .inr (partyToBool p, c₁, c₂)

private def challSimDFReach (ℓ w n q qep' qFuel : ℕ) (Pt : Type) [BitCodec Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (s : (Ty.prod (mapTy (fSortSM ℓ Pt) (mirrorTy : Ty (SmSrcSig ℓ Pt))) (SmAuxT ℓ Pt)).denote) : Prop :=
  s.2 = (idOf .A, idOf .B) ∧ ∃ st,
    s.1 = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (mirrorTy : Ty (SmSrcSig ℓ Pt)) (mirrorEnc st) ∧
    MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel k st

section DFQueryLengths

variable {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

private theorem dfTightQPre_tr_strip {α : Type} (aux : α)
    (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hfit : fig8DFQueryFit (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inl (p, m, r))))))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessSendMaxF8 ℓ + 1) .tr
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmDFIface ℓ Pt).dom .tr) (partyToBool p, m, none)) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]; rcases m with ⟨pub, plain⟩
  simp only [boolToParty_partyToBool, lpubOfV_lpubV, Option.map_none]
  exact (encode_tr_strip_le p (pub, plain) r).trans (Nat.add_le_add_right hfit 1)

private theorem dfTightQPre_ch_strip {α : Type} (aux : α) (b : Bool)
    (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hfit : fig8DFQueryFit (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessSendMaxF8 ℓ + 1) .tr
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmDFIface ℓ Pt).dom .tr)
        (partyToBool p, (if b then m₁ else m₀), none)) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]
  cases b
  · rcases m₀ with ⟨pub0, plain0⟩
    simp only [Bool.false_eq_true, ↓reduceIte, boolToParty_partyToBool, lpubOfV_lpubV,
      Option.map_none]
    exact (encode_ch_to_tr_strip_le false p (pub0, plain0) m₁ r).trans (Nat.add_le_add_right hfit 1)
  · rcases m₁ with ⟨pub1, plain1⟩
    simp only [↓reduceIte, boolToParty_partyToBool, lpubOfV_lpubV, Option.map_none]
    exact (encode_ch_to_tr_strip_le true p m₀ (pub1, plain1) r).trans (Nat.add_le_add_right hfit 1)

private theorem dfTightQPre_ct {α : Type} (aux : α) (p : Party) (c c₂ : Fig8C Pt) :
    (fig8DFQueryFit ℓ n (.inl (.inl (.inl (.inr (p, c))))) →
      dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessQueryMaxF8 ℓ n + 1) .dl
        (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmDFIface ℓ Pt).dom .dl) (partyToBool p, c)) aux) ∧
    (fig8DFQueryFit ℓ n (.inl (.inl (.inr (p, c)))) →
      dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessQueryMaxF8 ℓ n + 1) .ij
        (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmDFIface ℓ Pt).dom .ij) (partyToBool p, c)) aux) ∧
    (fig8DFQueryFit ℓ n (.inr (p, c, c₂)) →
      dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessQueryMaxF8 ℓ n + 1) .df
        (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmDFIface ℓ Pt).dom .df) (partyToBool p, (c, c₂))) aux) :=
  ⟨fun h => by dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]; simp only [boolToParty_partyToBool, fig8CtOfV_fig8CtV, BitCodec.encode, List.length_cons]; exact Nat.add_le_add_right h 1,
   fun h => by dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]; simp only [boolToParty_partyToBool, fig8CtOfV_fig8CtV, BitCodec.encode, List.length_cons]; exact Nat.add_le_add_right h 1,
   fun h => by dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]; simp only [boolToParty_partyToBool, fig8CtOfV_fig8CtV, BitCodec.encode, List.length_cons]; exact Nat.add_le_add_right h 1⟩

private theorem dfTightQPre_cr {α : Type} (aux : α) (p : Bool) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) 4 .cr p aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ]
  cases p <;> simp [boolToParty, BitCodec.encode]

private theorem fig8Ct_bytes_len_le_of_dlQPre {Lq : ℕ} (p : Bool) (c : Fig8C Pt)
    (hq : dfTightQPre Lq .dl (p, toDenSM ℓ Pt .ct c) ()) :
    (toDenSM ℓ Pt .ct c).2.2.1.1.length ≤ Lq / 9 := by
  have hct := fig8Ct_bytes_len_le_encode (ℓ := ℓ) c
  have hlen : (BitCodec.encode c).length ≤
      (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ .dl (p, toDenSM ℓ Pt .ct c)) :
        (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length := by
    dsimp only [fig8SmDFWireBij, fig8DFToQ, toDenSM]; rw [fig8CtOfV_fig8CtV (ℓ := ℓ) c]
    simp only [BitCodec.encode, List.length_cons, List.length_append]; omega
  have hq' : (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ .dl (p, toDenSM ℓ Pt .ct c)) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤ Lq := hq
  omega

end DFQueryLengths

section DFOutP

variable {ℓ w n q capNat : ℕ} {Pt : Type} [BitCodec Pt]

private theorem outP_inl_none (t : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inl none) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl none) :=
  ⟨Or.inl rfl, by show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none)).length ≤ _; rw [fig8SmRTSer_bits_arm0]; change 1 ≤ _; omega⟩

private theorem outP_arm2_none (t : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inr (.inr none)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) :=
  ⟨Or.inr (Or.inr (Or.inl rfl)), by show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none))).length ≤ _; rw [fig8SmRTSer_bits_arm2]; change 1 ≤ _; omega⟩

private theorem outP_arm1_of_len {t : (Fig8DFG Pt ℓ).Domain}
    (y : Option (smRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote)
    (hMatch : Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inr (.inl y)))
    (hlen : (BitCodec.encode (y.map (smRrDec fun (pv, m) => (lpubOfV pv, m)))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inr (.inl y)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) :=
  ⟨hMatch, by show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤ _; rw [fig8SmRTSer_bits_arm1]; exact hlen.trans (by omega)⟩

variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem outP_arm0_of_tr_ans {t : (Fig8DFG Pt ℓ).Domain}
    (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote) (y : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (ht : Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inl y))
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .tr) capNat (.inr (.inr .tr)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inl y) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y) := by
  refine ⟨ht, ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y)).length ≤ 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm0]
  have hl : (BitCodec.encode (y.map fig8CtOfV)).length ≤ fig8DFAnsCap ℓ q n .tr := h.1
  dsimp only [fig8DFAnsCap] at hl; omega

private theorem encode_recvResult_clearMsg_le {M : Type} [BitCodec M] (t i : ℕ) (m? : Option M) :
    (BitCodec.encode (some (CryptoGames.SM.RecvResult.accepted t i (none : Option M)))).length ≤
      (BitCodec.encode (some (CryptoGames.SM.RecvResult.accepted t i m?))).length := by
  cases m? with
  | none => exact le_rfl
  | some _ => simp only [BitCodec.encode, List.length_cons, List.length_append, List.length_nil]; omega

private theorem outP_dl_clearMsg_of_ans (p : Party) (c : Fig8C Pt)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .dl).denote) (ti ii : ℕ)
    (m? : Option (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .dl) capNat (.inr (.inr .dl)) x
      (some (.inr (ti, (ii, m?))))) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inr (p, c)))))
        (.inr (.inl (some (.inr (ti, (ii, none)))))) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ti, (ii, none)))))) := by
  refine outP_arm1_of_len _ (Or.inr (Or.inr (Or.inr trivial))) ?_
  have hlen := h.1; dsimp only [fig8DFAnsCap] at hlen
  exact (encode_recvResult_clearMsg_le ti ii _).trans hlen

private theorem outP_cr_of_ans (p : Party) (x : ((fig8SmIfaceDF ℓ Pt).dom .cr).denote)
    (y : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .cr) capNat (.inr (.inr .cr)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inr p)) (.inr (.inr y)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) := by
  refine ⟨?_, ?_⟩
  · cases y with
    | none => exact Or.inr (Or.inr (Or.inl rfl))
    | some v =>
        rcases v with ⟨pb, rk, vs?, vrTbl, γv, cur?, tc⟩
        exact Or.inr (Or.inr (Or.inr fun k hk =>
          Option.map_eq_none_iff.mp (h.2.2.2 _ rfl k hk)))
  · show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y))).length ≤
      48 * ℓ + 2 ^ 28 * (q + 2)
    rw [fig8SmRTSer_bits_arm2]
    have hl := h.1; dsimp only [fig8DFAnsCap] at hl; exact hl.trans (by omega)

private theorem encode_len_le_of_tr_ans {cap : ℕ}
    {x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote} {c : Fig8C Pt}
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w cap capNat (.inr (.inr .tr)) x (some (toDenSM ℓ Pt .ct c))) :
    (BitCodec.encode c).length ≤ cap := by
  have hw : (BitCodec.encode (some (fig8CtOfV (fig8CtV (ℓ := ℓ) c)) : Option (Fig8C Pt))).length ≤ cap := h.1
  rw [fig8CtOfV_fig8CtV (ℓ := ℓ) c] at hw
  have : (BitCodec.encode (some c : Option (Fig8C Pt))).length = (BitCodec.encode c).length + 1 := rfl
  omega

end DFOutP

/-! ## §2. Unified DF Handlers & `simHandleC'DFPaper` Assembly -/

section Core

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFBase" =>
  sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "ReI" hw0:max =>
  reSampI DFBase (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
local notation "ToVal" => toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "MirT" => (mirrorTy : Ty (SmSrcSig ℓ Pt))
local notation "MBun" => smDFPureAuxBundle ℓ Pt C Dh encPt encT lam
local notation "AdF" idOf:max => smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam

private abbrev dfLeafKit (idOf : Party → IdentityKey) :
    LeafKit (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) w (aEnc ℓ Pt) MBun (toDenSM ℓ Pt) where
  AuxOK := (· = (idOf .A, idOf .B))
  OpOK _ _ _ := False
  hOpE := by
    rintro _ rfl o x
    exact smOpMacro_eval (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (idOf := idOf) o x
  hOp _ _ _ h := h.elim

omit [Inhabited Pt] in
private theorem dfLeaf0 {hw0 : 0 < w} {Wd : SiteD SOps (ReI hw0)} (idOf : Party → IdentityKey)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t)
    (hfree : opsAll (fun _ => false) e = true)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ srcFitsW w (fun _ _ => False) e ρs) :
    SrcLeaf K decT hw0 Wd (dfLeafKit (ℓ := ℓ) (w := w) idOf) R e 0 :=
  srcLeaf_opFree _
    (liftQFree_compilePureAuxExpr_of (W := Fig8DFG Pt ℓ) MBun smLiftQFreeOp
      (fun o ho => SessRestRegimeChallSim.smOpMacro_liftQFree (W := Fig8DFG Pt ℓ) o ho)
      e (opsAll_of_opFree smLiftQFreeOp e hfree)) hfree hR

omit [Inhabited Pt] in
private theorem dfRet0 {hw0 : 0 < w} {A : AnsPred (ReI hw0)} {Wd : SiteD SOps (ReI hw0)}
    (idOf : Party → IdentityKey) {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ t} (hfree : opsAll (fun _ => false) e = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ srcFitsW w (fun _ _ => False) e ρs)
    (hS : ∀ aux ρs, R aux ρs → S aux ρs (e.eval ρs)) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (.ret e)
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) 0 :=
  SrcOK.ret_src (dfLeafKit idOf) (dfLeaf0 idOf e hfree hfit) hS

omit [Inhabited Pt] in
private theorem dfConseq {hw0 : 0 < w} {A : AnsPred (ReI hw0)} {Wd : SiteD SOps (ReI hw0)}
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop}
    {c : Comp (fig8SmOpsShallow ℓ Pt) (SmDFIface ℓ Pt) Γ t} {B B' : ℕ}
    (h : SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) c
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) B) (hB : B ≤ B') :
    SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) c
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) B' :=
  SrcOK.conseq_src h (fun _ _ h => h) (fun _ _ _ _ h => h) hB

section Handlers

variable {hw0 : 0 < w} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
  (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
  (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)

private theorem dfTightW_le (g : SMTagDF) (Lq : ℕ) {α : Type}
    (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) (a : α) (hx : dfTightQPre Lq g x a) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W.q (.inr (.inr g)) x ≤
    97 * Lq + dfTightChalWeight w capTag g := by
  have h := (dfSessQueryCode_tight_weightBnd (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (capPrim := capPrim) (capNat := capNat)
    hw0 hw192 capTag).chal_le g x
  have h97 := Nat.mul_le_mul_left 97 hx
  change (dfSessQueryCode_tight w hw0 capPrim capTag capNat).XQ (.inr (.inr g)) x + 6 ≤ _; omega

/-- Polymorphic DF query certificate unifying all 5 tags (`tr`, `dl`, `ij`, `cr`, `df`). -/
private theorem queryCert_tight (g : SMTagDF) {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr g)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr g)) x y)
    (Γ : List (Ty (SmSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W
      (fun ρ : Env (((fig8SmIfaceDF ℓ Pt).dom g) ::
          mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ) =>
        dfTightQPre Lq g (envHd ρ) ((envTl ρ).get (auxVar (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) hw0
        (callMacroAux (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ
          (Comp.query (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) g (.var .zero))))
      (fun ρ y => A (.inr (.inr g)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod g) y)
      (97 * Lq + dfTightChalWeight w capTag g) := by
  cases g <;>
  · exact sessOK_callQueryVar (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt)
      (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ _
      (QPre := dfTightQPre Lq _)
      (QPost := fun x _ y => A (.inr (.inr _)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod _) y)
      (fun x a hx => dfTightW_le hw64 hw192 hfin capPrim capTag capNat _ Lq x a hx)
      (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

private theorem srcOK_simTransmitDF (idOf : Party → IdentityKey) {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.tr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr SMTagDF.tr)) x y)
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    (hCt : ∀ x c, A (.inr (.inr SMTagDF.tr)) x (some (toDenSM ℓ Pt .ct c)) → CtOK c)
    {q qep qFuel k Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep capNat)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ ((SmDFIface ℓ Pt).dom .tr))
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ → (Ty.prod ((SmDFIface ℓ Pt).cod .tr) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      MsgOK (ρs.get va).2.1 ∧
      dfTightQPre Lq .tr (ToVal ((SmDFIface ℓ Pt).dom .tr) ((ρs.get va).1, (ρs.get va).2.1, none)) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      A (.inr (.inr SMTagDF.tr))
        (((ρs.get va).1, toDenSM ℓ Pt .msg (ρs.get va).2.1, none) : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
        (v.1.map (toDenSM ℓ Pt .ct) : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote) → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simTransmitC'DFPaper 3 qep (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (97 * Lq + dfTightChalWeight w capTag .tr) := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  unfold simTransmitC'DFPaper
  refine dfConseq ?_ (show 0 + ((0 + (97 * Lq + dfTightChalWeight w capTag .tr)) + (0 + (0 + 0))) ≤ _ by omega)
  refine SrcOK.bind_src (Sa := fun _ ρs x => x = (ρs.get vs, ρs.get va))
    (dfRet0 idOf rfl (fun a ρ h => ⟨(hR a ρ h).1, ⟨trivial, trivial⟩⟩) fun _ _ _ => rfl) ?_
  refine SrcOK.bind_src
    (Sa := fun _ (ρ₁ : Env (.prod MirT ((SmDFIface ℓ Pt).dom .tr) :: Γ)) (y : Option (Fig8C Pt)) =>
      A (.inr (.inr SMTagDF.tr))
        (((envHd ρ₁).2.1, toDenSM ℓ Pt .msg (envHd ρ₁).2.2.1, none) : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
        (y.map (toDenSM ℓ Pt .ct)))
    (SrcOK.query_src L .tr
      (QPost := fun x _ y => A (.inr (.inr SMTagDF.tr)) x y ∧ ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr) y)
      (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1).1, ⟨trivial, trivial, trivial⟩⟩)
      (queryCert_tight hw64 hw192 hfin capPrim capTag capNat .tr hAimp _ Lq)
      (fun a ρ₁ ⟨h, hv⟩ => by rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv; exact (hR a ρ h).2.2.2)
      (fun _ ρ₁ y _ hy => by
        rcases ρ₁ with _ | ⟨_, _⟩; obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmDFIface ℓ Pt).cod .tr) y
        exact ⟨v, rfl, by simpa [Expr.eval, Expr.v0, Env.get, envHd, toVal] using hy.1⟩)) ?_
  refine SrcOK.caseOpt_src L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1).1, trivial⟩) ?_ ?_
  · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1).1, ⟨trivial, trivial⟩⟩)
      fun a ρ₂ ⟨⟨⟨h, hv⟩, hA⟩, hnone⟩ => by
        rcases ρ₂ with _ | ⟨o, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv; obtain rfl : o = none := hnone
        obtain ⟨_, ⟨st, hst, hreach⟩, _, _⟩ := hR a ρ h
        exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) hA) (Nat.zero_le _)
  · refine SrcOK.caseOpt_src L
      (dfLeaf0 idOf _ (opsAll_mEpMgmtE _ 3 qep _ _ _ rfl rfl rfl) fun a ρ₃ ⟨⟨⟨h, hv⟩, _⟩, _⟩ => by
        rcases ρ₃ with _ | ⟨ct, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
        obtain ⟨haux, ⟨st, hst, hreach⟩, _, _⟩ := hR a ρ h
        exact ⟨haux, srcFitsW_mEpMgmtE hst (hReg.fits_le hqF hreach) hReg.hΔ hReg.h2 hReg.hqep trivial trivial trivial⟩) ?_ ?_
    · refine dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1.1).1, ⟨trivial, trivial⟩⟩)
        fun a ρ₃ ⟨⟨⟨⟨h, hv⟩, hA⟩, hsome⟩, _⟩ => by
          rcases ρ₃ with _ | ⟨ct, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain rfl : o = some ct := hsome; obtain ⟨_, ⟨st, hst, hreach⟩, _, _⟩ := hR a ρ h
          exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) hA
    · refine dfRet0 idOf (by
          simp only [opsAll, Bool.and_eq_true]
          exact ⟨rfl, opsAll_mRecordE _ 3 _ _ _ _ rfl rfl
            (by simp only [opsAll, Bool.and_eq_true]; exact ⟨⟨rfl, opsAll_pGet _ _ _ rfl rfl,
              opsAll_pGet _ _ _ rfl rfl, trivial⟩, rfl, rfl⟩) rfl⟩)
        (fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, _⟩, _⟩, hep⟩ => by
          rcases ρ₄ with _ | ⟨s₁, _ | ⟨ct, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨haux, ⟨st, hst, hreach⟩, _, _⟩ := hR a ρ h; simp only [envHd, envTl] at hep
          obtain ⟨st₁, hs₁, rfl⟩ := epMgmt_some_of_eval (eS := .fst .v2) (by simpa [Expr.eval, Expr.v2, Env.get] using hst) hep
          have hr₁ := hreach.epMgmt hs₁
          refine ⟨haux, trivial, srcFitsW_mRecordE rfl (hReg.fits_le hqF hr₁) hReg.hΔ trivial trivial
            ⟨⟨trivial, srcFitsW_pGet trivial trivial, ⟨srcFitsW_pGet trivial trivial, fits_mono' (by omega) hReg.h2, ?_⟩⟩,
              trivial, trivial⟩ trivial⟩
          change Fits w ((pGet (mIdx (.v0 (O := fig8SmOpsShallow ℓ Pt))) (.fst (.snd .v3))).eval _ + 1)
          rw [mIdx_pGet_eval rfl]; exact hReg.idx_succ_fits hqF hr₁ _)
        fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, hA⟩, hsome⟩, hep⟩ => by
          rcases ρ₄ with _ | ⟨s₁, _ | ⟨ct, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain rfl : o = some ct := hsome; obtain ⟨_, ⟨st, hst, hreach⟩, hm, _⟩ := hR a ρ h
          simp only [envHd, envTl] at hep
          obtain ⟨st₁, hs₁, rfl⟩ := epMgmt_some_of_eval (eS := .fst .v2) (by simpa [Expr.eval, Expr.v2, Env.get] using hst) hep
          set P := partyDec (ρ.get va).1
          let rec₀ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, st₁.epoch P, st₁.idx P + 1⟩, (ρ.get va).2.1, ct⟩
          refine hS a ρ _ (st₁.record 3 P () rec₀ false) h ?_ (hreach.record hs₁ hm (hCt _ ct hA)) hA
          refine mRecordE_eval 3 (.v0 (O := fig8SmOpsShallow ℓ Pt)) (.fst (.snd .v3)) _ (.bool false)
            _ st₁ P rec₀ rfl (partyEnc_partyDec _).symm ?_
          have hp : (ρ.get va).1 = partyEnc P := (partyEnc_partyDec _).symm
          cases hP : P <;> simp [rec₀, recEnc, posEnc, mEpoch, mIdx, pGet, mirrorEnc,
            CryptoGames.SM.gsEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v3, hp, hP, partyEnc]

private theorem srcOK_simChallDF (idOf : Party → IdentityKey) {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.tr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr SMTagDF.tr)) x y)
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    (hCt : ∀ x c, A (.inr (.inr SMTagDF.tr)) x (some (toDenSM ℓ Pt .ct c)) → CtOK c)
    {q qep qFuel k Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep capNat)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ ((SmDFIface ℓ Pt).dom .ch))
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ → (Ty.prod ((SmDFIface ℓ Pt).cod .ch) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      ∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st ∧
        MsgOK (if st.b then (ρs.get va).2.2.1 else (ρs.get va).2.1) ∧
        dfTightQPre Lq .tr (ToVal ((SmDFIface ℓ Pt).dom .tr)
          ((ρs.get va).1, (if st.b then (ρs.get va).2.2.1 else (ρs.get va).2.1), none)) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      (v.1 = none ∨ ∃ (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote),
        y = v.1.map (toDenSM ℓ Pt .ct) ∧ A (.inr (.inr SMTagDF.tr)) x y) → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simChallC'DFPaper 3 qep (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (97 * Lq + dfTightChalWeight w capTag .tr) := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  unfold simChallC'DFPaper
  refine dfConseq ?_ (show 0 + (0 + (0 + ((0 + (97 * Lq + dfTightChalWeight w capTag .tr)) + (0 + 0)))) ≤ _ by omega)
  refine SrcOK.bind_src (Sa := fun _ ρs x => x = (ρs.get vs, ρs.get va))
    (dfRet0 idOf rfl (fun a ρ h => ⟨(hR a ρ h).1, ⟨trivial, trivial⟩⟩) fun _ _ _ => rfl) ?_
  refine SrcOK.caseOpt_src L
    (dfLeaf0 idOf _ rfl fun a ρ₁ ⟨h, hv⟩ => by
      rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv
      obtain ⟨haux, st, hst, hreach, _, _⟩ := hR a ρ h
      exact ⟨haux, srcFitsW_mEpMgmtE hst (hReg.fits_le hqF hreach) hReg.hΔ hReg.h2 hReg.hqep trivial trivial trivial⟩) ?_ ?_
  · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1).1, ⟨trivial, trivial⟩⟩)
      fun a ρ₁ ⟨⟨h, hv⟩, _⟩ => by
        rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv
        obtain ⟨_, st, hst, hreach, _, _⟩ := hR a ρ h
        exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) (Or.inl rfl)) (Nat.zero_le _)
  · refine SrcOK.ite_src L
      (dfLeaf0 idOf _ rfl fun a ρ₂ ⟨⟨h, hv⟩, hep⟩ => by
        rcases ρ₂ with _ | ⟨s₁, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
        obtain ⟨haux, st, hst, hreach, _, _⟩ := hR a ρ h; simp only [envHd, envTl] at hep
        obtain ⟨st₁, hs₁, rfl⟩ := epMgmt_some_of_eval (eS := .fst .v0) (by simpa [Expr.eval, Expr.v0, Env.get] using hst) hep
        exact ⟨haux, srcFitsW_mSafeChE rfl (hReg.fits_le hqF (hreach.epMgmt hs₁)) hReg.hΔ trivial trivial⟩) ?_ ?_
    · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1).1, ⟨trivial, trivial⟩⟩)
        fun a ρ₂ ⟨⟨⟨h, hv⟩, _⟩, _⟩ => by
          rcases ρ₂ with _ | ⟨_, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨_, st, hst, hreach, _, _⟩ := hR a ρ h
          exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) (Or.inl rfl)) (Nat.zero_le _)
    · refine SrcOK.bind_src
        (Sa := fun _ (_ : Env (MirT :: .prod MirT ((SmDFIface ℓ Pt).dom .ch) :: Γ)) (optC : Option (Fig8C Pt)) =>
          ∃ x, A (.inr (.inr SMTagDF.tr)) x (optC.map (toDenSM ℓ Pt .ct)))
        (SrcOK.query_src L .tr
          (QPost := fun x _ y => A (.inr (.inr SMTagDF.tr)) x y ∧ ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr) y)
          (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1.1).1, ⟨trivial, srcFitsW_ite_of trivial trivial trivial, trivial⟩⟩)
          (queryCert_tight hw64 hw192 hfin capPrim capTag capNat .tr hAimp _ Lq)
          (fun a ρ₂ ⟨⟨⟨h, hv⟩, _⟩, _⟩ => by
            rcases ρ₂ with _ | ⟨_, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain ⟨_, st, hst, _, _, hq⟩ := hR a ρ h; convert hq using 2
            simp only [Expr.eval, Expr.v1, mB, Env.get_cons_zero, Env.get_cons_succ, hst]; rfl)
          (fun _ _ y _ hy => by
            obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmDFIface ℓ Pt).cod .tr) y; exact ⟨v, rfl, _, hy.1⟩)) ?_
      refine SrcOK.caseOpt_src L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1.1.1).1, trivial⟩) ?_ ?_
      · refine dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1.1.1).1, ⟨trivial, trivial⟩⟩)
          fun a ρ₃ ⟨⟨⟨⟨⟨h, hv⟩, _⟩, _⟩, _⟩, _⟩ => by
            rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨v, ρ⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain ⟨_, st, hst, hreach, _, _⟩ := hR a ρ h
            exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) (Or.inl rfl)
      · refine dfRet0 idOf rfl
          (fun a ρ₄ ⟨⟨⟨⟨⟨h, hv⟩, hep⟩, _⟩, _⟩, _⟩ => by
            rcases ρ₄ with _ | ⟨ct, _ | ⟨o, _ | ⟨s₁, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain ⟨haux, st, hst, hreach, _, _⟩ := hR a ρ h; simp only [envHd, envTl] at hep
            obtain ⟨st₁, hs₁, rfl⟩ := epMgmt_some_of_eval (eS := .fst .v0) (by simpa [Expr.eval, Expr.v0, Env.get] using hst) hep
            have hr₁ := hreach.epMgmt hs₁
            exact ⟨haux, trivial, srcFitsW_mRecordE rfl (hReg.fits_le hqF hr₁) hReg.hΔ trivial trivial
              ⟨⟨trivial, srcFitsW_pGet trivial trivial, ⟨srcFitsW_pGet trivial trivial, fits_mono' (by omega) hReg.h2,
                fits_pGet_succ (show (mIdx (.var _)).eval _ = (st₁.idx .A, st₁.idx .B) by simp [mIdx, Expr.eval, mirrorEnc, CryptoGames.SM.gsEnc])
                  (hReg.idx_succ_fits hqF hr₁ .A) (hReg.idx_succ_fits hqF hr₁ .B)⟩⟩,
                srcFitsW_ite_of trivial trivial trivial, trivial⟩ trivial⟩)
          fun a ρ₄ ⟨⟨⟨⟨⟨h, hv⟩, hep⟩, _⟩, x, hA⟩, hopt⟩ => by
            rcases ρ₄ with _ | ⟨ct, _ | ⟨o, _ | ⟨s₁, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain rfl : o = some ct := hopt; obtain ⟨_, st, hst, hreach, hMsg, _⟩ := hR a ρ h
            simp only [envHd, envTl] at hep
            obtain ⟨st₁, hs₁, rfl⟩ := epMgmt_some_of_eval (eS := .fst .v0) (by simpa [Expr.eval, Expr.v0, Env.get] using hst) hep
            set P := partyDec (ρ.get va).1
            let mb := if st.b then (ρ.get va).2.2.1 else (ρ.get va).2.1
            let rec₀ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, st₁.epoch P, st₁.idx P + 1⟩, mb, ct⟩
            refine hS a ρ _ (st₁.record 3 P () rec₀ true) h ?_ (hreach.record hs₁ hMsg (hCt x ct hA)) (Or.inr ⟨x, _, rfl, hA⟩)
            refine mRecordE_eval 3 _ _ _ (.bool true) _ st₁ P rec₀ rfl (partyEnc_partyDec _).symm ?_
            have hp : (ρ.get va).1 = partyEnc P := (partyEnc_partyDec _).symm
            cases hP : P <;> simp [rec₀, mb, recEnc, posEnc, pGet, mEpoch, mIdx, mB, hst, hp, hP,
              partyEnc, mirrorEnc, CryptoGames.SM.gsEnc, Expr.eval, Expr.v0, Expr.v2, Expr.v3]

private theorem srcOK_simAcceptDF_core (idOf : Party → IdentityKey) {q qep qFuel k Bq : ℕ}
    {payloadT : Ty (SmSrcSig ℓ Pt)} {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    (hReg : MirrorRegimeAt w (q + 2) qep capNat) (hqF : qFuel ≤ q + 2)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ (.prod .bool payloadT))
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (Sq : (SmAuxT ℓ Pt).denote → Env (.prod MirT (.prod .bool payloadT) :: Γ) → (Ty.opt (SmDFRrT ℓ Pt) : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ → (Ty.prod (.opt (SmDFRrT ℓ Pt)) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (qComp : Comp (fig8SmOpsShallow ℓ Pt) (SmDFIface ℓ Pt) (.prod MirT (.prod .bool payloadT) :: Γ) (.opt (SmDFRrT ℓ Pt)))
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      ∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st)
    (hqComp : SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux ρ₁ => R aux (envTl ρ₁) ∧ envHd ρ₁ = ((envTl ρ₁).get vs, (envTl ρ₁).get va)))
      qComp
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux ρ₁ => R aux (envTl ρ₁) ∧ envHd ρ₁ = ((envTl ρ₁).get vs, (envTl ρ₁).get va))
        (fun aux ρ₁ optRr => Sq aux ρ₁ optRr ∧ ∀ t i m, optRr = some (.inr (t, i, m)) → t ≤ capNat ∧ i ≤ capNat)) Bq)
    (hS : ∀ aux ρs optRr st' v, R aux ρs → Sq aux (.cons (ρs.get vs, ρs.get va) ρs) optRr →
      v.1 = optRr → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (Comp.bind (.ret (.pair (.var vs) (.var va)))
        (Comp.bind qComp
          (.caseOpt (.var .zero)
            (.ret (.pair .none (.fst (.var (.succ .zero)))))
            (.caseSum (.var .zero)
              (.ret (.pair (.some (.inl .unit)) (.fst (.var (.succ (.succ (.succ .zero)))))))
              (.ret (.pair (.some (.inr (.var .zero)))
                (mAcceptE qFuel (.fst (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
                  (.pair (otherE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))
                    (.pair (.fst (.var .zero)) (.fst (.snd (.var .zero))))))))))))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) Bq := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  refine dfConseq ?_ (show 0 + (Bq + (0 + (0 + 0))) ≤ _ by omega)
  refine SrcOK.bind_src (Sa := fun _ ρs v => v = (ρs.get vs, ρs.get va))
    (dfRet0 idOf rfl (fun a ρ h => ⟨(hR a ρ h).1, ⟨trivial, trivial⟩⟩) fun _ _ _ => rfl) ?_
  refine SrcOK.bind_src hqComp ?_
  refine SrcOK.caseOpt_src L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1).1, trivial⟩) ?_ ?_
  · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1).1, ⟨trivial, trivial⟩⟩)
      fun a ρ₂ ⟨⟨⟨h, hv⟩, hSq, _⟩, hopt⟩ => by
        rcases ρ₂ with _ | ⟨optRr, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
        obtain ⟨_, st, hst, hreach⟩ := hR a ρ h
        exact hS a ρ optRr st _ h hSq (Eq.symm hopt) hst (hreach.mono (Nat.le_succ k))) (Nat.zero_le _)
  · refine SrcOK.caseSum_src L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1.1).1, trivial⟩) ?_ ?_
    · refine dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1.1).1, ⟨trivial, trivial⟩⟩)
        fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, hSq, _⟩, hopt⟩, hrr⟩ => by
          rcases ρ₄ with _ | ⟨u, _ | ⟨rr, _ | ⟨optRr, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv; cases u
          obtain ⟨_, st, hst, hreach⟩ := hR a ρ h
          exact hS a ρ optRr st _ h hSq
            (Eq.symm ((show optRr = some rr from hopt).trans (congrArg some (show rr = .inl () from hrr))))
            hst (hreach.mono (Nat.le_succ k))
    · refine dfRet0 idOf rfl
        (fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, _⟩, _⟩, _⟩ => by
          rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨haux, st, hst, hreach⟩ := hR a ρ h
          exact ⟨haux, trivial, srcFitsW_mAcceptE hst (hReg.fits_le hqF hreach) (fits_mono' hqF hReg.hK) trivial trivial ⟨trivial, trivial, trivial⟩⟩)
        fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, hSq, hbd⟩, hopt⟩, hrr⟩ => by
          rcases ρ₄ with _ | ⟨⟨t', i', m⟩, _ | ⟨rr, _ | ⟨optRr, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨_, st, hst, hreach⟩ := hR a ρ h
          have heq : optRr = some (.inr (t', i', m)) :=
            (show optRr = some rr from hopt).trans (congrArg some (show rr = .inr _ from hrr))
          have ⟨ht, hi⟩ := hbd t' i' m heq; set P := partyDec (ρ.get va).1; let pos₀ : Pos := ⟨P.other, t', i'⟩
          refine hS a ρ optRr ({ st with comp := st.comp.take qFuel }.accept P () pos₀) _ h hSq heq.symm ?_
            (hreach.accept_take P pos₀ (le_trans ht (le_max_right _ _)) (le_trans hi (le_max_right _ _)))
          refine mAcceptE_eval_trunc qFuel _ _ _ _ st P pos₀ (by have := hreach.trans_le; omega)
            (by have := hreach.chall_le; omega) hst (partyEnc_partyDec _).symm ?_
          simp [posEnc, otherE, P, pos₀, Expr.eval, ← partyEnc_other, partyEnc_partyDec]

private theorem srcOK_simInjectDF (idOf : Party → IdentityKey) {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.ij)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr SMTagDF.ij)) x y)
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {q qep qFuel k Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep capNat)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ ((SmDFIface ℓ Pt).dom .ij))
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod ((SmDFIface ℓ Pt).cod .ij) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre Lq .ij (ToVal ((SmDFIface ℓ Pt).dom .ij) (ρs.get va)) aux)
    (hS : ∀ aux ρs optRr st' v, R aux ρs →
      A (.inr (.inr SMTagDF.ij)) (ToVal ((SmDFIface ℓ Pt).dom .ij) (ρs.get va))
        (ToVal ((SmDFIface ℓ Pt).cod .ij) optRr) →
      v.1 = optRr → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simInjectCDF qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (97 * Lq + dfTightChalWeight w capTag .ij) := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  unfold simInjectCDF
  refine srcOK_simAcceptDF_core hw64 hw192 hfin capPrim capTag capNat (MsgOK := MsgOK) (CtOK := CtOK)
    (k := k) idOf hReg hqF vs va R
    (fun _ ρ₁ optRr => A (.inr (.inr SMTagDF.ij)) (ToVal ((SmDFIface ℓ Pt).dom .ij) (envHd ρ₁).2)
      (ToVal ((SmDFIface ℓ Pt).cod .ij) optRr))
    S (.query (I := SmDFIface ℓ Pt) .ij (.snd (.var .zero)))
    (fun a ρ h => ⟨(hR a ρ h).1, (hR a ρ h).2.1⟩) ?_ hS
  refine (SrcOK.query_src L .ij
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.ij)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .ij) y)
    (dfLeaf0 idOf (.snd (.var .zero)) rfl fun a _ h => ⟨(hR a _ h.1).1, by simp [srcFitsW]⟩)
    (queryCert_tight hw64 hw192 hfin capPrim capTag capNat .ij hAimp _ Lq)
    (fun a ρ₁ ⟨h, hv⟩ => by rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv; exact (hR a ρ h).2.2)
    (fun _ ρ₁ y _ hy => by
      rcases ρ₁ with _ | ⟨_, _⟩; obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmDFIface ℓ Pt).cod .ij) y
      refine ⟨v, rfl, by simpa [Expr.eval, Expr.v0, Env.get, envHd, toVal] using hy.1, ?_⟩
      rintro ti ii m rfl; have hN := (hAimp _ _ hy.1).2.2
      simp only [toVal, Option.map_some, Sum.map_inr] at hN
      exact ⟨Nat.lt_succ_iff.mp hN.1, Nat.lt_succ_iff.mp hN.2.1⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

private theorem srcOK_simDeliverForgeDF (idOf : Party → IdentityKey) {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.df)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr SMTagDF.df)) x y)
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {q qep qFuel k Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep capNat)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ ((SmDFIface ℓ Pt).dom .df))
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod ((SmDFIface ℓ Pt).cod .df) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre Lq .df (ToVal ((SmDFIface ℓ Pt).dom .df) (ρs.get va)) aux)
    (hS : ∀ aux ρs optRr st' v, R aux ρs →
      A (.inr (.inr SMTagDF.df)) (ToVal ((SmDFIface ℓ Pt).dom .df) (ρs.get va))
        (ToVal ((SmDFIface ℓ Pt).cod .df) optRr) →
      v.1 = optRr → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simDeliverForgeCDF qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (97 * Lq + dfTightChalWeight w capTag .df) := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  unfold simDeliverForgeCDF
  refine srcOK_simAcceptDF_core hw64 hw192 hfin capPrim capTag capNat (MsgOK := MsgOK) (CtOK := CtOK)
    (k := k) idOf hReg hqF vs va R
    (fun _ ρ₁ optRr => A (.inr (.inr SMTagDF.df)) (ToVal ((SmDFIface ℓ Pt).dom .df) (envHd ρ₁).2)
      (ToVal ((SmDFIface ℓ Pt).cod .df) optRr))
    S (.query (I := SmDFIface ℓ Pt) .df (.snd (.var .zero)))
    (fun a ρ h => ⟨(hR a ρ h).1, (hR a ρ h).2.1⟩) ?_ hS
  refine (SrcOK.query_src L .df
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.df)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .df) y)
    (dfLeaf0 idOf (.snd (.var .zero)) rfl fun a _ h => ⟨(hR a _ h.1).1, by simp [srcFitsW]⟩)
    (queryCert_tight hw64 hw192 hfin capPrim capTag capNat .df hAimp _ Lq)
    (fun a ρ₁ ⟨h, hv⟩ => by rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv; exact (hR a ρ h).2.2)
    (fun _ ρ₁ y _ hy => by
      rcases ρ₁ with _ | ⟨_, _⟩; obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmDFIface ℓ Pt).cod .df) y
      refine ⟨v, rfl, by simpa [Expr.eval, Expr.v0, Env.get, envHd, toVal] using hy.1, ?_⟩
      rintro ti ii m rfl; have hN := (hAimp _ _ hy.1).2.2
      simp only [toVal, Option.map_some, Sum.map_inr] at hN
      exact ⟨Nat.lt_succ_iff.mp hN.1, Nat.lt_succ_iff.mp hN.2.1⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

private theorem srcOK_simDeliverDF (idOf : Party → IdentityKey) {cap : ℕ} (capCt : ℕ)
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.dl)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr SMTagDF.dl)) x y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    (hCtLen : ∀ c, CtOK c → (BitCodec.encode c).length ≤ capCt)
    {q qep qFuel k Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep capNat)
    (hFitIO : Fits w (16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5)))
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ ((SmDFIface ℓ Pt).dom .dl))
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ → (Ty.prod ((SmDFIface ℓ Pt).cod .dl) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre Lq .dl (ToVal ((SmDFIface ℓ Pt).dom .dl) (ρs.get va)) aux)
    (hS : ∀ aux ρs v st' rr₀, R aux ρs → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      A (.inr (.inr SMTagDF.dl)) (((ρs.get va).1, toDenSM ℓ Pt .ct (ρs.get va).2) : ((fig8SmIfaceDF ℓ Pt).dom .dl).denote)
        (ToVal ((SmDFIface ℓ Pt).cod .dl) rr₀) →
      (v.1 = rr₀ ∨ ∃ t' i' m, rr₀ = some (.inr (t', i', m)) ∧ v.1 = some (.inr (t', i', none))) → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simDeliverCDF qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S)
      (97 * Lq + dfTightChalWeight w capTag .dl +
        qFuel * (deliverPtEqBound (ptBitsOf Pt) capPrim w + deliverLctEqBound capCt w)) := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  let qc := dfSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 capPrim capTag capNat
  let Bq := 97 * Lq + dfTightChalWeight w capTag .dl
  let Bpt := deliverPtEqBound (ptBitsOf Pt) capPrim w
  let Blct := deliverLctEqBound capCt w; let Bs := qFuel * (Bpt + Blct)
  have hKq : Fits w qFuel := fits_mono' hqF hReg.hK
  have hConstFit : Fits w (16 * w * (4 + 1)) := by
    change 16 * w * 5 < 2 ^ w; exact lt_of_lt_of_le (by omega) (by bound_solve : 2 ^ 64 ≤ 2 ^ w)
  unfold simDeliverCDF
  refine dfConseq ?_ (show 0 + ((0 + Bq) + (0 + (0 + (Bs + 0)))) ≤ Bq + Bs by omega)
  refine SrcOK.bind_src (Sa := fun _ ρs x => x = (ρs.get vs, ρs.get va))
    (dfRet0 idOf rfl (fun a ρ h => ⟨(hR a ρ h).1, ⟨trivial, trivial⟩⟩) fun _ _ _ => rfl) ?_
  refine SrcOK.bind_src
    (Sa := fun _ (ρ₁ : Env (.prod MirT ((SmDFIface ℓ Pt).dom .dl) :: Γ)) (y : ((SmDFIface ℓ Pt).cod .dl).denote) =>
      A (.inr (.inr SMTagDF.dl)) (((envHd ρ₁).2.1, toDenSM ℓ Pt .ct (envHd ρ₁).2.2) : ((fig8SmIfaceDF ℓ Pt).dom .dl).denote)
        (ToVal ((SmDFIface ℓ Pt).cod .dl) y))
    (SrcOK.query_src L .dl
      (QPost := fun x _ y => A (.inr (.inr SMTagDF.dl)) x y ∧ ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .dl) y)
      (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1).1, trivial⟩)
      (queryCert_tight hw64 hw192 hfin capPrim capTag capNat .dl hAimp _ Lq)
      (fun a ρ₁ ⟨h, hv⟩ => by rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv; exact (hR a ρ h).2.2)
      (fun _ ρ₁ y _ hy => by
        rcases ρ₁ with _ | ⟨_, _⟩; obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmDFIface ℓ Pt).cod .dl) y
        exact ⟨v, rfl, by simpa [Expr.eval, Expr.v0, Env.get, envHd, toVal] using hy.1⟩)) ?_
  refine SrcOK.caseOpt_src (Bb := 0 + (Bs + 0)) L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1).1, trivial⟩) ?_ ?_
  · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1).1, ⟨trivial, trivial⟩⟩)
      fun a ρ₂ ⟨⟨⟨h, hv⟩, hA⟩, hnone⟩ => by
        rcases ρ₂ with _ | ⟨o, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv; obtain rfl : o = none := hnone
        obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
        exact hS a ρ _ st none h hst (hreach.mono (Nat.le_succ k)) hA (Or.inl rfl)) (Nat.zero_le _)
  · refine SrcOK.caseSum_src (Be := 0) (Bb := Bs + 0) L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1.1).1, trivial⟩) ?_ ?_
    · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1.1).1, ⟨trivial, trivial⟩⟩)
        fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, hA⟩, hsome⟩, hrr⟩ => by
          rcases ρ₄ with _ | ⟨u, _ | ⟨rr, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv; cases u
          obtain rfl : o = some rr := hsome; obtain rfl : rr = .inl () := hrr
          obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
          exact hS a ρ _ st (some (.inl ())) h hst (hreach.mono (Nat.le_succ k)) hA (Or.inl rfl)) (Nat.zero_le _)
    · let stOf : Env ((.prod .nat (.prod .nat (.opt (.base CryptoGames.SM.SMSort.msg))) : Ty (SmSrcSig ℓ Pt)) ::
          SmDFRrT ℓ Pt :: .opt (SmDFRrT ℓ Pt) :: .prod MirT ((SmDFIface ℓ Pt).dom .dl) :: Γ) →
          CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
        fun ρ₄ => mirrorDec (ρ₄.get (.succ (.succ (.succ .zero)))).1
      refine srcOK_caseOpt_mInTransitE (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (I₁ := SmDFIface ℓ Pt)
        (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A) (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W)
        (MBun).sampMacro (MBun).queryMacro (Kc := qFuel) (M_len := qFuel) (BptEq := Bpt) (Blct := Blct)
        (Bb := 0) (B₀ := capNat) (qep := qep) (qFuel := qFuel) (k := k + 1) (MsgOK := MsgOK) (CtOK := CtOK)
        (.fst (.var (.succ (.succ (.succ .zero))))) (otherE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))
        (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) _ _ stOf hKq
        (fun ⟨p₁, p₂⟩ => tightW_q_ptEq_le (fig8SmDFWireBij ℓ Pt) hw64 hw192 hw0 RAMMacros.none hfin qc hPt p₁ p₂ le_rfl)
        rfl rfl rfl ?_ ?_ ?_
      · intro a ρ₄ ⟨⟨⟨⟨h, hv⟩, _⟩, _⟩, _⟩
        rcases ρ₄ with _ | ⟨tim, _ | ⟨rr, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
        obtain ⟨_, ⟨st, hst, hreach⟩, hqpre⟩ := hR a ρ h
        have hstOf : stOf (.cons tim (.cons rr (.cons o (.cons (ρ.get vs, ρ.get va) ρ)))) = st := by
          dsimp only [stOf, Env.get]; rw [hst]; simp
        rw [hstOf]
        refine ⟨by rw [← hst]; rfl,
          by simp [compilePureAuxExpr, exprFitsW], by simp [compilePureAuxExpr, exprWork],
          by simp [otherE, compilePureAuxExpr, exprFitsW], by simp [otherE, compilePureAuxExpr, exprWork],
          by simp [compilePureAuxExpr, exprFitsW], by simp [compilePureAuxExpr, exprWork],
          hreach, by rw [List.length_take]; exact Nat.min_le_left _ _, fun r₀ hr₀ => ?_⟩
        have hb1 := (fig8Ct_bytes_len_le_encode (ℓ := ℓ) r₀.ct).trans (hCtLen r₀.ct (hreach.trans_ok r₀ hr₀).2.2.2)
        have hL : (toDenSM ℓ Pt .ct r₀.ct).2.2.1.1.length ≤ capCt / 9 := by omega
        have hc := fig8Ct_bytes_len_le_of_dlQPre (ρ.get va).1 (ρ.get va).2 hqpre
        have hwork := exprWork_lctEqBody_sessDynKit_le (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt)
          (hw64 := hw64) (hw192 := hw192) RAMMacros.none hfin qc
          (toDenSM ℓ Pt .ct r₀.ct) (toDenSM ℓ Pt .ct (ρ.get va).2) a hL
        simp only [liftReX, lctEqBody, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
          Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE, exprWork, Expr.eval, Env.get,
          Nat.add_zero, Nat.zero_add] at hwork
        change LctEqOK hw0 _ (toDenSM ℓ Pt .ct r₀.ct) (toDenSM ℓ Pt .ct (ρ.get va).2) Blct
        refine ⟨?_, hConstFit, hConstFit, by dsimp only [Blct, deliverLctEqBound]; linarith⟩
        change 16 * w * ((1 + (((toDenSM ℓ Pt .ct r₀.ct).2.2.1.1.length + 31) / 32 + 1) +
          (((toDenSM ℓ Pt .ct (ρ.get va).2).2.2.1.1.length + 31) / 32 + 1)) + 1 + 1) < 2 ^ w
        exact fits_mono' (Nat.mul_le_mul_left (16 * w) (by omega)) hFitIO
      · refine dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1.1).1, ⟨trivial, trivial⟩⟩)
          fun a ρ₄ ⟨⟨⟨⟨h, hv⟩, hA⟩, hsome⟩, hrr⟩ => by
            rcases ρ₄ with _ | ⟨tim, _ | ⟨rr, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain rfl : o = some rr := hsome; obtain rfl : rr = .inr tim := hrr
            obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
            exact hS a ρ _ st (some (.inr tim)) h hst (hreach.mono (Nat.le_succ k)) hA (Or.inl rfl)
      · refine dfRet0 idOf (by
            simp only [opsAll, Bool.and_eq_true, Bool.and_true]
            exact ⟨⟨rfl, rfl, opsAll_mChallContainsE _ qFuel _ _ rfl rfl, rfl⟩, opsAll_mAcceptE _ qFuel _ _ _ rfl rfl rfl⟩)
          (fun a ρ₅ ⟨⟨⟨⟨⟨h, hv⟩, _⟩, _⟩, _⟩, _⟩ => by
            rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, ρ⟩⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain ⟨haux, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
            exact ⟨haux, ⟨trivial, trivial, srcFitsW_mChallContainsE hKq trivial trivial, by split <;> trivial⟩,
              srcFitsW_mAcceptE hst (hReg.fits_le hqF hreach) hKq trivial trivial trivial⟩)
          fun a ρ₅ ⟨⟨⟨⟨⟨h, hv⟩, hA⟩, hsome⟩, hrr⟩, ⟨r, hrMem, hrEq⟩⟩ => by
            rcases ρ₅ with _ | ⟨rEnc, _ | ⟨tim, _ | ⟨rr, _ | ⟨o, _ | ⟨v, ρ⟩⟩⟩⟩⟩; simp only [envHd, envTl] at hv; subst hv
            obtain rfl : o = some rr := hsome; obtain rfl : rr = .inr tim := hrr; subst hrEq
            obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
            have hstOf : stOf (.cons tim (.cons (.inr tim) (.cons (some (.inr tim)) (.cons (ρ.get vs, ρ.get va) ρ)))) = st := by
              dsimp only [stOf, Env.get]; rw [hst]; simp
            simp only [envTl] at hrMem; change r ∈ (stOf _).trans at hrMem; rw [hstOf] at hrMem
            set P := partyDec (ρ.get va).1; have hrOK := hreach.trans_ok r hrMem
            refine hS a ρ _ ({ st with comp := st.comp.take qFuel }.accept P () r.pos) (some (.inr tim)) h ?_
              (hreach.accept_take P r.pos (le_trans hrOK.1 (le_max_left _ _)) (le_trans hrOK.2.1 (le_max_left _ _))) hA ?_
            · exact mAcceptE_eval_trunc qFuel _ _ _ _ st P r.pos (by have := hreach.trans_le; omega)
                (by have := hreach.chall_le; omega) hst (partyEnc_partyDec _).symm rfl
            · dsimp only [Expr.eval, Expr.v1, Expr.v4, Env.get, recPos]
              split; exact Or.inr ⟨tim.1, tim.2.1, tim.2.2, rfl, rfl⟩; exact Or.inl rfl

private theorem srcOK_simCorrDF (idOf : Party → IdentityKey) {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.cr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w cap capNat (.inr (.inr SMTagDF.cr)) x y)
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {q qep qFuel k Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep capNat)
    {Γ : List (Ty (SmSrcSig ℓ Pt))} (vs : Var Γ MirT) (va : Var Γ .bool)
    (R : (SmAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (SmAuxT ℓ Pt).denote → Env Γ → (Ty.prod ((SmDFIface ℓ Pt).cod .cr) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre (ℓ := ℓ) (Pt := Pt) Lq .cr (ρs.get va) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      (v.1 = none ∨ A (.inr (.inr SMTagDF.cr)) (ρs.get va) (ToVal ((SmDFIface ℓ Pt).cod .cr) v.1)) → S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simCorrCDFPaper qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (97 * Lq + dfTightChalWeight w capTag .cr) := by
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  unfold simCorrCDFPaper
  refine dfConseq ?_ (show 0 + (0 + ((0 + (97 * Lq + dfTightChalWeight w capTag .cr)) + (0 + 0))) ≤ _ by omega)
  refine SrcOK.bind_src (Sa := fun _ ρs v => v = (ρs.get vs, ρs.get va))
    (dfRet0 idOf rfl (fun a ρ h => ⟨(hR a ρ h).1, ⟨trivial, trivial⟩⟩) fun _ _ _ => rfl) ?_
  refine SrcOK.ite_src L
    (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1).1, srcFitsW_mCorrAllowedPaperE (fits_mono' hqF hReg.hK) trivial trivial⟩) ?_ ?_
  · refine dfConseq (dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1).1, ⟨trivial, trivial⟩⟩)
      fun a ρ₁ ⟨⟨h, hv⟩, _⟩ => by
        rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv
        obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
        exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) (Or.inl rfl)) (Nat.zero_le _)
  · refine SrcOK.bind_src
      (Sa := fun _ (ρ₁ : Env (.prod MirT .bool :: Γ)) (res : ((SmDFIface ℓ Pt).cod .cr).denote) =>
        A (.inr (.inr SMTagDF.cr)) (envHd ρ₁).2 (ToVal ((SmDFIface ℓ Pt).cod .cr) res))
      (SrcOK.query_src L .cr
        (QPost := fun x _ y => A (.inr (.inr SMTagDF.cr)) x y ∧ ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .cr) y)
        (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1).1, trivial⟩)
        (queryCert_tight hw64 hw192 hfin capPrim capTag capNat .cr hAimp _ Lq)
        (fun a ρ₁ ⟨⟨h, hv⟩, _⟩ => by rcases ρ₁ with _ | ⟨v, ρ⟩; simp only [envHd, envTl] at hv; subst hv; exact (hR a ρ h).2.2)
        (fun _ ρ₁ y _ hy => by
          rcases ρ₁ with _ | ⟨_, _⟩; obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmDFIface ℓ Pt).cod .cr) y
          exact ⟨v, rfl, by simpa [Expr.eval, Expr.v0, Env.get, envHd, toVal] using hy.1⟩)) ?_
    refine SrcOK.ite_src L (dfLeaf0 idOf _ rfl fun a _ h => ⟨(hR a _ h.1.1.1).1, ⟨trivial, by split <;> trivial⟩⟩) ?_ ?_
    · refine dfRet0 idOf rfl
        (fun a ρ₂ ⟨⟨⟨⟨h, hv⟩, _⟩, _⟩, _⟩ => by
          rcases ρ₂ with _ | ⟨_, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨haux, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
          exact ⟨haux, trivial, srcFitsW_mAfterCorrE hst (hReg.fits_le hqF hreach) (fits_mono' hqF hReg.hK) trivial trivial⟩)
        fun a ρ₂ ⟨⟨⟨⟨h, hv⟩, _⟩, hA⟩, _⟩ => by
          rcases ρ₂ with _ | ⟨r, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
          refine hS a ρ _ (st.afterCorr (partyDec (ρ.get va))) h ?_ (hreach.afterCorr _) (Or.inr hA)
          exact mAfterCorrE_eval qFuel (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
            _ st _ (by have := hreach.trans_le; omega) hst (partyEnc_partyDec _).symm
    · refine dfRet0 idOf rfl (fun a _ h => ⟨(hR a _ h.1.1.1.1).1, ⟨trivial, trivial⟩⟩)
        fun a ρ₂ ⟨⟨⟨⟨h, hv⟩, _⟩, hA⟩, _⟩ => by
          rcases ρ₂ with _ | ⟨_, _ | ⟨v, ρ⟩⟩; simp only [envHd, envTl] at hv; subst hv
          obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR a ρ h
          exact hS a ρ _ st h hst (hreach.mono (Nat.le_succ k)) (Or.inr hA)

end Handlers

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptQDF_eval_qenc (t : (Fig8DFG Pt ℓ).Domain) :
    (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil) =
      ToVal (SmDFQ ℓ Pt) (dfToSrcQ t) := by
  rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub₀, m₀⟩, ⟨pub₁, m₁⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) | ⟨p, c₁, c₂⟩)
  · cases r <;> rfl
  · cases r <;> rfl
  all_goals rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_arm :
    (∀ q0 (r : Option (Fig8C Pt)), (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
      (.cons (ToVal (SmDFR ℓ Pt) (.inl (.inl (.inl (.inl (.inl r)))))) (.cons (.inl q0) .nil)) =
        .inl (r.map (toDenSM ℓ Pt .ct))) ∧
    (∀ q1 (r : Option (Fig8C Pt)), (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
      (.cons (ToVal (SmDFR ℓ Pt) (.inl (.inl (.inl (.inl (.inr r)))))) (.cons (.inr (.inl q1)) .nil)) =
        .inl (r.map (toDenSM ℓ Pt .ct))) ∧
    (∀ q2 (r : ((SmDFIface ℓ Pt).cod .dl).denote), (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
      (.cons (ToVal (SmDFR ℓ Pt) (.inl (.inl (.inl (.inr r))))) (.cons (.inr (.inr (.inl q2))) .nil)) =
        .inr (.inl (ToVal ((SmDFIface ℓ Pt).cod .dl) r))) ∧
    (∀ q3 (r : ((SmDFIface ℓ Pt).cod .ij).denote), (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
      (.cons (ToVal (SmDFR ℓ Pt) (.inl (.inl (.inr r)))) (.cons (.inr (.inr (.inr (.inl q3)))) .nil)) =
        .inr (.inl (ToVal ((SmDFIface ℓ Pt).cod .ij) r))) ∧
    (∀ q4 (r : ((SmDFIface ℓ Pt).cod .cr).denote), (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
      (.cons (ToVal (SmDFR ℓ Pt) (.inl (.inr r))) (.cons (.inr (.inr (.inr (.inr (.inl q4))))) .nil)) =
        .inr (.inr (ToVal ((SmDFIface ℓ Pt).cod .cr) r))) ∧
    (∀ q5 (r : ((SmDFIface ℓ Pt).cod .df).denote), (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
      (.cons (ToVal (SmDFR ℓ Pt) (.inr r)) (.cons (.inr (.inr (.inr (.inr (.inr q5))))) .nil)) =
        .inr (.inl (ToVal ((SmDFIface ℓ Pt).cod .df) r))) :=
  ⟨fun _ r => by cases r <;> rfl, fun _ r => by cases r <;> rfl,
   fun _ r => by rcases r with _ | (⟨⟩ | ⟨_, _, _ | _⟩) <;> rfl,
   fun _ r => by rcases r with _ | (⟨⟩ | ⟨_, _, _ | _⟩) <;> rfl,
   fun _ r => by cases r <;> rfl,
   fun _ r => by rcases r with _ | (⟨⟩ | ⟨_, _, _ | _⟩) <;> rfl⟩

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  C K Dh encPt encT decT lam in
private theorem dfBudgets_le {n q xDS : ℕ} (hw192 : w ≤ 192)
    (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS) :
    (97 * (sessSendMaxF8 ℓ + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .tr ≤ xDS) ∧
    (97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .dl ≤
      330 * n + 2 ^ 20 * ℓ + 2 ^ 36 * (q + 2)) ∧
    (97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .ij ≤ xDS) ∧
    (97 * 4 + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .cr ≤ xDS) ∧
    (97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .df ≤ xDS) := by
  dsimp only [sessSendMaxF8, sessQueryMaxF8, dfTightChalWeight, fig8DFAnsCap]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem srcOK_simHandleDF_all6 {n q qep' qFuel k xDS : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (hfin : GsuppFiniteAll (ReI (by omega : 0 < w))
      (dfChalAnsA_at w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat))
    (hPtLe : ptBitsOf Pt ≤ 512) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep' fig8CapNat)
    (hFitIO : Fits w (16 * w *
      ((fig8DFAnsCap ℓ q n .tr / 9 + 31) / 32 + ((sessQueryMaxF8 ℓ n + 1) / 9 + 31) / 32 + 5)))
    (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS)
    (t : (Fig8DFG Pt ℓ).Domain) (htFit : fig8DFQueryFit ℓ n t)
    (htVal : ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t)) :
    let hw0 : 0 < w := by omega
    let A := dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let R : (SmAuxT ℓ Pt).denote → Env [MirT, SmDFQ ℓ Pt] → Prop := fun aux ρs =>
      aux = (idOf .A, idOf .B) ∧ (∃ st, ρs.get .zero = mirrorEnc st ∧
        MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧
      ρs.get (.succ .zero) = dfToSrcQ t
    let S : (SmAuxT ℓ Pt).denote → Env [MirT, SmDFQ ℓ Pt] →
        (Ty.prod (SmDFR ℓ Pt) MirT : Ty (SmSrcSig ℓ Pt)).denote → Prop := fun _ _ v =>
      (∃ st', v.2 = mirrorEnc st' ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel k st') ∧
      (let rOut := (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
        (.cons (ToVal (SmDFR ℓ Pt) v.1) (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
       Fig8DFRMatch t rOut ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q rOut)
    SrcOK K decT hw0 (aEnc ℓ Pt) A (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (simHandleC'DFPaper qFuel 3 qep')
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) xDS := by
  intro hw0 A qc R S
  let L := dfLeafKit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w) idOf
  let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
  have hCt_tr : ∀ (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote) (c : Fig8C Pt),
      A (.inr (.inr SMTagDF.tr)) x (some (toDenSM ℓ Pt .ct c)) → smCtOK ℓ w n q Pt c :=
    fun _ c hA => ⟨hA.2.1, encode_len_le_of_tr_ans hA⟩
  obtain ⟨hB_tr, hB_dl1, hB_ij, hB_cr, hB_df⟩ := dfBudgets_le (ℓ := ℓ) (w := w) hw192 hxDS
  have hB_dl : 97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .dl +
      qFuel * (deliverPtEqBound (ptBitsOf Pt) (outerPrimCap ℓ) w +
        deliverLctEqBound (fig8DFAnsCap ℓ q n .tr) w) ≤ xDS := by
    have h1 := deliverEqCtBudget_le_pow30 hw64 hw192 hPtLe hℓ
      (show outerPrimCap ℓ ≤ 18 * ℓ + 2 ^ 23 from le_rfl)
      (show fig8DFAnsCap ℓ q n .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 from le_rfl)
    have h2 := Nat.mul_le_mul hqF h1
    have h3 : 2 ^ 36 * (q + 2) + (q + 2) * 2 ^ 30 ≤ 2 ^ 42 * (q + 2) := by bound_solve
    exact (Nat.add_le_add hB_dl1 h2).trans (by linarith [h3, hxDS])
  have wrapArm : ∀ {Γ' : List (Ty (SmSrcSig ℓ Pt))} {a : Ty (SmSrcSig ℓ Pt)} {B : ℕ}
      {R' : (SmAuxT ℓ Pt).denote → Env Γ' → Prop}
      {Q : Env (mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ') → (mapTy (fSortSM ℓ Pt) (.prod (SmDFR ℓ Pt) MirT)).denote → Prop}
      {c : Comp (fig8SmOpsShallow ℓ Pt) (SmDFIface ℓ Pt) Γ' (.prod a MirT)}
      {eW : Expr (fig8SmOpsShallow ℓ Pt) (.prod a MirT :: Γ') (.prod (SmDFR ℓ Pt) MirT)},
      opsAll (fun _ => false) eW = true → (∀ ρ, srcFitsW w (fun _ _ => False) eW ρ) →
      (∀ aux ρ, R' aux ρ → aux = (idOf .A, idOf .B)) → B ≤ xDS →
      SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R') c
        (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R'
          (fun aux ρ v => Q (mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρ) (ToVal (.prod (SmDFR ℓ Pt) MirT) (eW.eval (.cons v ρ))))) B →
      SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R') (.bind c (.ret eW)) Q xDS := by
    intro Γ' a B R' Q c eW hW0 hWf haux hB hc
    exact (SrcOK.bind_src hc (dfRet0 idOf hW0 (fun aux ρ h => ⟨haux aux _ h.1, hWf ρ⟩)
      (S := fun aux ρ' z => Q (mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux (envTl ρ')) (ToVal (.prod (SmDFR ℓ Pt) MirT) z))
      (fun _ ρ' ⟨_, hv⟩ => by rcases ρ' with _ | ⟨_, _⟩; exact hv))).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, _, _, h1, _, h2, hq⟩ => h1 ▸ h2 ▸ hq) (by omega)
  have hdrop : ∀ {Γ' : List (Ty (SmSrcSig ℓ Pt))} {a b : Ty (SmSrcSig ℓ Pt)}
      {R' : (SmAuxT ℓ Pt).denote → Env Γ' → Prop}
      {Rl : (SmAuxT ℓ Pt).denote → Env (a :: Γ') → Prop} {Rr : (SmAuxT ℓ Pt).denote → Env (b :: Γ') → Prop}
      {Q : Env (mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ') → (mapTy (fSortSM ℓ Pt) (.prod (SmDFR ℓ Pt) MirT)).denote → Prop}
      (e : Expr (fig8SmOpsShallow ℓ Pt) Γ' (.sum a b)),
      opsAll (fun _ => false) e = true → (∀ ρ, srcFitsW w (fun _ _ => False) e ρ) →
      (∀ aux ρ, R' aux ρ → aux = (idOf .A, idOf .B)) →
      {cl : Comp (fig8SmOpsShallow ℓ Pt) (SmDFIface ℓ Pt) (a :: Γ') (.prod (SmDFR ℓ Pt) MirT)} →
      {cr : Comp (fig8SmOpsShallow ℓ Pt) (SmDFIface ℓ Pt) (b :: Γ') (.prod (SmDFR ℓ Pt) MirT)} →
      (∀ aux ρ', R' aux (envTl ρ') → e.eval (envTl ρ') = .inl (envHd ρ') → Rl aux ρ') →
      (∀ aux ρ', R' aux (envTl ρ') → e.eval (envTl ρ') = .inr (envHd ρ') → Rr aux ρ') →
      SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) Rl) cl (fun ρ' z => Q (envTl ρ') z) xDS →
      SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) Rr) cr (fun ρ' z => Q (envTl ρ') z) xDS →
      SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R') (.caseSum e cl cr) Q xDS :=
    fun e he0 hef haux _ _ hRl hRr hl hr =>
      (caseSum_src_drop L (dfLeaf0 idOf e he0 fun aux ρ h => ⟨haux aux ρ h, hef ρ⟩) hRl hRr hl hr).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  have hRD := fig8AdaptRDF_eval_arm (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  unfold simHandleC'DFPaper
  refine hdrop (.var (.succ .zero)) rfl (fun _ => by simp [srcFitsW]) (fun _ _ h => h.1)
    (Rl := fun aux ρ₁ => R aux (envTl ρ₁) ∧ dfToSrcQ t = .inl (envHd ρ₁))
    (Rr := fun aux ρ₁ => R aux (envTl ρ₁) ∧ dfToSrcQ t = .inr (envHd ρ₁))
    (fun _ _ h he => ⟨h, h.2.2.symm.trans he⟩) (fun _ _ h he => ⟨h, h.2.2.symm.trans he⟩) ?_ ?_
  · refine hdrop (.var .zero) rfl (fun _ => by simp [srcFitsW]) (fun _ _ h => h.1.1)
      (Rl := fun aux ρ₂ => R aux (envTl (envTl ρ₂)) ∧ dfToSrcQ t = .inl (.inl (envHd ρ₂)))
      (Rr := fun aux ρ₂ => R aux (envTl (envTl ρ₂)) ∧ dfToSrcQ t = .inl (.inr (envHd ρ₂)))
      (fun _ _ h he => ⟨h.1, h.2.trans (congrArg Sum.inl ((envHd_eq_get0 _).trans he))⟩)
      (fun _ _ h he => ⟨h.1, h.2.trans (congrArg Sum.inl ((envHd_eq_get0 _).trans he))⟩) ?_ ?_
    · refine hdrop (.var .zero) rfl (fun _ => by simp [srcFitsW]) (fun _ _ h => h.1.1)
        (Rl := fun aux ρ₃ => R aux (envTl (envTl (envTl ρ₃))) ∧ dfToSrcQ t = .inl (.inl (.inl (envHd ρ₃))))
        (Rr := fun aux ρ₃ => R aux (envTl (envTl (envTl ρ₃))) ∧ dfToSrcQ t = .inl (.inl (.inr (envHd ρ₃))))
        (fun _ _ h he => ⟨h.1, h.2.trans (congrArg (Sum.inl ∘ Sum.inl) ((envHd_eq_get0 _).trans he))⟩)
        (fun _ _ h he => ⟨h.1, h.2.trans (congrArg (Sum.inl ∘ Sum.inl) ((envHd_eq_get0 _).trans he))⟩) ?_ ?_
      · refine hdrop (.var .zero) rfl (fun _ => by simp [srcFitsW]) (fun _ _ h => h.1.1)
          (Rl := fun aux ρ₄ => R aux (envTl (envTl (envTl (envTl ρ₄)))) ∧ dfToSrcQ t = .inl (.inl (.inl (.inl (envHd ρ₄)))))
          (Rr := fun aux ρ₄ => R aux (envTl (envTl (envTl (envTl ρ₄)))) ∧ dfToSrcQ t = .inl (.inl (.inl (.inr (envHd ρ₄)))))
          (fun _ _ h he => ⟨h.1, h.2.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) ((envHd_eq_get0 _).trans he))⟩)
          (fun _ _ h he => ⟨h.1, h.2.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) ((envHd_eq_get0 _).trans he))⟩) ?_ ?_
        · refine hdrop (.var .zero) rfl (fun _ => by simp [srcFitsW]) (fun _ _ h => h.1.1)
            (Rl := fun aux ρ₅ => R aux (envTl (envTl (envTl (envTl (envTl ρ₅))))) ∧ dfToSrcQ t = .inl (.inl (.inl (.inl (.inl (envHd ρ₅))))))
            (Rr := fun aux ρ₅ => R aux (envTl (envTl (envTl (envTl (envTl ρ₅))))) ∧ dfToSrcQ t = .inl (.inl (.inl (.inl (.inr (envHd ρ₅))))))
            (fun _ _ h he => ⟨h.1, h.2.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) ((envHd_eq_get0 _).trans he))⟩)
            (fun _ _ h he => ⟨h.1, h.2.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) ((envHd_eq_get0 _).trans he))⟩) ?_ ?_
          · -- Arm 1: .tr
            refine wrapArm rfl (fun _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1.1) hB_tr
              (srcOK_simTransmitDF hw64 hw192 hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
                (MsgOK := smMsgOK ℓ w Pt) (k := k) idOf (fun _ _ h => h) hCt_tr hqF hReg _ .zero _ _
                (fun a ρ₅ ⟨h, hq⟩ => by
                  rcases t with (((((⟨p, m, r⟩ | _) | _) | _) | _) | _) <;> try cases hq
                  have harg : ρ₅.get .zero = (partyToBool p, m, r) := by simpa only [dfToSrcQ, Sum.inl.injEq, envHd_eq_get0] using hq.symm
                  rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                  exact ⟨h.1, h.2.1, harg ▸ htVal.2.1, harg ▸ dfTightQPre_tr_strip a p m r htFit⟩)
                (fun a ρ₅ v st' ⟨h, hq⟩ hv hr' hA => by
                  rcases t with (((((⟨p, m, r⟩ | _) | _) | _) | _) | _) <;> try cases hq
                  rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                  refine ⟨a, _, _, rfl, h, rfl, ⟨st', hv, hr'⟩, ?_⟩
                  simp only [Expr.eval, Expr.v0, Env.get]; rw [hRD.1 _ v.1]
                  exact outP_arm0_of_tr_ans _ _ (Or.inr (Or.inr (Or.inr trivial))) hA))
          · -- Arm 2: .ch
            refine wrapArm rfl (fun _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1.1) hB_tr
              (srcOK_simChallDF hw64 hw192 hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
                (MsgOK := smMsgOK ℓ w Pt) (k := k) idOf (fun _ _ h => h) hCt_tr hqF hReg _ .zero _ _
                (fun a ρ₅ ⟨h, hq⟩ => by
                  rcases t with (((((_ | ⟨p, m₀, m₁, r⟩) | _) | _) | _) | _) <;> try cases hq
                  have harg : ρ₅.get .zero = (partyToBool p, m₀, m₁, r) := by simpa only [dfToSrcQ, Sum.inl.injEq, Sum.inr.injEq, envHd_eq_get0] using hq.symm
                  rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                  obtain ⟨haux, ⟨st, hst, hreach⟩, _⟩ := h
                  exact ⟨haux, st, hst, hreach, by rw [harg]; cases st.b <;> [exact htVal.2.1; exact htVal.2.2.1],
                    harg ▸ dfTightQPre_ch_strip a st.b p m₀ m₁ r htFit⟩)
                (fun a ρ₅ v st' ⟨h, hq⟩ hv hr' hbody => by
                  rcases t with (((((_ | ⟨p, m₀, m₁, r⟩) | _) | _) | _) | _) <;> try cases hq
                  rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                  refine ⟨a, _, _, rfl, h, rfl, ⟨st', hv, hr'⟩, ?_⟩
                  simp only [Expr.eval, Expr.v0, Env.get]; rw [hRD.2.1 _ v.1]
                  rcases hbody with hnone | ⟨x, y, hy, hA⟩
                  · rw [hnone]; exact outP_inl_none _
                  · rw [← hy]; exact outP_arm0_of_tr_ans x y (Or.inr (Or.inr (Or.inr trivial))) hA))
        · -- Arm 3: .dl
          refine wrapArm rfl (fun _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1.1) hB_dl
            (srcOK_simDeliverDF hw64 hw192 hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
              (MsgOK := smMsgOK ℓ w Pt) (k := k) idOf (fig8DFAnsCap ℓ q n .tr) (fun _ _ h => h) hPt
              (fun _ (hc : smCtOK ℓ w n q Pt _) => hc.2) hqF hReg hFitIO _ .zero _ _
              (fun a ρ₄ ⟨h, hq⟩ => by
                rcases t with (((((_ | _) | ⟨p, c⟩) | _) | _) | _) <;> try cases hq
                have harg : ρ₄.get .zero = (partyToBool p, c) := by simpa only [dfToSrcQ, Sum.inl.injEq, Sum.inr.injEq, envHd_eq_get0] using hq.symm
                rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                exact ⟨h.1, h.2.1, harg ▸ (dfTightQPre_ct a p c c).1 htFit⟩)
              (fun a ρ₄ v st' rr₀ ⟨h, hq⟩ hv hr' hA hcase => by
                rcases t with (((((_ | _) | ⟨p, c⟩) | _) | _) | _) <;> try cases hq
                rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                refine ⟨a, _, _, rfl, h, rfl, ⟨st', hv, hr'⟩, ?_⟩
                simp only [Expr.eval, Expr.v0, Env.get]; rw [hRD.2.2.1 _ v.1]
                rcases hcase with rfl | ⟨t', i', m, hrr₀, hv₁⟩
                · exact outP_arm1_of_len _ (Or.inr (Or.inr (Or.inr trivial))) hA.1
                · rw [hv₁]; rw [hrr₀] at hA; exact outP_dl_clearMsg_of_ans p c _ t' i' (m.map (toDenSM ℓ Pt .msg)) hA))
      · -- Arm 4: .ij
        refine wrapArm rfl (fun _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1.1) hB_ij
          (srcOK_simInjectDF hw64 hw192 hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
            (MsgOK := smMsgOK ℓ w Pt) (CtOK := smCtOK ℓ w n q Pt) (k := k) idOf (fun _ _ h => h)
            hqF hReg (.succ (.succ (.succ .zero))) .zero _ _
            (fun a ρ₃ ⟨h, hq⟩ => by
              rcases t with (((((_ | _) | _) | ⟨p, c⟩) | _) | _) <;> try cases hq
              have harg : ρ₃.get .zero = (partyToBool p, c) := by simpa only [dfToSrcQ, Sum.inl.injEq, Sum.inr.injEq, envHd_eq_get0] using hq.symm
              rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
              exact ⟨h.1, h.2.1, harg ▸ (dfTightQPre_ct a p c c).2.1 htFit⟩)
            (fun a ρ₃ optRr st' v ⟨h, hq⟩ hA hv1 hv2 hr' => by
              rcases t with (((((_ | _) | _) | ⟨p, c⟩) | _) | _) <;> try cases hq
              rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
              refine ⟨a, _, _, rfl, h, rfl, ⟨st', hv2, hr'⟩, ?_⟩
              simp only [Expr.eval, Expr.v0, Env.get]; rw [hRD.2.2.2.1 _ v.1, hv1]
              exact outP_arm1_of_len _ (Or.inr (Or.inr (Or.inr trivial))) hA.1))
    · -- Arm 5: .cr
      refine wrapArm rfl (fun _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1.1) hB_cr
        (srcOK_simCorrDF hw64 hw192 hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
          (MsgOK := smMsgOK ℓ w Pt) (CtOK := smCtOK ℓ w n q Pt) (k := k) idOf (fun _ _ h => h) hqF hReg _ .zero _ _
          (fun a ρ₂ ⟨h, _⟩ => by rcases ρ₂ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1, h.2.1, dfTightQPre_cr a _⟩)
          (fun a ρ₂ v st' ⟨h, hq⟩ hv hr' hbody => by
            rcases t with (((((_ | _) | _) | _) | p) | _) <;> try cases hq
            rcases ρ₂ with _ | ⟨_, _ | ⟨_, _⟩⟩
            refine ⟨a, _, _, rfl, h, rfl, ⟨st', hv, hr'⟩, ?_⟩
            simp only [Expr.eval, Expr.v0, Env.get]; rw [hRD.2.2.2.2.1 _ v.1]
            rcases hbody with hnone | hA
            · rw [hnone]; exact outP_arm2_none _
            · exact outP_cr_of_ans p _ _ hA))
  · -- Arm 6: .df
    refine wrapArm rfl (fun _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1.1) hB_df
      (srcOK_simDeliverForgeDF hw64 hw192 hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
        (MsgOK := smMsgOK ℓ w Pt) (CtOK := smCtOK ℓ w n q Pt) (k := k) idOf (fun _ _ h => h)
        hqF hReg (.succ .zero) .zero _ _
        (fun a ρ₁ ⟨h, hq⟩ => by
          rcases t with (((((_ | _) | _) | _) | _) | ⟨p, c₁, c₂⟩) <;> try cases hq
          have harg : ρ₁.get .zero = (partyToBool p, (c₁, c₂)) := by simpa only [dfToSrcQ, Sum.inr.injEq, envHd_eq_get0] using hq.symm
          rcases ρ₁ with _ | ⟨_, _⟩
          exact ⟨h.1, h.2.1, harg ▸ (dfTightQPre_ct a p c₁ c₂).2.2 htFit⟩)
        (fun a ρ₁ optRr st' v ⟨h, hq⟩ hA hv1 hv2 hr' => by
          rcases t with (((((_ | _) | _) | _) | _) | ⟨p, c₁, c₂⟩) <;> try cases hq
          rcases ρ₁ with _ | ⟨_, _⟩
          refine ⟨a, _, _, rfl, h, rfl, ⟨st', hv2, hr'⟩, ?_⟩
          simp only [Expr.eval, Expr.v0, Env.get]; rw [hRD.2.2.2.2.2 _ v.1, hv1]
          exact outP_arm1_of_len _ (Or.inr (Or.inr (Or.inr trivial))) hA.1))

/-! ## §3. `KitSessTriple` & Closed `challSimDF_dfSimPkg` -/

private theorem kitSessTriple_challSimDF_core {n q qep' qFuel xDS : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (hfin : GsuppFiniteAll (ReI (by omega : 0 < w))
      (dfChalAnsA_at w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat))
    (hPtLe : ptBitsOf Pt ≤ 512) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    (hqF : qFuel ≤ q + 2) (hReg : MirrorRegimeAt w (q + 2) qep' fig8CapNat)
    (hFitIO : Fits w (16 * w *
      ((fig8DFAnsCap ℓ q n .tr / 9 + 31) / 32 + ((sessQueryMaxF8 ℓ n + 1) / 9 + 31) / 32 + 5)))
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) (hQinFit : ∀ t, Q_in t → fig8DFQueryFit ℓ n t)
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS) :
    let hw0 : 0 < w := by omega
    let qc := dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let R₀ := compilePureAuxRed MBun (AdF idOf) (challSimDF'PaperProg qFuel 3 qep')
    KitSessTriple hw64 hw192 hfin qc R₀ (challSimDFReach ℓ w n q qep' qFuel Pt idOf) Q_in
      (fun t r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) qFuel 300006 xDS 0 := by
  intro hw0 qc R₀
  let A : AnsPred (ReI hw0) :=
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
  let R := challSimDF'PaperProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
    (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit) (C := Fig8C Pt)
    (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
    (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
    (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none)
    (stSort := .st) (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
    qFuel 3 qep'
  let Reach := challSimDFReach ℓ w n q qep' qFuel Pt idOf
  let σ₀ : Ty (atomicSig ℓ Pt) := Ty.prod (mapTy (fSortSM ℓ Pt) MirT) (SmAuxT ℓ Pt)
  have hWireQ : isWireExpr (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = true := rfl
  have hWireR : isWireExpr (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = true := rfl
  refine ⟨fun _ _ _ ⟨haux, st, hs1, hreach⟩ =>
      ⟨hs1 ▸ valFitsW_toVal_mirrorEnc hReg hqF (fun _ hm => hm) (fun _ hc => hc.1) hreach,
        haux ▸ valFitsW_smAux hw64 (idOf .A) (idOf .B)⟩, ?_, ?_, ?_⟩
  · -- init
    have h0 : Fits w 0 := fits_mono' (Nat.zero_le _) hReg.h2
    have hInitS : SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun
        (SrcInv (S₁ := SmSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B)))
        R.init
        (SrcPost (S₁ := SmSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (t := Ty.prod .unit MirT)
          (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
          (fun _ _ (v : Unit × (MirT).denote) => ∃ st, v.2 = mirrorEnc st ∧
            MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel qFuel st)) 6 := by
      dsimp only [R, challSimDF'PaperProg, simInitCDF]
      refine (SrcOK.bind_src (srcOK_sample_smBitDF (A := A) (Wd := Wd) (enc := aEnc ℓ Pt) (le_rfl : _ ≤ 6))
        (dfRet0 idOf (by simp [mMk, opsAll, Expr.v0]) (fun _ _ ⟨haux, _⟩ => ⟨haux, by simp [srcFitsW, mMk, h0, Expr.v0]⟩)
          fun _ ρs _ => by rcases ρs with _ | ⟨b, _⟩; exact ⟨{ st := fun _ => (), b := b }, rfl, MirrorReach.init b⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    exact (kitSOK_compilePureAuxRed_init (I := fig8SmIfaceDF ℓ Pt) MBun (AdF idOf) R
      (Pin := fun _ => True) (P₁ := fun ρ => envHd ρ = ((), (idOf .A, idOf .B)))
      (P₂ := fun ρ => envHd ρ = (idOf .A, idOf .B)) (P₃ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (B₁ := 300000) (B₂ := 0) (B₃ := 0) (Bc := 6) (B₄ := 0)
      (sessOK_kitLiftE_qFree rfl
        (fun ρ _ _ => ⟨trivial, idKeyLit_exprFitsW hw64 hw192 (idOf .A) ρ, idKeyLit_exprFitsW hw64 hw192 (idOf .B) ρ⟩)
        (fun ρ _ _ => by rcases ρ with _ | ⟨⟨⟩, _ | _⟩; exact fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
        (fun ρ _ _ => by
          have hA := idKeyLit_exprWork_le hw64 hw192 hfin qc (idOf .A) ρ
          have hB := idKeyLit_exprWork_le hw64 hw192 hfin qc (idOf .B) ρ
          dsimp only [Wd, liftReX] at hA hB ⊢; change 0 + (_ + _) ≤ 300000; omega))
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial)
        (fun ρ h _ => by rcases ρ with _ | ⟨_, _⟩; simpa [Expr.eval, envHd] using congrArg Prod.snd h) (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) (fun _ h _ => h) (fun _ _ _ => le_rfl))
      hInitS.sessOK
      (fun ρ h => by rcases ρ with _ | ⟨⟨⟩, _ | ⟨aux, _⟩⟩; exact ⟨aux, .cons () .nil, rfl, h⟩)
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, trivial⟩)
        (fun ρ ⟨hP₃, _, _, v, _, _, hv, st, hstEq, hreach⟩ _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨hP₃, st, (congrArg Prod.snd hv).trans (congrArg (ToVal MirT) hstEq), hreach⟩)
        (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl
  · -- handle
    intro k _ t ht
    have hQw : isWireExpr (O := FOps) (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (AdF idOf).adaptQ) :
        Expr FOps [SmAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q] (mapTy (fSortSM ℓ Pt) (SmDFQ ℓ Pt))) = true := by
      dsimp only [smDFToFig8Adapters]; simp only [isWireExpr, Expr.wkTop1, isWireExpr_renameM, hWireQ]; rfl
    have hRw : isWireExpr (O := FOps) (.pair (.letE (.fst (.var .zero)) (callAdaptR (AdF idOf).adaptR))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
        Expr FOps [mapTy (fSortSM ℓ Pt) (Ty.prod (SmDFR ℓ Pt) MirT), mapTy (fSortSM ℓ Pt) MirT,
          mapTy (fSortSM ℓ Pt) (SmDFQ ℓ Pt), SmAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q]
          (Ty.prod (fig8SmCodecDF ℓ Pt).R σ₀)) = true := by
      dsimp only [smDFToFig8Adapters]; simp only [isWireExpr, callAdaptR, isWireExpr_renameM, hWireR]; rfl
    exact (kitSOK_compilePureAuxRed_handle (I := fig8SmIfaceDF ℓ Pt) MBun (AdF idOf) R
      (Pin := fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
      (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Reach (k + 1) (envHd (envTl ρ)) ∧
        envHd (envTl (envTl ρ)) = (fig8SmCodecDF ℓ Pt).qenc t)
      (P₂ := fun ρ => envHd ρ = ToVal (SmDFQ ℓ Pt) (dfToSrcQ t) ∧ envHd (envTl ρ) = (idOf .A, idOf .B) ∧
        Reach (k + 1) (envHd (envTl (envTl ρ))) ∧ envHd (envTl (envTl (envTl ρ))) = (fig8SmCodecDF ℓ Pt).qenc t)
      (P₃ := fun ρ => (∃ st, envHd ρ = ToVal MirT (mirrorEnc st) ∧
          MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧
        envHd (envTl ρ) = ToVal (SmDFQ ℓ Pt) (dfToSrcQ t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧
        envHd (envTl (envTl (envTl (envTl ρ)))) = (fig8SmCodecDF ℓ Pt).qenc t)
      (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := xDS) (B₄ := 0)
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial)
        (fun ρ ⟨hR, hq⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hR.1, hR, hq⟩) (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree (liftQFree_of_isWire _ hQw) (fun ρ _ _ => exprFitsW_of_isWire _ ρ hQw)
        (fun ρ ⟨haux, hR, hq⟩ _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨q', _ | _⟩⟩⟩; change q' = _ at hq
          exact ⟨by change (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).wkTop1.eval _ = _; rw [Expr.wkTop1_eval, hq]; exact fig8AdaptQDF_eval_qenc t,
            haux, hR, hq⟩)
        (fun ρ _ _ => (exprWork_of_isWire _ _ ρ (isWireExpr_liftReX _ hQw)).le))
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial)
        (fun ρ ⟨hqSrc, haux, hR, hq⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hR.2, hqSrc, haux, hq⟩)
        (fun _ _ _ => le_rfl))
      (srcOK_simHandleDF_all6 (k := k) hw64 hw192 hℓ idOf hfin hPtLe hPt hqF hReg hFitIO hxDS t
        (hQinFit t ht) (hQinVal t ht)).sessOK
      (fun ρ ⟨⟨st, hs, hreach⟩, hqSrc, haux, _⟩ =>
        ⟨(idOf .A, idOf .B), .cons (mirrorEnc st) (.cons (dfToSrcQ t) .nil),
          by rcases ρ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _⟩⟩⟩
             change x0 = _ at hs; change x1 = _ at hqSrc; change x2 = _ at haux
             change Env.cons x0 (.cons x1 (.cons x2 .nil)) = _; rw [hs, hqSrc, haux]; rfl,
          rfl, ⟨st, rfl, hreach⟩, rfl⟩)
      (sessOK_kitLiftE_qFree (liftQFree_of_isWire _ hRw) (fun ρ _ _ => exprFitsW_of_isWire _ ρ hRw)
        (fun ρ ⟨⟨_, _, haux, hq⟩, _, _, v, _, _, hv, ⟨st', hst', hreach'⟩, hout⟩ _ => by
          rcases ρ with _ | ⟨rv, _ | ⟨_, _ | ⟨_, _ | ⟨a, _ | ⟨_, _ | ⟨q', _ | _⟩⟩⟩⟩⟩⟩
          change q' = _ at hq; change a = _ at haux; change rv = (ToVal (SmDFR ℓ Pt) v.1, ToVal MirT v.2) at hv
          subst hq haux hv
          exact ⟨⟨rfl, st', by change ToVal MirT v.2 = _; rw [hst'], hreach'⟩,
            by dsimp only [Expr.eval, Env.get]; rw [callAdaptR_eval]; exact hout⟩)
        (fun ρ _ _ => (exprWork_of_isWire _ _ ρ (isWireExpr_liftReX _ hRw)).le))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by simp)
  · -- finish
    intro k _
    have hFinS : SrcOK K decT hw0 (aEnc ℓ Pt) A Wd MBun
        (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux (_ : Env [MirT, .bool]) => aux = (idOf .A, idOf .B))) R.finish
        (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux (_ : Env [MirT, .bool]) => aux = (idOf .A, idOf .B)) (fun _ _ _ => True)) 0 :=
      dfRet0 idOf rfl (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ => trivial
    exact (kitSOK_compilePureAuxRed_finish (I := fig8SmIfaceDF ℓ Pt) MBun (AdF idOf) R
      (Qout := fun _ _ => True)
      (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Reach k (envHd (envTl ρ)))
      (P₂ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B) ∧ Reach k (envHd (envTl (envTl ρ))))
      (P₃ := fun ρ => (∃ st, envHd ρ = ToVal MirT (mirrorEnc st)) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := 0) (B₄ := 0)
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial)
        (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1, h⟩) (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ h _ => h) (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial)
        (fun ρ ⟨haux, _, st, hs, _⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨⟨st, hs⟩, haux⟩)
        (fun _ _ _ => le_rfl))
      hFinS.sessOK
      (fun ρ ⟨⟨st, hs⟩, haux⟩ => by
        rcases ρ with _ | ⟨s, _ | ⟨b, _ | ⟨a, _⟩⟩⟩; change s = _ at hs; change a = _ at haux
        exact ⟨(idOf .A, idOf .B), .cons (mirrorEnc st) (.cons b .nil),
          by change Env.cons s (.cons b (.cons a .nil)) = _; rw [hs, haux]; rfl, rfl⟩)
      (sessOK_kitLiftE_qFree rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
        (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

omit [BitCodec Pt] [Inhabited Pt] in
private theorem challSimDF_clamped_eq (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) (qep0 q : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep0 q).challSimDF =
      compilePureAuxRed MBun (AdF (idsOf idA idB)) (challSimDF'PaperProg q 3 (min qep0 (q + 4) + 1)) := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep0 ≤ q + 4 <;>
  · first
      | rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle,
            v1SessionRedsHaltedRaw_eq, Nat.min_eq_left hle]
      | rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle),
            v1SessionRedsHaltedRaw_eq, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hle))]
    dsimp only [v1SessionRedsPaper, challSimDF'PaperAtomicProg,
      Computational.Proofs.SessionCostedFig8.Bundles.compileSmDFAtomic]
    rw [guardRed_pos hℓ]; rfl

end Core

private theorem sessMaxF8_bounds (ℓ n : ℕ) :
    sessSendMaxF8 ℓ ≤ sessQueryMaxF8 ℓ n ∧ sessQueryMaxF8 ℓ n ≤ sessQueryMaxSlot ℓ n := by
  dsimp only [sessSendMaxF8, sessQueryMaxF8, sessQueryMaxSlot]; omega

/-- **Closed `DFSimPkg` for `#53` (`challSimDF`, `SESS-ODF-3`)** on
`(v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF`. -/
noncomputable def challSimDF_dfSimPkg {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      fig8DFQueryFit ℓ n t)
    (hxDI : 300006 ≤ xDI) (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS) :
    DFSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_at w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (OuterDFSliceInst.dfSessQueryCode_tight w (pos_of_ramWordWindow hWin)
        (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      Q_in q xDI xDS xDF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll _ _ := df_gsuppFiniteAll_at (ℓ := ℓ) (w := w) (capPrim := outerPrimCap ℓ)
    (capNat := fig8CapNat) hLaw (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8DFAnsCap ℓ q n)
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hslot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hFitIO : Fits w (16 * w *
      ((fig8DFAnsCap ℓ q n .tr / 9 + 31) / 32 + ((sessQueryMaxF8 ℓ n + 1) / 9 + 31) / 32 + 5)) :=
    deliverFitIO_of_fits hWin.2 (by
      change 11 * (fig8DFAnsCap ℓ q n .tr + (sessQueryMaxF8 ℓ n + 1)) + 21504 < 2 ^ w
      dsimp only [fig8DFAnsCap]
      have h1 := Nat.mul_le_mul_right (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
        (Nat.mul_le_mul_left 1024 hWin.1)
      have h2 := (sessMaxF8_bounds ℓ n).2
      change 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w at hslot
      clear hW hfin hQin hPtEq; omega)
  have hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
    intro t ht; obtain ⟨hnf, hfit⟩ := hQin t ht; have ⟨hSendLeQ, hQLeSlot⟩ := sessMaxF8_bounds ℓ n
    have hqLen : (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := by
      rcases t with (((((_ | _) | _) | _) | _) | _)
      · exact hfit.trans hSendLeQ
      · exact hfit.trans hSendLeQ
      all_goals exact hfit
    have h1 : sessQueryMaxSlot ℓ n ≤
        1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) hw0))))
    exact valFitsW_qenc_of_natFieldsFit_and_fits t hnf
      (Nat.lt_of_le_of_lt (hqLen.trans (hQLeSlot.trans h1)) hslot)
  let qep0 := min qep (q + 4)
  have hReg : MirrorRegimeAt w (q + 2) (qep0 + 1) fig8CapNat := by
    refine MirrorRegimeAt.of_bounds le_rfl (by omega) (by dsimp only [fig8CapNat]; omega) ?_
    show 2 * (q + 2) ^ 2 + 2 ^ 61 < 2 ^ w
    have hsq : (q + 2) ^ 2 ≤ (2 ^ 31 - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h64 : 2 * (q + 2) ^ 2 + 2 ^ 61 < 2 ^ 64 := by omega
    exact lt_of_lt_of_le h64 (by have := hWin.1; bound_solve : 2 ^ 64 ≤ 2 ^ w)
  have hT := kitSessTriple_challSimDF_core (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hWin.1 hWin.2 hℓ (idsOf idA idB) hfin hPtLe
    (fun p => (hPtEq p).le) (by omega : q ≤ q + 2) hReg hFitIO Q_in (fun t ht => (hQin t ht).2) hQinVal hxDS
  have hOps := v1SessionRedsHaltedClamped_challSimDF_redOps (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep0 q
  rw [challSimDF_clamped_eq hℓ idA idB qep0 q, Nat.min_eq_left (min_le_right qep (q + 4))] at hOps
  have hpkg := (DFSimPkg.of_kitTriple hWin.1 hWin.2 hfin _ _ hOps hQinVal _ hT).mono_bounds hxDI le_rfl (Nat.zero_le xDF)
  have hqcEq : dfSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat =
      OuterDFSliceInst.dfSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat := by
    dsimp only [dfSessQueryCode_tight, OuterDFSliceInst.dfSessQueryCode_tight]; congr 1
  rw [challSimDF_clamped_eq (Pt := Pt) (ℓ := ℓ) hℓ idA idB qep q, ← hqcEq]; exact hpkg

end Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimDF
