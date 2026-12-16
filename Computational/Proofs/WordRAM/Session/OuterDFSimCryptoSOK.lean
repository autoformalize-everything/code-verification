/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import mkPubAtomicC, parseRecvAtomicC, knownSeedDecryptAtomicFastC, and wire/curve helpers appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap  -- proof-setup: allow-public-import SimFig8WireSnap.{mkPubAtomicC, parseRecvAtomicC} appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported fits_wire_of_ramWidthOK
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import sessBaseIface, spqrSiteD1600, liftSessReC, liftSessReE, and sessOpAnsCap appear in exported signatures
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBCongrA
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr

/-!
# Polymorphic `SessOK` Certificates for SPQR Send/Recv, Wire/Curve Helpers, & Snapshot Seed Decryption (`OuterDFSimCryptoSOK`)

**Not trusted.** Shared cryptographic `SessOK` module consumed by both `#51` (`simFig8` on
`Fig8G Pt ℓ`) and `#52` (`simDeliverForge` on `Fig8DFG Pt ℓ`), polymorphic over any target oracle
interface `{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`.

Internal proofs are parameterized over a single `CryptoSOKCtx` record carrying the regime bounds,
answer predicate `A`, query code `qc`, and `CryptoQuerySuite` certificate; public exports preserve
the exact standalone signatures expected by `#51` and `#52` callers.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Params PublicKey)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.SM (boolEq leN minN minN_eval otherE pGet sendsInE)
open CryptoVerification.E2E (Bytes paramsV1 toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPtDecOp AtomicPureOp AtomicSort
  AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PB PK
  PlainT PtT SMTag SMTagDF Sig Ty U32 U64 U8 UniformSamplerTag Var atomicCurveCheckOps
  atomicFig8Ops atomicPtDecOps atomicPureOps atomicSessionOps atomicSig bits drRecvChainT
  drSenderChainT fig8CtT fig8HdrT fig8SmIface fig8SmIfaceDF ghostPartsT ghostSplitEval lctT
  liftRen lpubT signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT
  spqrStatePartsT spqrVnT wireSaltCtT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK

open Computational.Proofs.E2E.Dsl.SpqrSimChain (spqrBraidRecvC spqrBraidSendC
  spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftE queriesIn_renameM)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx spkCod_adm
  spkOpCapTight spkOpDomSlope spkOpQConst spkSessOpOf)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (SpqrChainJoinable SpqrChainRaw
  bitCodec_encode_len_le_shpEncCap ok_spqrStateJoin ok_spqrStateSplit sat_capShp_of_encode_le
  shpEncCap spqrChainWorkShp spqrChain_noTbl spqrVnWorkShp)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (emptyE2ECompLift
  ok_spqrRecvGreaterComp ok_spqrResolveChainComp ok_spqrRunRecvChainComp ok_spqrRunSendChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface
  eval_sessPureOp liftCompEmpty liftCtx liftExpr liftOpExpr liftPureOpExpr liftSort liftTy
  liftVar renComp renExpr sessCurveOp sessGroupOp sessPtDecOp sessPureOp sessSpqrKemOp sessSymOp
  spqrRecvAtomicC spqrSendAtomicC wk1Comp wk1Ren zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (addrCheckE candFinishIterC
  candK1EntryE candK2EntryE candK3EntryE candK4CurE candK4CurT candK4InnerE candT chainCountStepE
  chainSeedIterC ckCandNatE effSaltE findSomeOptB getLastOptB gpRecvChains gpRootKey gpSenderChain
  hmacOneE injOKAtomicE isZeroPtOptAtomicE kDecOutT kDecryptAtomicE kDecryptAtomicPE
  knownSeedBAtomicC knownSeedBAtomicFastC knownSeedDecryptAtomicC knownSeedDecryptAtomicFastC
  lctSaltEqAtomicE lctSaltEqOfLctAtomicE mkPubAtomicC mkPubInpE mkPubRawAtomicC optBytesLitE
  orElseOptE parseBodyE parseOutT parseRecvAtomicC parseRecvRawAtomicC
  ratchetKeyAdmissibleAtomicE serializedPartyAddresses_len_le_36 snapCandFastE toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet idKeyAtomLitE liftFig8Expr
  sOpCurve sOpGrp sOpPtDec sOpPure sOpSym ssPq ssUnackA)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul
  loopX loopX_le_mul)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2EPureOp e2eOps
  e2eSig)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lPubOfExpr opPure)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (curveTbl fig8Tbl fsTbl grpTbl ptDecTbl
  ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard exprFitsW
  gsupp opFitsK wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (dropSamplePtC_eq_poly
  dropSamplePtC_renameM_poly exprNoOp exprWork_of_exprNoOp liftSessReC_caseOpt_sessOK
  liftSessReC_caseSum_qFree_sessOK liftSessReE_caseSum_sessOK liftSessReE_not_sessOK
  noSamp_renameM_poly pure_mem_gsupp_poly qFree_of_exprNoOp reSampC_renameM_poly
  renComp_eq_renameM renExpr_eq_renameM sat_bv256 sat_idKey sat_pk sat_u32)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessOpTagBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (caps_primAnsShp
  dom_noTbl_of_primTag_poly layEnc_len_le_tyDomBits mkSessQueryCodeAll_cap_prim_XQ_le_exact
  outerPrimCap primAnsShp primHmacTagExtraPoly prim_cod_adm_and_noNat_poly
  sat_primAnsShp_of_layEnc spqrSiteD1600 toQ_prim_encode_len_le_poly tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK
  liftSessReE_letE_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK
  liftSessReE_some_sessOK pureOp_siteD1600_le sat_primAnsShp_of_isFixedShpTy)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree
  liftSessReC_iter_qFree liftSessReC_renameM liftSessReE liftSessReE_of_qFree
  liftSessReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF ghostSnapWF_ioW_split
  ghostSnapWF_valFitsW_parts spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap
  dfSessQueryCodeAll_opCap f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap sessAnsPred_opCap
  sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-! ## §1. `CryptoQuerySuite` & Concrete `#51`/`#52` Instances -/

section CryptoSuite

/-- Extra wire-tag bit allowance for parametric `.hmacSha256Op m` on a primitive `sessTblL` tag. -/
abbrev primHmacTagExtra := @primHmacTagExtraPoly

/-- Query-serialization slope (`4097` for `.spqrChainAddEpoch`, `97` for flat primitive ops). -/
@[expose] def primQuerySlope {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) : ℕ :=
  match g₁.1 with
  | .inr .spqrChainAddEpoch => 4097
  | _ => 97

@[expose] def checkNoTbl {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t => checkNoTbl t
  | .prod t u | .sum t u => checkNoTbl t && checkNoTbl u
  | .tbl _ => false

theorem noTbl_of_check {S : Sig} : ∀ t : Ty S, checkNoTbl t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .list t, h => noTbl_of_check t h
  | .prod t u, h | .sum t u, h =>
      let ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp h
      ⟨noTbl_of_check t ht, noTbl_of_check u hu⟩
  | .tbl _, h => nomatch h

abbrev dom_noTbl_of_primTag := @dom_noTbl_of_primTag_poly

theorem cod_adm_of_primTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) :
    adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)) = true := by
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o; rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · cases o; rfl
  · cases o <;> rfl
  · exact spqrCod_adm o

/-- Target-polymorphic primitive-query certificate on `sessBaseIface … I` giving per-`SessOp`
encoded answer bounds (`sessOpAnsCap ℓ`) and exact `layEnc`-driven `XQ + 6` bounds. -/
structure CryptoQuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop where
  ans_prim :
    ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) x y,
      A (.inl g₁) x y →
      let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt codTy
        (adm_noTbl codTy (cod_adm_of_primTag g₁))) y).length ≤ cap ∧
        NatLeavesLt 1 codTy y
  xq_prim :
    ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
      (qbits : ℕ) x,
      let domTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt domTy (dom_noTbl_of_primTag g₁)) x).length ≤ qbits →
      let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ
      let K_cod := sLayPtK codTy
      qc.XQ (.inl g₁) x + 6 ≤
        primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
          (K_cod + 2) * cap + K_cod + w + 33000

private theorem mkCryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [MainSecurity.OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (wb : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I) (hw0 : 0 < w)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop) (qcC : QueryCode I) :
    CryptoQuerySuite C K Dh encPt encT decT lam I w hw0
      (sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) A_chal)
      (SessOpAnsCap.mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) wb w hw0 (sessOpAnsCap ℓ) qcC) where
  ans_prim g₁ x y hy := by
    obtain ⟨_, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly wb g₁ x y
    dsimp only [sessAnsPred_opCap] at hy
    refine ⟨hlenEq.trans_le ?_, hnl⟩
    cases hs : sessOpOfBaseTag (I := I) (.inl g₁) <;> rw [hs] at hy <;>
      [exact hy.trans (Nat.zero_le _); exact hy]
  xq_prim g₁ qbits x hx := by
    let capAt : ℕ := match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) (.inl g₁) with
      | some o => sessOpAnsCap ℓ o | none => 0
    have hqlen := toQ_prim_encode_len_le_poly wb g₁ qbits x hx
    have hex := mkSessQueryCodeAll_cap_prim_XQ_le_exact
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (cap := capAt) wb hw0 qcC (.inl g₁) (fun _ h => nomatch h) x
    have hcapEq : capAt ≤ match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o | none => outerPrimCap ℓ := by
      dsimp only [capAt]
      cases sessOpOfBaseTag (I := I) (.inl g₁) <;> [exact Nat.zero_le _; exact le_rfl]
    have hslopeEq : Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase.tagQuerySlope
        (I := I) (.inl g₁) = primQuerySlope g₁ := by
      rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
      · exact nomatch h
      all_goals (try cases o) <;> rfl
    refine hex.trans ?_; rw [hslopeEq]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ hqlen) (Nat.mul_le_mul_left _ hcapEq)) _) _) _

/-- Concrete `CryptoQuerySuite` instance for `#52` (`simDeliverForge`) at
`(dfChalAnsA_opCap, dfSessQueryCodeAll_opCap)`. -/
theorem dfCryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) :
    CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) :=
  mkCryptoQuerySuite_opCap C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt) hw0 _
    (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight
      w hw0 capTag fig8CapNat)

/-- Concrete `CryptoQuerySuite` instance for `#51` (`simFig8`) at
`(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)`. -/
theorem f8CryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) (capTag : SMTag → ℕ) :
    CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) :=
  mkCryptoQuerySuite_opCap C K Dh encPt encT decT lam (fig8SmWireBij ℓ Pt) hw0 _
    (SessOpAnsCap.f8ChalQC_tight35 w hw0 capTag fig8CapNat)

end CryptoSuite

/-- Per-entry invariant on encoded corruption-snapshot triples `(qB, (ep, g)) : (snapT ℓ Pt).denote`:
`ep ≤ 2 ^ 62` (so `ep + 1` and `ep + 2` never overflow 64 bits) and `GhostSnapWF g`. -/
@[expose] def SnapEntryWF (e : Bool × ℕ × GhostState Bytes) : Prop :=
  e.2.1 ≤ 2 ^ 62 ∧ GhostSnapWF e.2.2

/-! ## §2. Generic Pure-Expression, `foldrB`, & Query-Subset Helpers -/

section GenericHelpers

variable {S : Sig} {O : Ops S} {w : ℕ}

private theorem exprFitsW_ite {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    {t : Ty S} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} (hc : exprFitsW w enc c ρ)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ)
    (hb : c.eval ρ = false → exprFitsW w enc b ρ) : exprFitsW w enc (.ite c a b) ρ := by
  refine ⟨hc, ?_⟩
  cases h : c.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb h
  · simp only [↓reduceIte]; exact ha h

private theorem exprWork_ite_le {wf : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)}
    {t : Ty S} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {Bc B : ℕ}
    (hc : exprWork wf c ρ ≤ Bc) (ha : exprWork wf a ρ ≤ B) (hb : exprWork wf b ρ ≤ B) :
    exprWork wf (.ite c a b) ρ ≤ Bc + B :=
  Nat.add_le_add hc (Nat.max_le.mpr ⟨ha, hb⟩)

private theorem expr_ite_eval_cases {Γ : List (Ty S)} {t : Ty S} (c : Expr O Γ .bool)
    (a b : Expr O Γ t) (ρ : Env Γ) (P : t.denote → Prop) (ha : c.eval ρ = true → P (a.eval ρ))
    (hb : c.eval ρ = false → P (b.eval ρ)) : P ((Expr.ite c a b).eval ρ) := by
  simp only [Expr.eval]
  cases h : c.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb h
  · simp only [↓reduceIte]; exact ha h

private theorem exprFitsW_caseOpt {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    {a b : Ty S} {e : Expr O Γ (.opt a)} {n : Expr O Γ b} {s : Expr O (a :: Γ) b} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hn : e.eval ρ = none → exprFitsW w enc n ρ)
    (hs : ∀ v, e.eval ρ = some v → exprFitsW w enc s (.cons v ρ)) :
    exprFitsW w enc (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn h
  | some v => exact hs v h

private theorem exprWork_caseOpt_le {wf : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)}
    {a b : Ty S} {e : Expr O Γ (.opt a)} {n : Expr O Γ b} {s : Expr O (a :: Γ) b} {ρ : Env Γ}
    {Be B : ℕ} (he : exprWork wf e ρ ≤ Be) (hn : e.eval ρ = none → exprWork wf n ρ ≤ B)
    (hs : ∀ v, e.eval ρ = some v → exprWork wf s (.cons v ρ) ≤ B) :
    exprWork wf (.caseOpt e n s) ρ ≤ Be + B := by
  dsimp only [exprWork]
  cases h : e.eval ρ with
  | none => exact Nat.add_le_add he (hn h)
  | some v => exact Nat.add_le_add he (hs v h)

private theorem expr_caseOpt_eval_cases {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ (.opt a))
    (n : Expr O Γ b) (s : Expr O (a :: Γ) b) (ρ : Env Γ) (P : b.denote → Prop)
    (hn : e.eval ρ = none → P (n.eval ρ))
    (hs : ∀ v, e.eval ρ = some v → P (s.eval (.cons v ρ))) :
    P ((Expr.caseOpt e n s).eval ρ) := by
  simp only [Expr.eval]
  cases h : e.eval ρ with
  | none => exact hn h
  | some v => exact hs v h

private theorem pGet_pure_ok (enc : (b : S.Base) → S.den b → List Bool)
    (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (m : Expr O Γ (.prod t t)) (p : Expr O Γ .bool) (ρ : Env Γ) {Bm Bp : ℕ}
    (hm : exprFitsW w enc m ρ ∧ exprWork wf m ρ ≤ Bm)
    (hp : exprFitsW w enc p ρ ∧ exprWork wf p ρ ≤ Bp) :
    exprFitsW w enc (pGet m p) ρ ∧
      (pGet m p).eval ρ = (if p.eval ρ = true then (m.eval ρ).2 else (m.eval ρ).1) ∧
      exprWork wf (pGet m p) ρ ≤ Bm + Bp := by
  refine ⟨⟨⟨hm.1, hp.1⟩, exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial)⟩, rfl, ?_⟩
  dsimp only [pGet, Expr.v0, Expr.eval, exprWork]
  have := hm.2; have := hp.2; omega

private theorem foldrB_pure_ok (enc : (b : S.Base) → S.den b → List Bool)
    (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t u : Ty S}
    (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (fb : Expr O (t :: u :: Γ) u) (ρ : Env Γ)
    (XElem : t.denote → Prop) (AccInv : ℕ → u.denote → Prop) (Bl Bz Bf : ℕ) (hK : Fits w K)
    (hl : exprFitsW w enc l ρ ∧ (∀ x ∈ (l.eval ρ).take K, XElem x) ∧ exprWork wf l ρ ≤ Bl)
    (hz : exprFitsW w enc z ρ ∧ AccInv 0 (z.eval ρ) ∧ exprWork wf z ρ ≤ Bz)
    (hfb : ∀ j x acc, j < ((l.eval ρ).take K).length → XElem x → AccInv j acc →
      exprFitsW w enc fb (.cons x (.cons acc ρ)) ∧
        AccInv (j + 1) (fb.eval (.cons x (.cons acc ρ))) ∧
        exprWork wf fb (.cons x (.cons acc ρ)) ≤ Bf) :
    exprFitsW w enc (.foldrB K l z fb) ρ ∧
      AccInv ((l.eval ρ).take K).length ((Expr.foldrB K l z fb).eval ρ) ∧
      exprWork wf (.foldrB K l z fb) ρ ≤ Bl + Bz + K * Bf := by
  have hlenK : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
  have hdrop : ∀ m : ℕ, m ≤ ((l.eval ρ).take K).length →
      AccInv m ((((l.eval ρ).take K).drop (((l.eval ρ).take K).length - m)).foldr
        (fun y acc => fb.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
      foldrX (fun y acc => fb.eval (.cons y (.cons acc ρ)))
        (fun y acc => exprWork wf fb (.cons y (.cons acc ρ)))
        (((l.eval ρ).take K).drop (((l.eval ρ).take K).length - m)) (z.eval ρ) ≤ m * Bf := by
    intro m; induction m with
    | zero => intro _; rw [Nat.sub_zero, List.drop_length]; exact ⟨hz.2.1, Nat.zero_le _⟩
    | succ m ih =>
        intro hm
        have hlt : ((l.eval ρ).take K).length - (m + 1) < ((l.eval ρ).take K).length := by omega
        have heqDrop : ((l.eval ρ).take K).drop (((l.eval ρ).take K).length - (m + 1)) =
            ((l.eval ρ).take K)[((l.eval ρ).take K).length - (m + 1)] ::
              ((l.eval ρ).take K).drop (((l.eval ρ).take K).length - m) := by
          rw [List.drop_eq_getElem_cons hlt, show ((l.eval ρ).take K).length - (m + 1) + 1 =
            ((l.eval ρ).take K).length - m by omega]
        obtain ⟨hinv, hwk⟩ := ih (Nat.le_of_succ_le hm)
        have hstep := hfb m ((l.eval ρ).take K)[((l.eval ρ).take K).length - (m + 1)] _
          (by omega) (hl.2.1 _ (List.getElem_mem hlt)) hinv
        rw [heqDrop, List.foldr_cons]; refine ⟨hstep.2.1, ?_⟩
        dsimp only [foldrX]; rw [Nat.succ_mul]
        have := hstep.2.2; have := hwk; omega
  refine ⟨⟨hK, hl.1, hz.1, fun j x hjx => ?_⟩, ?_, ?_⟩
  · obtain ⟨hjlt, rfl⟩ := List.getElem?_eq_some_iff.mp hjx
    have hacc := (hdrop (((l.eval ρ).take K).length - (j + 1)) (Nat.sub_le _ _)).1
    rw [show ((l.eval ρ).take K).length - (((l.eval ρ).take K).length - (j + 1)) =
      j + 1 by omega] at hacc
    exact (hfb _ ((l.eval ρ).take K)[j] _ (by omega) (hl.2.1 _ (List.getElem_mem hjlt)) hacc).1
  · have h := (hdrop ((l.eval ρ).take K).length le_rfl).1; rwa [Nat.sub_self, List.drop_zero] at h
  · have h := (hdrop ((l.eval ρ).take K).length le_rfl).2; rw [Nat.sub_self, List.drop_zero] at h
    exact (Nat.add_le_add (Nat.add_le_add hl.2.2 hz.2.2)
      (h.trans (Nat.mul_le_mul_right Bf hlenK))).trans (by omega)

private theorem ty_io_opt_none (t : Ty S) : (Ty.opt t).io none = 1 := rfl
private theorem ty_io_opt_some (t : Ty S) (x : t.denote) : (Ty.opt t).io (some x) = 1 + t.io x := rfl
private theorem ty_io_prod (t u : Ty S) (x : t.denote) (y : u.denote) :
    (Ty.prod t u).io (x, y) = 1 + t.io x + u.io y := rfl

section QuerySubsetBridge

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem gsupp_wireEval_eq_of_queriesIn {A₁ A₂ : AnsPred I} {U : I.Tag → Prop}
    (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : QueriesIn U c) (ρ : Env Γ) :
    gsupp I A₁ (Computational.Proofs.WordRAM.Compile.Interface.wireEval c ρ) =
      gsupp I A₂ (Computational.Proofs.WordRAM.Compile.Interface.wireEval c ρ) :=
  Computational.Proofs.WordRAM.Compile.CompXBCongrA.wireEval_gsupp_congr A₁ A₂ hA c hc ρ

private theorem compFitsW_iff_of_queriesIn {enc : (b : S.Base) → S.den b → List Bool}
    {A₁ A₂ : AnsPred I} {U : I.Tag → Prop} (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c → ∀ ρ : Env Γ,
      Computational.Proofs.WordRAM.Compile.Spec.compFitsW w enc A₁ c ρ ↔
        Computational.Proofs.WordRAM.Compile.Spec.compFitsW w enc A₂ c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .bind c k, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      rw [compFitsW_iff_of_queriesIn hA c hc.1 ρ, gsupp_wireEval_eq_of_queriesIn hA c hc.1 ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr_right fun _ => compFitsW_iff_of_queriesIn hA k hc.2 (.cons x ρ)
  | _, _, .ite b c d, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      cases b.eval ρ <;> exact and_congr_right fun _ =>
        compFitsW_iff_of_queriesIn hA _ (by first | exact hc.2 | exact hc.1) ρ
  | _, _, .caseOpt e n s, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      cases e.eval ρ with
      | none => exact and_congr_right fun _ => compFitsW_iff_of_queriesIn hA n hc.1 ρ
      | some x => exact and_congr_right fun _ => compFitsW_iff_of_queriesIn hA s hc.2 (.cons x ρ)
  | _, _, .caseSum e l r, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      cases e.eval ρ with
      | inl x => exact and_congr_right fun _ => compFitsW_iff_of_queriesIn hA l hc.1 (.cons x ρ)
      | inr y => exact and_congr_right fun _ => compFitsW_iff_of_queriesIn hA r hc.2 (.cons y ρ)
  | _, _, .query g e, hq, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      exact and_congr_right fun _ => forall_congr' fun y => imp_congr_left (hA g hq (e.eval ρ) y)
  | _, _, .iter _ e body, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ => by
        have hg : gsupp I A₁ (ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval body (.cons a ρ)) j (e.eval ρ)) =
            gsupp I A₂ (ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval body (.cons a ρ)) j (e.eval ρ)) :=
          gsupp_wireEval_eq_of_queriesIn hA (.iter j e body) hc ρ
        rw [hg]
        exact forall₂_congr fun a _ =>
          and_congr_right fun _ => compFitsW_iff_of_queriesIn hA body hc (.cons a ρ)
  | _, _, .findM _ _ p, hc, ρ | _, _, .anyM _ _ p, hc, ρ | _, _, .mapM _ _ p, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun x _ => compFitsW_iff_of_queriesIn hA p hc (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr_left fun _ => compFitsW_iff_of_queriesIn hA p hc (.cons x ρ)
  | _, _, .foldM _ l z f, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun j _ => forall₂_congr fun x _ => by
          have hg : gsupp I A₁ (ReductionDsl.foldML (fun x a =>
                Computational.Proofs.WordRAM.Compile.Interface.wireEval f (.cons x (.cons a ρ)))
                (z.eval ρ) ((l.eval ρ).take j)) =
              gsupp I A₂ (ReductionDsl.foldML (fun x a =>
                Computational.Proofs.WordRAM.Compile.Interface.wireEval f (.cons x (.cons a ρ)))
                (z.eval ρ) ((l.eval ρ).take j)) :=
            gsupp_wireEval_eq_of_queriesIn hA (.foldM j l z f) hc ρ
          rw [hg]
          exact forall₂_congr fun a _ =>
            and_congr_right fun _ => compFitsW_iff_of_queriesIn hA f hc (.cons x (.cons a ρ))

private theorem dynX_eq_of_queriesIn {A₁ A₂ : AnsPred I} {W₁ W₂ : SiteD O I} {U : I.Tag → Prop}
    (hWf : W₁.f = W₂.f) (hWs : W₁.s = W₂.s) (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    (hWq : ∀ g, U g → ∀ x, W₁.q g x = W₂.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c → ∀ ρ : Env Γ,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX A₁ W₁ c ρ =
        Computational.Proofs.WordRAM.Compile.DynSites.dynX A₂ W₂ c ρ
  | _, _, .ret _, _, _ => by simp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX, hWf]
  | _, _, .sample _ _, _, _ => by
      simp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX, hWf, hWs]
  | _, _, .query g e, hq, ρ => by
      simp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX, hWf, hWq g hq (e.eval ρ)]
  | _, _, .bind c k, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]
      rw [dynX_eq_of_queriesIn hWf hWs hA hWq c hc.1 ρ, gsupp_wireEval_eq_of_queriesIn hA c hc.1 ρ]
      congr 1; congr 1; ext v
      exact exists_congr fun x => and_congr_right fun _ => by
        dsimp only; rw [dynX_eq_of_queriesIn hWf hWs hA hWq k hc.2 (.cons x ρ)]
  | _, _, .ite b c d, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]; rw [hWf]
      cases b.eval ρ
      · simp only [Bool.false_eq_true, ↓reduceIte, dynX_eq_of_queriesIn hWf hWs hA hWq d hc.2 ρ]
      · simp only [↓reduceIte, dynX_eq_of_queriesIn hWf hWs hA hWq c hc.1 ρ]
  | _, _, .caseOpt e n s, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]; rw [hWf]
      cases e.eval ρ with
      | none => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq n hc.1 ρ)
      | some x => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq s hc.2 (.cons x ρ))
  | _, _, .caseSum e l r, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]; rw [hWf]
      cases e.eval ρ with
      | inl x => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq l hc.1 (.cons x ρ))
      | inr y => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq r hc.2 (.cons y ρ))
  | _, _, .iter n e body, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]; rw [hWf]
      have hset : {v | ∃ k < n, ∃ a ∈ gsupp I A₁ (ReductionDsl.iterM (fun a =>
            Computational.Proofs.WordRAM.Compile.Interface.wireEval body (.cons a ρ)) k (e.eval ρ)),
            v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A₁ W₁ body (.cons a ρ)} =
          {v | ∃ k < n, ∃ a ∈ gsupp I A₂ (ReductionDsl.iterM (fun a =>
            Computational.Proofs.WordRAM.Compile.Interface.wireEval body (.cons a ρ)) k (e.eval ρ)),
            v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A₂ W₂ body (.cons a ρ)} := by
        ext v; refine exists_congr fun k => and_congr_right fun _ => exists_congr fun a => ?_
        have hg : gsupp I A₁ (ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval body (.cons a ρ)) k (e.eval ρ)) =
            gsupp I A₂ (ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval body (.cons a ρ)) k (e.eval ρ)) :=
          gsupp_wireEval_eq_of_queriesIn hA (.iter k e body) hc ρ
        rw [hg, dynX_eq_of_queriesIn hWf hWs hA hWq body hc (.cons a ρ)]
      rw [hset]
  | _, _, .findM _ _ p, hc, ρ | _, _, .anyM _ _ p, hc, ρ | _, _, .mapM _ _ p, hc, ρ
  | _, _, .consumeFirstM _ _ p _, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]; rw [hWf]
      congr 1; congr 1; funext x; rw [dynX_eq_of_queriesIn hWf hWs hA hWq p hc (.cons x ρ)]
  | _, _, .foldM K l z f, hc, ρ => by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX]; rw [hWf]
      have hset : {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
            ∃ acc ∈ gsupp I A₁ (ReductionDsl.foldML (fun x a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval f (.cons x (.cons a ρ)))
              (z.eval ρ) ((l.eval ρ).take k)),
            v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A₁ W₁ f
              (.cons x (.cons acc ρ))} =
          {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
            ∃ acc ∈ gsupp I A₂ (ReductionDsl.foldML (fun x a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval f (.cons x (.cons a ρ)))
              (z.eval ρ) ((l.eval ρ).take k)),
            v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A₂ W₂ f
              (.cons x (.cons acc ρ))} := by
        ext v
        refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
          and_congr_right fun _ => exists_congr fun acc => ?_
        have hg : gsupp I A₁ (ReductionDsl.foldML (fun x a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval f (.cons x (.cons a ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) =
            gsupp I A₂ (ReductionDsl.foldML (fun x a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval f (.cons x (.cons a ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) :=
          gsupp_wireEval_eq_of_queriesIn hA (.foldM k l z f) hc ρ
        rw [hg, dynX_eq_of_queriesIn hWf hWs hA hWq f hc (.cons x (.cons acc ρ))]
      rw [hset]

private theorem sessOK_of_queriesIn {enc : (b : S.Base) → S.den b → List Bool}
    {A₁ A₂ : AnsPred I} {W₁ W₂ : SiteD O I} {U : I.Tag → Prop} (hWf : W₁.f = W₂.f)
    (hWs : W₁.s = W₂.s) (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    (hWq : ∀ g, U g → ∀ x, W₁.q g x = W₂.q g x) {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ} (hc : QueriesIn U c)
    (h : SessOK w enc A₂ W₂ P c Q B) : SessOK w enc A₁ W₁ P c Q B where
  fits ρ hp hρ := (compFitsW_iff_of_queriesIn hA c hc ρ).mpr (h.fits ρ hp hρ)
  post ρ hp hρ y hy := h.post ρ hp hρ y ((gsupp_wireEval_eq_of_queriesIn hA c hc ρ) ▸ hy)
  dyn ρ hp hρ := (dynX_eq_of_queriesIn hWf hWs hA hWq c hc ρ).le.trans (h.dyn ρ hp hρ)

private def CompNoSQ : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      CompNoSQ c ∧ CompNoSQ k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => CompNoSQ b
  | _, _, .sample _ _ | _, _, .query _ _ => False

private theorem queriesIn_liftC_noSQ {ι' : Type} {T' : OracleSpec ι'} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T'}
    {U : (withOpQ I Emb tbl stbl).Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => ∀ (h : (tbl o).isSome = true), U (.inl ⟨o, h⟩)) c →
      CompNoSQ c → QueriesIn U (liftC I Emb tbl stbl c)
  | _, _, .ret e, ho, _ => queriesIn_liftE e ho
  | _, _, .bind c k, ho, hns =>
      ⟨queriesIn_liftC_noSQ c ho.1 hns.1, queriesIn_liftC_noSQ k ho.2 hns.2⟩
  | _, _, .ite b c d, ho, hns | _, _, .caseOpt b c d, ho, hns | _, _, .caseSum b c d, ho, hns => by
      simp only [liftC]; split_ifs
      · exact ⟨queriesIn_liftC_noSQ c ho.2.1 hns.1, queriesIn_liftC_noSQ d ho.2.2 hns.2⟩
      · exact ⟨queriesIn_liftE b ho.1, (queriesIn_renameM _ _).2 (queriesIn_liftC_noSQ c ho.2.1 hns.1),
          (queriesIn_renameM _ _).2 (queriesIn_liftC_noSQ d ho.2.2 hns.2)⟩
  | _, _, .sample _ _, _, hns | _, _, .query _ _, _, hns => hns.elim
  | _, _, .iter _ e b, ho, hns | _, _, .findM _ e b, ho, hns | _, _, .anyM _ e b, ho, hns
  | _, _, .mapM _ e b, ho, hns => by
      simp only [liftC]; split_ifs
      · exact queriesIn_liftC_noSQ b ho.2 hns
      · exact ⟨queriesIn_liftE e ho.1, (queriesIn_renameM _ _).2 (queriesIn_liftC_noSQ b ho.2 hns)⟩
  | _, _, .consumeFirstM _ l p mk, ho, hns => by
      simp only [liftC]; split_ifs
      · exact queriesIn_liftC_noSQ p ho.2.1 hns
      · exact ⟨queriesIn_liftE l ho.1, ⟨(queriesIn_renameM _ _).2 (queriesIn_liftE mk ho.2.2), trivial⟩,
          ⟨trivial, (queriesIn_renameM _ _).2 (queriesIn_liftC_noSQ p ho.2.1 hns)⟩, trivial⟩
  | _, _, .foldM _ l z f, ho, hns => by
      simp only [liftC]; split_ifs
      · exact queriesIn_liftC_noSQ f ho.2.2 hns
      · exact ⟨queriesIn_liftE l ho.1, (queriesIn_renameM _ _).2 (queriesIn_liftE z ho.2.1),
          (queriesIn_renameM _ _).2 (queriesIn_liftC_noSQ f ho.2.2 hns)⟩

end QuerySubsetBridge

end GenericHelpers

private abbrev EU8 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U8
private abbrev EU32 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U32
private abbrev EU64 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U64
private abbrev EBV256 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV256
private abbrev EBV512 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512
private abbrev EB {ℓ : ℕ} (bw : ℕ+) : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B bw
private abbrev EVnT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnT
private abbrev EChainT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainT
private abbrev EPartsT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrStatePartsT

private def isSpqrChainOp : AtomicSpqrKemOp → Bool
  | .spqrChainFromVn | .spqrChainAddEpoch | .spqrChainNextKey => true
  | _ => false

private def isE2ESpqrChainOp :
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp → Bool
  | .spqrChainFromVn | .spqrChainAddEpoch | .spqrChainNextKey => true
  | _ => false

private def isE2EAllowedSpqrChainOp :
    E2EPureOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECurveCheckOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp) → Prop
  | .inl _ => True
  | .inr (.inr c) => isE2ESpqrChainOp c = true
  | .inr (.inl _) => False

local macro "scalar_io" : tactic =>
  `(tactic| (simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
    Ops.ioW, U8, U32, U64, BV256, B, PB, PK, Ty.io, atomicSig, AtomicSort.io]; norm_num))

local macro "scalar_cost" : tactic =>
  `(tactic| (simp only [atomicPureOps, AtomicPureOp.cost]; norm_num))

/-! ## §3. Shared `CryptoSOKCtx` Parameterized Engine -/

/-- Bundled cryptographic `SessOK` regime context unifying all internal SPQR, wire/curve, and
snapshot-decryption proofs under a single parameterized record. -/
private structure CryptoSOKCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hℓ : ℓ < 10 ^ 6
  A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))
  qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
  hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc

section CryptoSOKImpl

set_option linter.unusedSectionVars false

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type}
  {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "aOps" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "sTbl" => sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam
local notation "sBaseI" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "lReE" => liftSessReE C K_ml Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K_ml Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "eOps" => e2eOps ℓ zeroPqxdhPrims C K_ml decT encT
local notation "csLiftE" => liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "csLiftCE" => liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)

local notation "CCtx" => CryptoSOKCtx ℓ w Pt C K_ml Dh encPt encT decT lam W I

private theorem CryptoSOKCtx.hw0 (ctx : CCtx) : 0 < w := by have := ctx.hw64; omega
private theorem CryptoSOKCtx.hPt768 (ctx : CCtx) : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
  fun p => (ctx.hPt p).trans (by decide)
private theorem CryptoSOKCtx.h2pow (ctx : CCtx) : 2 ^ 64 ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by decide) ctx.hw64
private theorem CryptoSOKCtx.fits64 (ctx : CCtx) {n : ℕ} (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn ctx.h2pow
private noncomputable abbrev CryptoSOKCtx.WD (ctx : CCtx) := WD16 ctx.hw0 ctx.qc
private abbrev CryptoSOKCtx.OK (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  SOKw ctx.A ctx.WD (Γ := Γ) (t := t)
private abbrev CryptoSOKCtx.lE (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  lReE ctx.hw0 (Γ := Γ) (t := t)
private abbrev CryptoSOKCtx.lC (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  lReC ctx.hw0 (Γ := Γ) (t := t)

/-! ### §3A. Primitive Query Combinators & `SessOK` Control Rules -/

local macro "rw_primOp_lift" ctx:term:max g1:term:max e:term:max a:term:max : tactic =>
  `(tactic| (
    dsimp only [CryptoSOKCtx.lE]
    rw [show lReE ($ctx).hw0 $e = .bind (lReE ($ctx).hw0 $a)
        (.bind (Comp.query (I := reSampI sBaseI (sReFn ($ctx).hw0)) (.inl $g1) .v0) (.ret .v0)) from
      congrArg (reSampC _) (dropSamplePtC_eq_poly
        (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl
          (ptStbl ℓ Pt W I) (.ret $a))
          (.bind (Comp.query (I := withAtomicSmp
            (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) (.inl $g1) .v0) (.ret .v0)))
        rfl _ (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl (.ret $a), rfl⟩))]))

private theorem primCryptoQuery_lay_sessOK (ctx : CCtx)
    (g₁ : { o // (sTbl o).isSome = true }) (qbits : ℕ) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {ca : Comp aOps (reSampI sBaseI (sReFn ctx.hw0)) Γ ((sBaseI).dom (.inl g₁))} {Ba Bq : ℕ}
    (ha : ctx.OK P ca (fun _ va =>
      (layEnc sEnc (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) va).length ≤ qbits) Ba)
    (hBq : let codTy := (sBaseI).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o | none => outerPrimCap ℓ
      primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
        (sLayPtK codTy + 2) * cap + sLayPtK codTy + w + 33000 ≤ Bq) :
    let codTy := (sBaseI).cod (.inl g₁)
    let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
      | some o => sessOpAnsCap ℓ o | none => outerPrimCap ℓ
    ctx.OK P (.bind ca (.bind (Comp.query (I := reSampI sBaseI (sReFn ctx.hw0)) (.inl g₁) .v0)
      (.ret .v0)))
      (fun _ y => SatE codTy (primAnsShp ℓ cap 0 codTy) y ∧
        (layEnc sEnc (sLayPt ℓ Pt codTy (adm_noTbl codTy (cod_adm_of_primTag (I := I) g₁)))
          y).length ≤ cap ∧
        (isFixedShpTy codTy = true → SatE codTy (primAnsShp ℓ 0 0 codTy) y))
      (Ba + Bq) := by
  intro codTy cap
  have hcapLe : cap ≤ outerPrimCap ℓ := by
    dsimp only [cap]
    cases sessOpOfBaseTag (I := I) (.inl g₁) with
    | none => exact le_rfl
    | some o => exact sessOpAnsCap_le_primCap ℓ o
  have hcapFits : Fits w cap := ctx.fits64 (lt_of_le_of_lt hcapLe
    (lt_trans (by dsimp only [outerPrimCap]; have := ctx.hℓ; omega : outerPrimCap ℓ < 2 ^ 30)
      (by norm_num)))
  have hcaps := caps_primAnsShp ctx.hw64 ctx.hℓ hcapFits (Nat.two_pow_pos w) codTy
  have hq := SessOK.query (I := reSampI sBaseI (sReFn ctx.hw0)) (W := ctx.WD) (.inl g₁) .v0
    (Be := 0) (Bq := Bq)
    (P := fun ρ' => P (envTl ρ') ∧
      (layEnc sEnc (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) (envHd ρ')).length ≤ qbits)
    (Q := fun _ y => SatE codTy (primAnsShp ℓ cap 0 codTy) y ∧
      (layEnc sEnc (sLayPt ℓ Pt codTy (adm_noTbl codTy (cod_adm_of_primTag (I := I) g₁)))
        y).length ≤ cap ∧
      (isFixedShpTy codTy = true → SatE codTy (primAnsShp ℓ 0 0 codTy) y))
    (fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨va, _⟩
      exact ⟨trivial, le_rfl, (ctx.hCrypto.xq_prim g₁ qbits va hp'.2).trans hBq⟩)
    (fun ρ' _ _ y hy => by
      rcases ρ' with _ | ⟨va, _⟩
      obtain ⟨hlay, hnl⟩ := ctx.hCrypto.ans_prim g₁ va y hy
      have hsat := sat_primAnsShp_of_layEnc ctx.hPt768 codTy
        (cod_adm_of_primTag (I := I) g₁) y hlay hnl
      exact ⟨valFitsW_of_sat sEnc w codTy _ y hcaps hsat, hsat, hlay,
        fun hf => sat_primAnsShp_of_isFixedShpTy ctx.hPt768 codTy hf y⟩)
  exact (SessOK.bind ha (SessOK.bind hq (SessOK.ret ctx.A ctx.WD (e := .v0) (B := 0)
    (fun _ _ _ => trivial) (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _⟩; exact hp''.2)
    (fun _ _ _ => le_rfl)))) <~ (by omega)

private theorem liftSessReE_spqrOp_lay_sessOK (ctx : CCtx) (o : AtomicSpqrKemOp) (qbits : ℕ)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {a : Expr aOps Γ (o.dom ℓ Pt)} {Ba : ℕ}
    (ha : ctx.OK P (ctx.lE a) (fun _ va =>
      (layEnc sEnc (sLayPt ℓ Pt (o.dom ℓ Pt) (noTbl_of_check _ (by cases o <;> rfl))) va).length ≤
        qbits) Ba) :
    let cap := sessOpAnsCap ℓ (.spqr o)
    ctx.OK P (ctx.lE (sessSpqrKemOp o a))
      (fun _ y => SatE (o.cod ℓ Pt) (primAnsShp ℓ cap 0 (o.cod ℓ Pt)) y ∧
        (layEnc sEnc (sLayPt ℓ Pt (o.cod ℓ Pt) (adm_noTbl _ (spqrCod_adm o))) y).length ≤ cap ∧
        (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + qbits) +
        (sLayPtK (o.cod ℓ Pt) + 2) * sessOpAnsCap ℓ (.spqr o) +
        sLayPtK (o.cod ℓ Pt) + w + 33000) := by
  intro cap
  let g₁ : { op // (sTbl op).isSome = true } := ⟨.inr o, rfl⟩
  rw_primOp_lift ctx g₁ (sessSpqrKemOp o a) a
  have htag : sessOpOfBaseTag (I := I) (.inl g₁) = some (.spqr o) := by cases o <;> rfl
  have hBq : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
        (sLayPtK ((sBaseI).cod (.inl g₁)) + 2) * (match sessOpOfBaseTag (I := I) (.inl g₁) with
          | some op => sessOpAnsCap ℓ op | none => outerPrimCap ℓ) +
        sLayPtK ((sBaseI).cod (.inl g₁)) + w + 33000 ≤
      (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + qbits) +
        (sLayPtK (o.cod ℓ Pt) + 2) * sessOpAnsCap ℓ (.spqr o) +
        sLayPtK (o.cod ℓ Pt) + w + 33000 := by
    rw [htag]; cases o <;> (
      dsimp only [g₁, primQuerySlope, primHmacTagExtra, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, spqrTbl,
        atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
        ReductionDsl.atomicSpqrKemOps, Ops.sum]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]; exact le_rfl)
  exact (primCryptoQuery_lay_sessOK ctx g₁ qbits
    (ha.conseq (fun _ h => h) (fun _ _ _ h => by cases o <;> exact h) le_rfl) hBq).conseq
    (fun _ h => h) (fun _ _ _ hy => by rw [htag] at hy; cases o <;> exact hy)
    (by simp only [Nat.add_assoc]; exact le_rfl)

private theorem liftSessReE_symOp_sessOK (ctx : CCtx) (o : AtomicSymOp) (sh : Shp (o.dom ℓ Pt))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {a : Expr aOps Γ (o.dom ℓ Pt)} {Ba : ℕ}
    (ha : ctx.OK P (ctx.lE a) (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    let cap := sessOpAnsCap ℓ (.sym o)
    ctx.OK P (ctx.lE (sessSymOp o a))
      (fun _ y => SatE (o.cod ℓ Pt) (primAnsShp ℓ cap 0 (o.cod ℓ Pt)) y ∧
        (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + 97 * (24 + (match o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) +
        tyDomBits (o.dom ℓ Pt) sh) + 632 * sessOpAnsCap ℓ (.sym o) + w + 33630) := by
  intro cap
  let g₁ : { op // (sTbl op).isSome = true } := ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩
  rw_primOp_lift ctx g₁ (sessSymOp o a) a
  have htag : sessOpOfBaseTag (I := I) (.inl g₁) = some (.sym o) := by cases o <;> rfl
  have hK : sLayPtK ((sBaseI).cod (.inl g₁)) ≤ 630 := by
    cases o <;> (
      dsimp only [g₁, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        fig8Tbl, fsTbl, symTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops,
        ReductionDsl.atomicFsOps, ReductionDsl.atomicSymOps, Ops.sum, sLayPtK, AtomicSymOp.cod,
        B, BV128, BV256, PK, PlainT, U32]
      decide)
  have hBq : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK ((sBaseI).cod (.inl g₁)) + 2) * (match sessOpOfBaseTag (I := I) (.inl g₁) with
          | some op => sessOpAnsCap ℓ op | none => outerPrimCap ℓ) +
        sLayPtK ((sBaseI).cod (.inl g₁)) + w + 33000 ≤
      97 * (24 + (match (generalizing := false) o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) +
        tyDomBits (o.dom ℓ Pt) sh) + 632 * sessOpAnsCap ℓ (.sym o) + w + 33630 := by
    simp only [htag]
    have h1 : primQuerySlope g₁ = 97 := rfl
    have h2 : primHmacTagExtra g₁ =
        (match (generalizing := false) o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) := by
      cases o <;> rfl
    rw [h1, h2]
    have hK' : sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod (.inl g₁)) ≤ 630 := hK
    have hm := Nat.mul_le_mul_right (sessOpAnsCap ℓ (.sym o)) (by omega : sLayPtK
      ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod (.inl g₁)) + 2 ≤ 632)
    omega
  exact (primCryptoQuery_lay_sessOK ctx g₁ (tyDomBits (o.dom ℓ Pt) sh)
    (ha.conseq (fun _ h => h) (fun _ va _ hva => by
      cases o <;> exact layEnc_len_le_tyDomBits _ (noTbl_of_check _ rfl) sh va hva) le_rfl)
    hBq).conseq (fun _ h => h) (fun _ _ _ hy => by rw [htag] at hy; cases o <;> exact ⟨hy.1, hy.2.2⟩)
    (by cases o <;> simp only [Nat.add_assoc] <;> exact le_rfl)

private theorem liftSessReE_ptDec_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {a : Expr aOps Γ PK} {Ba : ℕ} (ha : ctx.OK P (ctx.lE a) (fun _ va => SatE PK (2, 256) va) Ba) :
    ctx.OK P (ctx.lE (sessPtDecOp .ptDecPk a)) (fun _ y => SatE (.opt PtT) (1, 768) y)
      (Ba + w + 800000) := by
  let g₁ : { op // (sTbl op).isSome = true } := ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩
  rw_primOp_lift ctx g₁ (sessPtDecOp .ptDecPk a) a
  let K0 := sLayPtK ((sBaseI).cod (.inl g₁))
  have hK : K0 ≤ 600 := by
    dsimp only [K0, g₁, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
      Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      fig8Tbl, ptDecTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops, atomicPtDecOps, Ops.sum,
      sLayPtK, PtT]
    decide
  have hBq : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + tyDomBits (PK (ℓ := ℓ) (Pt := Pt))
        (2, 256)) + (K0 + 2) * (match sessOpOfBaseTag (I := I) (.inl g₁) with
          | some op => sessOpAnsCap ℓ op | none => outerPrimCap ℓ) + K0 + w + 33000 ≤
      w + 800000 := by
    have htag : sessOpOfBaseTag (I := I) (.inl g₁) = some .ptDec := rfl
    have hdom : tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256) ≤ 1000 := by
      dsimp only [tyDomBits, PK, B]; decide
    have hcap : sessOpAnsCap ℓ .ptDec = 1024 := rfl
    rw [htag]; dsimp only; rw [hcap]
    have h1 : primQuerySlope g₁ = 97 := rfl; have h2 : primHmacTagExtra g₁ = 0 := rfl
    rw [h1, h2]
    have hm := Nat.mul_le_mul_right 1024 (by omega : K0 + 2 ≤ 602)
    omega
  exact (primCryptoQuery_lay_sessOK ctx g₁ (tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256))
    (ha.conseq (fun _ h => h) (fun _ va _ hva =>
      layEnc_len_le_tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (noTbl_of_check _ rfl) (2, 256) va hva)
      le_rfl) hBq).conseq (fun _ h => h)
    (fun _ y _ _ => sat_primAnsShp_of_isFixedShpTy ctx.hPt768 (.opt PtT) rfl y)
    (by simp only [Nat.add_assoc]; exact le_rfl)

private theorem liftSessReC_bind_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop}
    {c : Comp aOps (withAtomicSmp I) Γ a} {k : Comp aOps (withAtomicSmp I) (a :: Γ) b}
    {B₁ B₂ B : ℕ} (hc : ctx.OK P (ctx.lC c) R B₁)
    (hk : ctx.OK (fun ρ' => P (envTl ρ') ∧ R (envTl ρ') (envHd ρ')) (ctx.lC k)
      (fun ρ' y => Q (envTl ρ') y) B₂) (hB : B₁ + B₂ ≤ B) :
    ctx.OK P (ctx.lC (.bind c k)) Q B := by
  dsimp only [CryptoSOKCtx.lC]; rw [liftSessReC_bind]; exact (SessOK.bind hc hk) <~ hB

private theorem liftSessReC_ite_qFree_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {b : Expr aOps Γ .bool}
    {c d : Comp aOps (withAtomicSmp I) Γ t} {Bb Bt B : ℕ} (hq : qFree sTbl b = true)
    (hb : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc b ρ ∧ exprWork ctx.WD.f b ρ ≤ Bb)
    (ht : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = true) (ctx.lC c) Q Bt)
    (hf : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = false) (ctx.lC d) Q Bt) (hB : Bb + Bt ≤ B) :
    ctx.OK P (ctx.lC (.ite b c d)) Q B := by
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_ite_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 b c d hq]
  exact (SessOK.ite hb ht hf) <~ hB

private theorem liftSessReC_caseOpt_qFree_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → b.denote → Prop} (Qa : Env Γ → a.denote → Prop)
    {e : Expr aOps Γ (.opt a)} {n : Comp aOps (withAtomicSmp I) Γ b}
    {s : Comp aOps (withAtomicSmp I) (a :: Γ) b} {Be Bn B : ℕ} (hq : qFree sTbl e = true)
    (he : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc e ρ ∧ exprWork ctx.WD.f e ρ ≤ Be ∧ ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : ctx.OK (fun ρ => P ρ ∧ e.eval ρ = none) (ctx.lC n) Q Bn)
    (hs : ctx.OK (fun ρ' => (P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) ∧
      Qa (envTl ρ') (envHd ρ')) (ctx.lC s) (fun ρ' y => Q (envTl ρ') y) Bn) (hB : Be + Bn ≤ B) :
    ctx.OK P (ctx.lC (.caseOpt e n s)) Q B := by
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_caseOpt_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 e n s hq]
  exact (SessOK.caseOpt (Qa := fun ρ x => e.eval ρ = some x ∧ Qa ρ x)
    (fun ρ hp hρ => let ⟨hf, hw, hqa⟩ := he ρ hp hρ; ⟨hf, hw, fun x hx => ⟨hx, hqa x hx⟩⟩) hn
    (hs.conseq (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ _ h => h) le_rfl)) <~ hB

private theorem liftSessReE_ret_qFree_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {e : Expr aOps Γ t} {B : ℕ}
    (hq : qFree sTbl e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork ctx.WD.f e ρ ≤ B) :
    ctx.OK P (ctx.lE e) Q B := by
  dsimp only [CryptoSOKCtx.lE]
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 e hq]
  exact SessOK.ret ctx.A ctx.WD (fun ρ hp hρ => (h ρ hp hρ).1)
    (fun ρ hp hρ => (h ρ hp hρ).2.1) (fun ρ hp hρ => (h ρ hp hρ).2.2)

private theorem liftSessReC_ret_qFree_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {e : Expr aOps Γ t} {B : ℕ}
    (hq : qFree sTbl e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork ctx.WD.f e ρ ≤ B) :
    ctx.OK P (ctx.lC (.ret e)) Q B :=
  liftSessReE_ret_qFree_sessOK ctx hq h

private theorem liftSessReE_none_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → Option a.denote → Prop} {B : ℕ}
    (hQ : ∀ ρ, P ρ → Q ρ none) : ctx.OK P (ctx.lE (.none : Expr _ Γ (.opt a))) Q B :=
  liftSessReE_ret_qFree_sessOK ctx rfl fun ρ hp _ => ⟨trivial, hQ ρ hp, Nat.zero_le _⟩

private theorem ret_none_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {B : ℕ} :
    ctx.OK P (ctx.lC (.ret (.none : Expr _ Γ (.opt a)))) (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  liftSessReE_none_sessOK ctx fun _ _ _ h => nomatch h

private theorem liftSessReC_caseOpt_v0_none_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env (.opt a :: Γ) → Prop} {R : Env (.opt a :: Γ) → b.denote → Prop}
    (Qa : Env (.opt a :: Γ) → a.denote → Prop)
    {s : Comp aOps (withAtomicSmp I) (a :: .opt a :: Γ) (.opt b)} {B : ℕ}
    (hQa : ∀ ρ, P ρ → ∀ x, envHd ρ = some x → Qa ρ x)
    (hs : ctx.OK (fun ρ' => (P (envTl ρ') ∧ envHd (envTl ρ') = some (envHd ρ')) ∧
      Qa (envTl ρ') (envHd ρ')) (ctx.lC s) (fun ρ' y => ∀ o, y = some o → R (envTl ρ') o) B) :
    ctx.OK P (ctx.lC (.caseOpt .v0 (.ret .none) s)) (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  liftSessReC_caseOpt_qFree_sessOK ctx Qa (Be := 0) (Bn := B) rfl
    (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact ⟨trivial, le_rfl, hQa _ hp⟩)
    (ret_none_sessOK ctx)
    (hs.conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
      (fun _ _ _ h => h) le_rfl) (Nat.zero_add B).le

private theorem liftSessReC_iter_qFree_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a : Ty sSig}
    {P : Env Γ → Prop} (Inv : Env Γ → ℕ → a.denote → Prop) {n : ℕ} {init : Expr aOps Γ a}
    {body : Comp aOps (withAtomicSmp I) (a :: Γ) a} {Bi Bb B : ℕ} (hn : Fits w n)
    (hq : qFree sTbl init = true)
    (hinit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc init ρ ∧ Inv ρ 0 (init.eval ρ) ∧ exprWork ctx.WD.f init ρ ≤ Bi)
    (hstep : ∀ i, i < n → ctx.OK (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') i (envHd ρ'))
      (ctx.lC body) (fun ρ' y => Inv (envTl ρ') (i + 1) y) Bb) (hB : Bi + n * Bb ≤ B) :
    ctx.OK P (ctx.lC (.iter n init body)) (fun ρ y => Inv ρ n y) B := by
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_iter_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 n init body hq]
  exact (SessOK.iter n init _ Inv hn
    (fun ρ hp hρ => let h0 := hinit ρ hp hρ; ⟨h0.1, h0.2.2, h0.2.1⟩) hstep) <~ hB

private theorem orElseOptE_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {α : Ty sSig}
    {P : Env Γ → Prop} {x y : Expr aOps Γ (.opt α)} {Qα : Env Γ → α.denote → Prop} {Bx By : ℕ}
    (hx : ctx.OK P (ctx.lE x) (fun ρ r => ∀ v, r = some v → Qα ρ v) Bx)
    (hy : ctx.OK P (ctx.lE y) (fun ρ r => ∀ v, r = some v → Qα ρ v) By) :
    ctx.OK P (ctx.lE (orElseOptE x y)) (fun ρ r => ∀ v, r = some v → Qα ρ v) (Bx + By) := by
  dsimp only [orElseOptE]
  refine liftSessReE_caseOpt_sessOK hx hy ?_
  exact (liftSessReE_some_sessOK (Qa := fun ρ' v => Qα (envTl ρ') v) (Ba := 0)
    (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨_, _⟩; exact ⟨trivial, hp'.2, le_rfl⟩)).conseq
    (fun _ hp => hp) (fun _ _ _ hv v hvEq => by
      obtain ⟨_, rfl, hqx⟩ := hv; injection hvEq with hv'; subst hv'; exact hqx) (Nat.zero_le By)

private theorem liftSessReE_findSomeOptB_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {α β : Ty sSig}
    {P : Env Γ → Prop} (Ls : ℕ) (hLsFits : Fits w (Ls + 1)) {xs : Expr aOps Γ (.list α)}
    {f : Expr aOps (α :: .opt β :: Γ) (.opt β)} {XElem : Env Γ → α.denote → Prop}
    {Qβ : Env Γ → β.denote → Prop} {Bxs Bf : ℕ}
    (hxs : ctx.OK P (ctx.lE xs) (fun ρ l => ∀ x ∈ l.take Ls, XElem ρ x) Bxs)
    (hf : ctx.OK (fun ρ' => P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ'))
      (ctx.lE f) (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf) :
    ctx.OK P (ctx.lE (findSomeOptB Ls xs f)) (fun ρ y => ∀ b, y = some b → Qβ ρ b)
      (Bxs + Ls * Bf) := by
  have hLs : Fits w Ls := Nat.lt_of_le_of_lt (Nat.le_succ Ls) hLsFits
  let stepE : Expr aOps (α :: .opt β :: Γ) (.opt β) := .caseOpt f .v1 (.some .v0)
  have hstep : ctx.OK (fun ρ' : Env (α :: .opt β :: Γ) =>
      P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ') ∧
        (∀ b, envHd (envTl ρ') = some b → Qβ (envTl (envTl ρ')) b)) (ctx.lE stepE)
      (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf := by
    refine (liftSessReE_caseOpt_sessOK
      (hf.conseq (fun _ hp => ⟨hp.1, hp.2.1⟩) (fun _ _ _ h => h) le_rfl)
      (Bbody := 0)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨trivial, hp'.2.2, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ'' hp'' _ => by
        rcases ρ'' with _ | ⟨_, _⟩
        exact ⟨trivial, fun _ hb => by cases hb; exact hp''.2, le_rfl⟩)) <~ (by omega)
  by_cases hq : qFree sTbl (findSomeOptB Ls xs f) = true
  · have hqxs : qFree sTbl xs = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).1
    have hqst : qFree sTbl stepE = true := (Bool.and_eq_true_iff.mp hq).2
    dsimp only [CryptoSOKCtx.lE] at hxs hstep ⊢
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 _ hq]
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 xs hqxs] at hxs
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 stepE hqst] at hstep
    have hfold : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
        exprFitsW w sEnc (.foldrB Ls xs .none stepE) ρ ∧
        (ValFitsW w sEnc (.opt β) ((Expr.foldrB Ls xs .none stepE).eval ρ) ∧
          ∀ b, (Expr.foldrB Ls xs .none stepE).eval ρ = some b → Qβ ρ b) ∧
        exprWork ctx.WD.f (.foldrB Ls xs .none stepE) ρ ≤ Bxs + 0 + Ls * Bf := fun ρ hp hρ =>
      let hfxs := hxs.fits ρ hp hρ
      foldrB_pure_ok sEnc ctx.WD.f Ls xs .none stepE ρ
        (fun x => ValFitsW w sEnc α x ∧ XElem ρ x)
        (fun _ acc => ValFitsW w sEnc (.opt β) acc ∧ (∀ b, acc = some b → Qβ ρ b)) Bxs 0 Bf hLs
        ⟨hfxs, fun x hx => ⟨(exprFitsW_val w sEnc xs ρ hρ hfxs).2 x (List.mem_of_mem_take hx),
          hxs.post ρ hp hρ _ (pure_mem_gsupp_poly _) x hx⟩, hxs.dyn ρ hp hρ⟩
        ⟨trivial, ⟨trivial, fun _ h => nomatch h⟩, le_rfl⟩
        fun _ x acc _ hx hacc =>
          let ρ' : Env (α :: .opt β :: Γ) := .cons x (.cons acc ρ)
          let hfs := hstep.fits ρ' ⟨hp, hx.2, hacc.2⟩ ⟨hx.1, hacc.1, hρ⟩
          ⟨hfs, ⟨exprFitsW_val w sEnc stepE ρ' ⟨hx.1, hacc.1, hρ⟩ hfs,
            hstep.post ρ' ⟨hp, hx.2, hacc.2⟩ ⟨hx.1, hacc.1, hρ⟩ _ (pure_mem_gsupp_poly _)⟩,
            hstep.dyn ρ' ⟨hp, hx.2, hacc.2⟩ ⟨hx.1, hacc.1, hρ⟩⟩
    exact SessOK.ret ctx.A ctx.WD (fun ρ hp hρ => (hfold ρ hp hρ).1)
      (fun ρ hp hρ => (hfold ρ hp hρ).2.1.2)
      (fun ρ hp hρ => (hfold ρ hp hρ).2.2.trans (by omega))
  · have hqf : qFree sTbl (.foldrB Ls xs .none stepE) = false := Bool.eq_false_iff.mpr hq
    let ξ₃ : ∀ ⦃u⦄, Var Γ u → Var (.opt β :: .list α :: .list α :: Γ) u :=
      fun ⦃_⦄ v => .succ (.succ (.succ v))
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
    let lst : Comp _ J0 (α :: .opt β :: Γ) (.opt β) :=
      liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I) (.ret stepE)
    have hnsst : noSamp (J := J0) isSamplePt (lst.renameM (liftRen (liftRen ξ₃))) = true :=
      (noSamp_renameM_poly (J := J0) isSamplePt (liftRen (liftRen ξ₃)) lst).trans
        (noSamplePt_liftC W I sTbl (.ret stepE))
    have heq : ctx.lE (findSomeOptB Ls xs f) = .bind (ctx.lE xs)
        (.bind (.foldM Ls .v0 .nil (.ret (.cons .v0 .v1))) (.bind (.ret .none)
          (.foldM Ls .v1 .v0 ((ctx.lE stepE).renameM (liftRen (liftRen ξ₃)))))) := by
      dsimp only [CryptoSOKCtx.lE, liftSessReE, liftSessReC]
      rw [dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl
            (ptStbl ℓ Pt W I) (.ret xs))
          (.bind (.foldM Ls .v0 .nil (.ret (.cons .v0 .v1)))
            (.bind (.ret .none) (.foldM Ls .v1 .v0 (lst.renameM (liftRen (liftRen ξ₃)))))))
        (by dsimp only [findSomeOptB, liftC, liftE, guardQ, Comp.wk2, Comp.wk1, Comp.renameM,
              Expr.renameM]
            change (if qFree sTbl (.foldrB Ls xs .none stepE) = true then _ else _) = _
            rw [hqf]; rfl)
        (noSamplePt_liftC W I sTbl (.ret (findSomeOptB Ls xs f)))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl (.ret xs),
          Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, hnsst⟩⟩⟩)]
      dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1; congr 1; congr 1
      rw [dropSamplePtC_renameM_poly (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (liftRen (liftRen ξ₃)) lst (noSamplePt_liftC W I sTbl (.ret stepE)) hnsst,
        reSampC_renameM_poly]
    rw [heq]
    have hrev : ctx.OK (fun ρ₁ : Env (.list α :: Γ) =>
        P (envTl ρ₁) ∧ ∀ x ∈ (envHd ρ₁).take Ls, XElem (envTl ρ₁) x)
        (.foldM Ls .v0 .nil (.ret (.cons .v0 .v1)))
        (fun ρ₁ rev => rev.length ≤ Ls ∧ ∀ x ∈ rev, XElem (envTl ρ₁) x) 0 :=
      (SessOK.foldM (enc := sEnc) (W := ctx.WD) (u := .list α) Ls .v0 .nil (.ret (.cons .v0 .v1))
        (fun ρ₁ x => XElem (envTl ρ₁) x)
        (fun ρ₁ j rev => rev.length = j ∧ ∀ x ∈ rev, XElem (envTl ρ₁) x)
        (Bl := 0) (Bz := 0) (Bf := 0) hLs
        (fun ρ₁ hp₁ _ => by rcases ρ₁ with _ | ⟨_, _⟩; exact ⟨trivial, le_rfl, hp₁.2⟩)
        (fun _ _ _ => ⟨trivial, le_rfl, rfl, fun _ h => by cases h⟩)
        fun j hjLs => SessOK.ret ctx.A ctx.WD
          (fun ρf hpf _ => by
            rcases ρf with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            exact ⟨trivial, trivial, lt_of_le_of_lt (by
              simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, Env.get_cons_zero,
                Env.get_cons_succ] at hpf ⊢
              rw [hpf.2.2.1]; exact Nat.succ_le_of_lt hjLs) hLs⟩)
          (fun ρf hpf _ => by
            rcases ρf with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, Env.get_cons_zero,
              Env.get_cons_succ] at hpf ⊢
            exact ⟨by rw [List.length_cons, hpf.2.2.1],
              fun y hy => (List.mem_cons.mp hy).elim (· ▸ hpf.2.1) (hpf.2.2.2 y)⟩)
          (fun _ _ _ => le_rfl)).conseq (fun _ hp => hp)
        (fun ρ₁ _ _ ⟨hlen, hm⟩ => by
          rcases ρ₁ with _ | ⟨_, _⟩; exact ⟨by rw [hlen]; exact Nat.min_le_left Ls _, hm⟩) (by omega)
    let P₂ : Env (.list α :: .list α :: Γ) → Prop := fun ρ₂ =>
      (P (envTl (envTl ρ₂)) ∧ ∀ x ∈ (envHd (envTl ρ₂)).take Ls, XElem (envTl (envTl ρ₂)) x) ∧
        ((envHd ρ₂).length ≤ Ls ∧ ∀ x ∈ envHd ρ₂, XElem (envTl (envTl ρ₂)) x)
    let P₃ : Env (.opt β :: .list α :: .list α :: Γ) → Prop :=
      fun ρ₃ => P₂ (envTl ρ₃) ∧ envHd ρ₃ = none
    have hnone : ctx.OK P₂ (.ret .none) (fun _ (z : Option β.denote) => z = none) 0 :=
      SessOK.ret ctx.A ctx.WD (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
    have hrun : ctx.OK P₃ (.foldM Ls .v1 .v0 ((ctx.lE stepE).renameM (liftRen (liftRen ξ₃))))
        (fun ρ₃ y => ∀ b, y = some b → Qβ (envTl (envTl (envTl ρ₃))) b) (Ls * Bf) :=
      (SessOK.foldM (enc := sEnc) (W := ctx.WD) (u := .opt β) Ls .v1 .v0
        ((ctx.lE stepE).renameM (liftRen (liftRen ξ₃)))
        (fun ρ₃ x => XElem (envTl (envTl (envTl ρ₃))) x)
        (fun ρ₃ _ acc => ∀ b, acc = some b → Qβ (envTl (envTl (envTl ρ₃))) b)
        (Bl := 0) (Bz := 0) (Bf := Bf) hLs
        (fun ρ₃ hp₃ _ => by
          rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨trivial, le_rfl, fun x hx => hp₃.1.2.2 x (List.mem_of_mem_take hx)⟩)
        (fun ρ₃ hp₃ _ => by
          rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨trivial, le_rfl, fun _ hb => by
            simp only [P₃, Expr.eval, Expr.v0, envHd, Env.get_cons_zero] at hb hp₃
            rw [hp₃.2] at hb; cases hb⟩)
        fun _ _ => hstep.renameM (liftRen (liftRen ξ₃)) fun ρf hpf hρf => by
          rcases ρf with _ | ⟨x, _ | ⟨acc, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ₀⟩⟩⟩⟩⟩
          exact ⟨.cons x (.cons acc ρ₀), ⟨hpf.1.1.1.1, hpf.2.1, hpf.2.2⟩,
            ⟨hρf.1, hρf.2.1, hρf.2.2.2.2.2⟩,
            fun _ v => by rcases v with _ | (_ | _) <;> rfl, fun _ hy => hy⟩) <~ (by omega)
    exact (SessOK.bind hxs (SessOK.bind hrev (SessOK.bind hnone hrun))) <~ (by omega)

/-! ### §3B. `SpkLiftCtx` Bridge, Pure-Op Helpers, & `SpkDrSimSpqr` Wrappers -/

private theorem hlcBind {Δ a b} (c : Comp eOps (emptyE2EIface (withAtomicSmp I)) Δ a)
    (k : Comp _ _ (a :: Δ) b) : csLiftCE (.bind c k) = .bind (csLiftCE c) (csLiftCE k) := rfl
private theorem hlcRet {Δ a} (x : Expr eOps Δ a) :
    csLiftCE (.ret x) = .ret (csLiftE x) := rfl
private theorem hlcIte {Δ a} (b : Expr eOps Δ .bool)
    (t f : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ a) :
    csLiftCE (.ite b t f) = .ite (csLiftE b) (csLiftCE t) (csLiftCE f) := rfl
private theorem hlcOpt {Δ a b} (x : Expr eOps Δ (.opt a))
    (n : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ b) (s : Comp _ _ (a :: Δ) b) :
    csLiftCE (.caseOpt x n s) = .caseOpt (csLiftE x) (csLiftCE n) (csLiftCE s) := rfl

private theorem queriesIn_dropSamplePtC_local {O : Ops sSig} {ι : Type} {T : OracleSpec ι}
    {J : Iface sSig T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, _, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> trivial
  | _, _, .bind c k, h, hc | _, _, .ite _ c k, h, hc | _, _, .caseOpt _ c k, h, hc
  | _, _, .caseSum _ c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC_local U c h.1 hc.1,
        queriesIn_dropSamplePtC_local U k h.2 hc.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc | _, _, .anyM _ _ b, h, hc
  | _, _, .mapM _ _ b, h, hc | _, _, .consumeFirstM _ _ b _, h, hc
  | _, _, .foldM _ _ _ b, h, hc => queriesIn_dropSamplePtC_local U b h hc

private def isSpqrChainTag (g : (sBaseI).Tag) : Bool :=
  match g with | .inl ⟨.inr o, _⟩ => isSpqrChainOp o | _ => false

private theorem compNoSQ_liftCompEmpty {ι : Type} {T : OracleSpec ι} {I' : Iface sSig T} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : Comp eOps (emptyE2EIface I') Γ t),
      CompNoSQ (liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) c)
  | _, _, .ret _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨compNoSQ_liftCompEmpty c, compNoSQ_liftCompEmpty k⟩
  | _, _, .sample s _ => s.elim
  | _, _, .query g _ => g.elim
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoSQ_liftCompEmpty b

private theorem queriesIn_liftSessReC_noSQ (hw0 : 0 < w) (U : (sBaseI).Tag → Prop)
    {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp aOps (withAtomicSmp I) Γ t)
    (ho : CompOps (fun o => ∀ (h : (sTbl o).isSome = true), U (.inl ⟨o, h⟩)) c)
    (hns : CompNoSQ c) : QueriesIn (I := reSampI sBaseI (sReFn hw0)) U (lReC hw0 c) :=
  (queriesIn_reSampC _ U _).mpr
    (queriesIn_dropSamplePtC_local (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I) U _
      (noSamplePt_liftC W I sTbl c) (queriesIn_liftC_noSQ c ho hns))

/-- Parameterized `SpkLiftCtx` base constructor unifying `mkPureSpkCtx`, `mkIoSpkCtx`, and
`mkSpqrChainCtx` (all share the identical `sessBaseIface`/`ptStbl` plumbing). -/
private noncomputable abbrev mkSpkCtxBase (ctx : CCtx)
    (A' : AnsPred (reSampI sBaseI (sReFn ctx.hw0)))
    (W' : SiteD aOps (reSampI sBaseI (sReFn ctx.hw0)))
    (hwf : ∀ o, o ≠ .inl (.inl (.inr .ptEq)) → ∀ x,
      W'.f o x ≤ 1600 * (aOps).cost o + 1600 *
        Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz ℓ Pt
          (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w o x)
    (hws : ∀ s x, W'.s s x ≤ 6)
    (hsamp : ∀ (hs : (ptStbl ℓ Pt W I (.base .pt)).isSome = true),
      W'.q (.inr (.inl ⟨.base .pt, hs⟩)) () ≤ 524288 ∧
        ∀ y, A' (.inr (.inl ⟨.base .pt, hs⟩)) () y → ValFitsW w sEnc PtT y)
    (hop : ∀ (o : AtomicSpqrKemOp) (h : (sTbl (.inr o)).isSome = true),
      (∀ x, W'.q (.inl ⟨.inr o, h⟩) x ≤
        spkOpDomSlope (.spqr o) * (1 + (sessOpTagBits (.spqr o)).length +
          ((((aOps).dom (.inr o)).bitCodec (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩)).encode
            x).length) + spkOpQConst ℓ (.spqr o)) ∧
      (∀ x y, A' (.inl ⟨.inr o, h⟩) x y →
        ValFitsW w sEnc ((aOps).cod (.inr o)) y ∧
          (layEnc sEnc (sLayPt ℓ Pt ((aOps).cod (.inr o))
            (adm_noTbl _ (spkCod_adm (.inr o) (.spqr o) rfl)))
            y).length ≤ spkOpCapTight ℓ (.spqr o)))
    (hnonSpqr : ∀ (o : (aOps).Op) (h : (sTbl o).isSome = true), (∀ so, o ≠ .inr so) →
      (∀ x, W'.q (.inl ⟨o, h⟩) x = 0) ∧ (∀ x y, ¬ A' (.inl ⟨o, h⟩) x y)) :
    SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam where
  I₀ := I
  Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  tbl := sTbl
  stbl := ptStbl ℓ Pt W I
  hbad := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  stbl_nonPt := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  f := sReFn ctx.hw0
  A := A'
  W := W'
  hw64 := ctx.hw64
  hw192 := ctx.hw192
  hPt768 := ctx.hPt768
  hCapFit := ctx.fits64 (by have := ctx.hℓ; omega)
  tbl_isSome_nonPtEq := by rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) _ <;> rfl
  wf_le_nonPtEq := hwf
  ws_le := hws
  samplePt_ok := hsamp
  op_query_ok := fun o so _ hso h => by
    rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch hso
    case inr =>
      injection hso with h'; subst h'
      obtain ⟨hq, ha⟩ := hop o h
      exact ⟨rfl, fun _ => rfl, hq, ha⟩
    all_goals
      injection hso with h'; subst h'
      obtain ⟨hq, ha⟩ := hnonSpqr _ h (fun _ heq => by cases heq)
      exact ⟨rfl, fun _ => rfl, fun x => (hq x).le.trans (Nat.zero_le _),
        fun x y hy => (ha x y hy).elim⟩

private noncomputable abbrev mkPureSpkCtx (ctx : CCtx) :
    SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam :=
  mkSpkCtxBase ctx (fun _ _ _ => False) { ctx.WD with q := fun _ _ => 0 }
    (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => ⟨Nat.zero_le _, fun _ h => h.elim⟩)
    (fun _ _ => ⟨fun _ => Nat.zero_le _, fun _ _ h => h.elim⟩)
    (fun _ _ _ => ⟨fun _ => rfl, fun _ _ h => h⟩)

private noncomputable abbrev mkIoSpkCtx (ctx : CCtx) :
    SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam :=
  mkSpkCtxBase ctx (fun _ _ _ => False)
    { f := fun o x => 1600 * (aOps).cost o + 1600 *
        Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz ℓ Pt
          (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w o x
      s := fun _ _ => 0, q := fun _ _ => 0 }
    (fun _ _ _ => le_rfl) (fun _ _ => Nat.zero_le _)
    (fun _ => ⟨Nat.zero_le _, fun _ h => h.elim⟩)
    (fun _ _ => ⟨fun _ => Nat.zero_le _, fun _ _ h => h.elim⟩)
    (fun _ _ _ => ⟨fun _ => rfl, fun _ _ h => h⟩)

private noncomputable abbrev mkSpqrChainCtx (ctx : CCtx) :
    SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam :=
  mkSpkCtxBase ctx
    (fun g x y => if isSpqrChainTag (I := I) g = true then ctx.A g x y else False)
    { ctx.WD with q := fun g x => if isSpqrChainTag (I := I) g = true then ctx.WD.q g x else 0 }
    (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => ⟨Nat.zero_le _, fun _ h => h.elim⟩)
    (fun o h => by
      refine ⟨fun x => ?_, fun x y hy => ?_⟩
      · have hxEq : (layEnc sEnc (sLayPt ℓ Pt ((sBaseI).dom (.inl ⟨.inr o, h⟩))
            (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩)) x).length =
            ((((aOps).dom (.inr o)).bitCodec (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩)).encode
              x).length :=
          congrArg List.length (sLayPt_layEnc (ℓ := ℓ) (Pt := Pt) ((sBaseI).dom (.inl ⟨.inr o, h⟩))
            (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩) x)
        cases o with
        | spqrChainFromVn | spqrChainAddEpoch =>
            have hxq := ctx.hCrypto.xq_prim ⟨.inr _, h⟩ _ x hxEq.le
            have hK : sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod
                (.inl ⟨.inr _, h⟩)) ≤ 3050 := by
              dsimp only [sessPtIface, withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
                Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, spqrTbl,
                atomicSessionOps, ReductionDsl.atomicSpqrKemOps, Ops.sum, AtomicSpqrKemOp.cod,
                spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT, spqrParamsT, U8, U32, U64,
                BV256, B, sLayPtK]
              norm_num
            dsimp only [isSpqrChainTag, isSpqrChainOp, CryptoSOKCtx.WD, spqrSiteD1600,
              Computational.Proofs.WordRAM.Compile.DynSites.SiteD.ofSize,
              primQuerySlope, primHmacTagExtra, primHmacTagExtraPoly, sessOpOfBaseTag,
              sessOpAnsCap, spkOpDomSlope, spkOpQConst, sessBaseIface, withBaseSmp] at hxq ⊢
            simp only [↓reduceIte]
            have hm : (sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod
                (.inl ⟨.inr _, h⟩)) + 2) * 2 ^ 23 ≤ 3052 * 2 ^ 23 :=
              Nat.mul_le_mul_right _ (by omega)
            have h36 : (2 ^ 36 : ℕ) = 68719476736 := by norm_num
            have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
            have := ctx.hw192; nlinarith
        | spqrChainNextKey =>
            have hxq := ctx.hCrypto.xq_prim ⟨.inr .spqrChainNextKey, h⟩ _ x hxEq.le
            have hK : sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod
                (.inl ⟨.inr .spqrChainNextKey, h⟩)) ≤ 800 := by
              dsimp only [sessPtIface, withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
                Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, spqrTbl,
                atomicSessionOps, ReductionDsl.atomicSpqrKemOps, Ops.sum, AtomicSpqrKemOp.cod,
                U32, BV256, B, sLayPtK]
              norm_num
            dsimp only [isSpqrChainTag, isSpqrChainOp, CryptoSOKCtx.WD, spqrSiteD1600,
              Computational.Proofs.WordRAM.Compile.DynSites.SiteD.ofSize,
              primQuerySlope, primHmacTagExtra, primHmacTagExtraPoly, sessOpOfBaseTag,
              sessOpAnsCap, spkOpDomSlope, spkOpQConst, sessBaseIface, withBaseSmp] at hxq ⊢
            simp only [↓reduceIte]
            have hm : (sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod
                (.inl ⟨.inr .spqrChainNextKey, h⟩)) + 2) * 1024 ≤ 802 * 1024 :=
              Nat.mul_le_mul_right _ (by omega)
            have := ctx.hw192; omega
        | _ => exact Nat.zero_le _
      · cases ho : isSpqrChainOp o with
        | false => simp only [isSpqrChainTag, ho, Bool.false_eq_true, ↓reduceIte] at hy
        | true =>
            simp only [isSpqrChainTag, ho, ↓reduceIte] at hy
            obtain ⟨hlay, hnl⟩ := ctx.hCrypto.ans_prim ⟨.inr o, h⟩ x y hy
            have htag : sessOpOfBaseTag (I := I) (.inl ⟨.inr o, h⟩) = some (.spqr o) := rfl
            have hcapLe : (match sessOpOfBaseTag (I := I) (.inl ⟨.inr o, h⟩) with
                | some op => sessOpAnsCap ℓ op | none => outerPrimCap ℓ) ≤
                spkOpCapTight ℓ (.spqr o) := by
              rw [htag]; cases o <;> first
                | exact absurd ho (by decide)
                | (dsimp only [sessOpAnsCap, spkOpCapTight]; norm_num)
            have hcapFits : Fits w (match sessOpOfBaseTag (I := I) (.inl ⟨.inr o, h⟩) with
                | some op => sessOpAnsCap ℓ op | none => outerPrimCap ℓ) :=
              ctx.fits64 (lt_of_le_of_lt hcapLe (by
                cases o <;> first
                  | exact absurd ho (by decide)
                  | (dsimp only [spkOpCapTight]; norm_num)))
            let codTy : Ty sSig := (sBaseI).cod (.inl ⟨.inr o, h⟩)
            have hcaps := caps_primAnsShp ctx.hw64 ctx.hℓ hcapFits (Nat.two_pow_pos w) codTy
            have hsat := sat_primAnsShp_of_layEnc ctx.hPt768 codTy
              (cod_adm_of_primTag (I := I) ⟨.inr o, h⟩) y hlay hnl
            exact ⟨valFitsW_of_sat sEnc w codTy _ y hcaps hsat, hlay.trans hcapLe⟩)
    (fun o h hne => by
      cases o with
      | inr so => exact (hne so rfl).elim
      | inl _ => exact ⟨fun _ => rfl, fun _ _ hf => hf⟩)

private theorem dropSamplePtC_liftCompile_eq_fig8 {O : Ops sSig} {ι : Type} {T : OracleSpec ι}
    {J : Iface sSig T} {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp O (withAtomicSmp J) Γ t)
    (h₁ : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
      Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true)
    (h₂ : Computational.Proofs.WordRAM.Session.Fig8Compile.noSamp
      Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt c = true) :
    Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC c h₁ =
      Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC c h₂ := by
  induction c with
  | ret _ | query _ _ => rfl
  | bind _ _ i1 i2 => exact congrArg₂ Comp.bind (i1 _ _) (i2 _ _)
  | ite b _ _ i1 i2 => exact congrArg₂ (Comp.ite b) (i1 _ _) (i2 _ _)
  | caseOpt e _ _ i1 i2 => exact congrArg₂ (Comp.caseOpt e) (i1 _ _) (i2 _ _)
  | caseSum e _ _ i1 i2 => exact congrArg₂ (Comp.caseSum e) (i1 _ _) (i2 _ _)
  | sample s _ =>
      cases s with
      | base b => cases b with | pt => exact Bool.noConfusion h₁ | bv128 | bv256 | bv512 => rfl
      | bool | index _ => rfl
  | iter n e _ ih => exact congrArg (Comp.iter n e) (ih _ _)
  | findM K l _ ih => exact congrArg (Comp.findM K l) (ih _ _)
  | anyM K l _ ih => exact congrArg (Comp.anyM K l) (ih _ _)
  | mapM K l _ ih => exact congrArg (Comp.mapM K l) (ih _ _)
  | consumeFirstM K l _ mk ih => exact congrArg (fun p' => Comp.consumeFirstM K l p' mk) (ih _ _)
  | foldM K l z _ ih => exact congrArg (Comp.foldM K l z) (ih _ _)

private theorem lift_spqrChain_sessOK_of_ctx (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {c : Comp aOps (withAtomicSmp I) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (ho : CompOps (fun o => ∀ (h : (sTbl o).isSome = true),
      isSpqrChainTag (I := I) (.inl ⟨o, h⟩) = true) c)
    (hns : CompNoSQ c) (hctx : (mkSpqrChainCtx ctx).OK P c Q B) :
    ctx.OK P (ctx.lC c) Q B := by
  have hEq : (mkSpqrChainCtx ctx).liftReC c = ctx.lC c := by
    dsimp only [SpkLiftCtx.liftReC, mkSpqrChainCtx, mkSpkCtxBase, CryptoSOKCtx.lC, liftSessReC]
    exact congrArg (reSampC (sReFn ctx.hw0))
      (dropSamplePtC_liftCompile_eq_fig8
        (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I) _ _ _)
  have hctx' : SOKw (mkSpqrChainCtx ctx).A (mkSpqrChainCtx ctx).W P (ctx.lC c) Q B := by
    change SOKw (mkSpqrChainCtx ctx).A (mkSpqrChainCtx ctx).W P ((mkSpqrChainCtx ctx).liftReC c) Q B
      at hctx
    rwa [hEq] at hctx
  exact sessOK_of_queriesIn (A₁ := ctx.A) (A₂ := (mkSpqrChainCtx ctx).A) (W₁ := ctx.WD)
    (W₂ := (mkSpqrChainCtx ctx).W) rfl rfl
    (fun g hg _ _ => by simp only [mkSpqrChainCtx, mkSpkCtxBase, hg, ↓reduceIte])
    (fun g hg _ => by simp only [mkSpqrChainCtx, mkSpkCtxBase, hg, ↓reduceIte])
    (queriesIn_liftSessReC_noSQ ctx.hw0 (fun g => isSpqrChainTag (I := I) g = true) c ho hns)
    hctx'

private theorem ok_ret_qFree_of_pure {sctx : SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr aOps Γ t) (hq : qFree sctx.tbl e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork sctx.W.f e ρ ≤ B) :
    sctx.OK P (.ret e) Q B := by
  change SOKw sctx.A sctx.W P (sctx.liftReC (.ret e)) Q B
  rw [sctx.liftReC_ret, sctx.liftReE_of_qFree e hq]
  exact SessOK.ret sctx.A sctx.W (fun ρ hp hρ => (h ρ hp hρ).1)
    (fun ρ hp hρ => (h ρ hp hρ).2.1) (fun ρ hp hρ => (h ρ hp hρ).2.2)

private theorem layEnc_sLayPt_opt_some {t : Ty sSig} (h : (Ty.opt t).NoTbl) (ht : t.NoTbl)
    (x : t.denote) : layEnc sEnc (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc sEnc (sLayPt ℓ Pt t ht) x := by dsimp only [sLayPt]; simp only [layEnc]
private theorem layEnc_sLayPt_prod {t u : Ty sSig} (h : (Ty.prod t u).NoTbl) (ht : t.NoTbl)
    (hu : u.NoTbl) (x : t.denote) (y : u.denote) :
    layEnc sEnc (sLayPt ℓ Pt (.prod t u) h) (x, y) =
      layEnc sEnc (sLayPt ℓ Pt t ht) x ++ layEnc sEnc (sLayPt ℓ Pt u hu) y := by
  dsimp only [sLayPt]; simp only [layEnc]
private theorem layEnc_sLayPt_base {b : AtomicSort} (h : (Ty.base (S := sSig) b).NoTbl)
    (x : (sSig).den b) : layEnc sEnc (sLayPt ℓ Pt (.base b) h) x = sEnc b x := by
  dsimp only [sLayPt]; simp only [layEnc]
private theorem layEnc_sLayPt_bool (h : (Ty.bool (S := sSig)).NoTbl) (b : Bool) :
    layEnc sEnc (sLayPt ℓ Pt .bool h) b = [b] := by dsimp only [sLayPt]; simp only [layEnc]
private theorem ty_io_bytes (bw : ℕ+) (bs : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) bw).io bs = (bs.length + 31) / 32 + 1 := rfl
private theorem ty_io_u32 (x : BitVec 32) : (U32 (ℓ := ℓ) (Pt := Pt)).io x = 1 := rfl
private theorem ty_io_u64 (x : BitVec 64) : (U64 (ℓ := ℓ) (Pt := Pt)).io x = 1 := rfl
private theorem ty_io_bv256 (x : BitVec 256) : (BV256 (ℓ := ℓ) (Pt := Pt)).io x = 1 := rfl

private theorem valFitsW_bv8 (ctx : CCtx) (x : BitVec 8) : ValFitsW w sEnc U8 x := by
  change (BitCodec.encode x).length < 2 ^ w; rw [encode_bv_length]; exact ctx.fits64 (by norm_num)
private theorem valFitsW_bv32 (ctx : CCtx) (x : BitVec 32) : ValFitsW w sEnc U32 x := by
  change (BitCodec.encode x).length < 2 ^ w; rw [encode_bv_length]; exact ctx.fits64 (by norm_num)
private theorem valFitsW_bv64 (ctx : CCtx) (x : BitVec 64) : ValFitsW w sEnc U64 x := by
  change (BitCodec.encode x).length < 2 ^ w; rw [encode_bv_length]; exact ctx.fits64 (by norm_num)
private theorem valFitsW_bv256 (ctx : CCtx) (x : BitVec 256) : ValFitsW w sEnc BV256 x := by
  change (BitCodec.encode x).length < 2 ^ w; rw [encode_bv_length]; exact ctx.fits64 (by norm_num)

private theorem valFitsW_bytes_of_le (ctx : CCtx) (bw : ℕ+) (bs : Bytes) (hlen : bs.length ≤ 2 ^ 28) :
    ValFitsW w sEnc (B bw) bs := by
  show (sEnc (.bytes bw) bs).length < 2 ^ w; rw [aEnc_bytes_length]
  have h28 : 9 * (2 ^ 28 : ℕ) + 1 < 2 ^ 64 := by norm_num
  exact ctx.fits64 (by omega)

private theorem bits_le_64_of_lt {n : ℕ} (hn : n < 2 ^ 64) : bits n ≤ 64 := by
  dsimp only [bits]; by_cases hn0 : n = 0
  · subst hn0; simp
  · have := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).mpr hn; omega

private theorem sessPureOp_fits_ok (ctx : CCtx) {Γ : List (Ty sSig)} (p : AtomicPureOp)
    (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ) {Ba Bio : ℕ} (hBio : Fits w (3072 * (Bio + 1)))
    (ha : exprFitsW w sEnc a ρ ∧ exprWork ctx.WD.f a ρ ≤ Ba)
    (hvf : ValFitsW w sEnc (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ Bio) :
    exprFitsW w sEnc (sessPureOp p a) ρ ∧
      exprWork ctx.WD.f (sessPureOp p a) ρ ≤ Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) := by
  have hfits : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p (a.eval ρ) + 1)) := by
    have hm1 : opFitsK * w ≤ 3072 := by dsimp only [opFitsK]; have := ctx.hw192; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul hm1 (Nat.add_le_add_right hio 1)) hBio
  have hpure := pureOp_siteD1600_le (C := C) (K_ml := K_ml) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) ctx.hw64 ctx.qc p (a.eval ρ)
  refine ⟨⟨ha.1, hvf, hfits⟩, ?_⟩
  change exprWork ctx.WD.f a ρ + ctx.WD.f (.inl (.inl (.inl (.inl p)))) (a.eval ρ) ≤ _
  dsimp only [CryptoSOKCtx.WD] at *; have := ha.2
  have hm := Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hio ((atomicPureOps ℓ Pt).cost p))
  omega

private theorem sessPureOp_direct_ok (ctx : CCtx) {Γ : List (Ty sSig)} (p : AtomicPureOp)
    (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ) {Ba Bio : ℕ} (hBio : Bio ≤ 80000000)
    (ha : exprFitsW w sEnc a ρ ∧ exprWork ctx.WD.f a ρ ≤ Ba)
    (hvf : ValFitsW w sEnc (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ Bio) :
    exprFitsW w sEnc (sessPureOp p a) ρ ∧
      exprWork ctx.WD.f (sessPureOp p a) ρ ≤ Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) :=
  sessPureOp_fits_ok ctx p a ρ (ctx.fits64 (by omega)) ha hvf hio

private theorem sessPureScalar_ok (ctx : CCtx) {Γ : List (Ty sSig)} (p : AtomicPureOp)
    (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w sEnc a ρ ∧ exprWork ctx.WD.f a ρ ≤ Ba)
    (hvf : ValFitsW w sEnc (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ 50 := by scalar_io)
    (hcost : (atomicPureOps ℓ Pt).cost p ≤ 100 := by scalar_cost) :
    exprFitsW w sEnc (sessPureOp p a) ρ ∧ exprWork ctx.WD.f (sessPureOp p a) ρ ≤ Ba + 250000 := by
  have hd := sessPureOp_direct_ok ctx p a ρ (Bio := 50) (by norm_num) ha hvf hio
  exact ⟨hd.1, hd.2.trans (by omega)⟩

private theorem valFitsW_bytes_of_fits {b : ℕ} (hb : Fits w (400 * b + 2 ^ 31)) (bw : ℕ+)
    (bs : Bytes) (hlen : bs.length ≤ b + 8) : ValFitsW w sEnc (B bw) bs := by
  show (sEnc (.bytes bw) bs).length < 2 ^ w; rw [aEnc_bytes_length]
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  exact lt_of_le_of_lt (by omega : 9 * bs.length + 1 ≤ 400 * b + 2 ^ 31) hb

private theorem bio_fits_of_fits400 {b Bio : ℕ} (hb : Fits w (400 * b + 2 ^ 31))
    (hBio : Bio ≤ 4 * (b / 32) + 50) : Fits w (3072 * (Bio + 1)) := by
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  exact lt_of_le_of_lt (by omega : 3072 * (Bio + 1) ≤ 400 * b + 2 ^ 31) hb

private theorem bits_div256_zero_of_fits (ctx : CCtx) {b n : ℕ}
    (hb : Fits w (400 * b + 2 ^ 31)) (hn : n ≤ b) : bits n / 256 = 0 := by
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  have hlt192 : n < 2 ^ 192 := lt_of_lt_of_le (lt_of_le_of_lt (by omega : n ≤ 400 * b + 2 ^ 31) hb)
    (Nat.pow_le_pow_right (by norm_num) ctx.hw192)
  have hb192 : bits n ≤ 192 := by
    dsimp only [bits]; by_cases hn0 : n = 0
    · subst hn0; simp
    · have := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).mpr hlt192; omega
  omega

private theorem sessPureU32ToNat_ok (ctx : CCtx) {Γ : List (Ty sSig)} (a : Expr aOps Γ U32)
    (ρ : Env Γ) {Ba : ℕ} (ha : exprFitsW w sEnc a ρ ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    exprFitsW w sEnc (sessPureOp .u32ToNat a) ρ ∧
      exprWork ctx.WD.f (sessPureOp .u32ToNat a) ρ ≤ Ba + 250000 := by
  have h32pow : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by have := ctx.hw64; omega)
  let xv := a.eval ρ
  have hb := bits_le_64_of_lt (lt_trans (BitVec.isLt xv) (by norm_num : 2 ^ 32 < 2 ^ 64))
  exact sessPureScalar_ok ctx .u32ToNat a ρ ha (lt_of_lt_of_le (BitVec.isLt xv) h32pow)
    (by change Ty.io U32 xv + (bits xv.toNat / 256 + 1) ≤ 50; rw [ty_io_u32]; omega)

private theorem bytesLen32_ok (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty sSig)} (a : Expr aOps Γ (B 32)) (ρ : Env Γ) (ha : exprFitsW w sEnc a ρ)
    (hlen : (a.eval ρ).length ≤ bW) (hw : exprWork ctx.WD.f a ρ = 0) :
    exprFitsW w sEnc (sessPureOp (.bytesLen 32) a) ρ ∧
      exprWork ctx.WD.f (sessPureOp (.bytesLen 32) a) ρ ≤ 50 * bW + 50000 := by
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hcostBl : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 20 := by
    have hb32 : bits 32 = 6 := by decide
    simp only [atomicPureOps, AtomicPureOp.cost, hp32, hb32]; omega
  have hbl := sessPureOp_fits_ok ctx (.bytesLen 32) a ρ (Ba := 0) (Bio := bW / 32 + 5)
    (bio_fits_of_fits400 hbW (by omega)) ⟨ha, hw.le⟩
    (lt_of_le_of_lt (by omega : (a.eval ρ).length ≤ 400 * bW + 2 ^ 31) hbW)
    (by change (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) + (bits (a.eval ρ).length / 256 + 1) ≤ _
        rw [ty_io_bytes, bits_div256_zero_of_fits ctx hbW hlen]; omega)
  have hm : 1600 * ((atomicPureOps ℓ Pt).cost (.bytesLen 32) + (bW / 32 + 5)) ≤
      40000 + 1600 * (bW / 32) := by
    calc 1600 * ((atomicPureOps ℓ Pt).cost (.bytesLen 32) + (bW / 32 + 5))
        ≤ 1600 * (20 + (bW / 32 + 5)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hcostBl _)
      _ = 40000 + 1600 * (bW / 32) := by omega
  have hdiv : 1600 * (bW / 32) ≤ 50 * bW := by have := Nat.mul_div_le bW 32; omega
  exact ⟨hbl.1, hbl.2.trans ((Nat.zero_add _).le.trans (hm.trans (by omega)))⟩

private theorem ctrAdd1_ok (ctx : CCtx) {Γ : List (Ty sSig)} (u : Expr aOps Γ U32) (ρ : Env Γ)
    (hu0 : exprFitsW w sEnc u ρ ∧ exprWork ctx.WD.f u ρ ≤ 0) :
    let e : Expr aOps Γ .nat := .add (sOpPure .u32ToNat u) (.nat 1)
    exprFitsW w sEnc e ρ ∧ e.eval ρ = (u.eval ρ).toNat + 1 ∧ exprWork ctx.WD.f e ρ ≤ 250000 := by
  intro e
  have hu := sessPureU32ToNat_ok ctx u ρ hu0
  have hev : (sOpPure .u32ToNat u : Expr aOps Γ .nat).eval ρ = (u.eval ρ).toNat := by
    change (sessPureOp .u32ToNat u).eval ρ = _; rw [eval_sessPureOp]; rfl
  have hlt := (u.eval ρ).isLt
  refine ⟨⟨hu.1, ctx.fits64 (by norm_num), ctx.fits64 (by
    change (sOpPure .u32ToNat u : Expr aOps Γ .nat).eval ρ + 1 < 2 ^ 64
    rw [hev]; exact lt_trans (Nat.add_lt_add_right hlt 1) (by norm_num))⟩,
    by change (sOpPure .u32ToNat u : Expr aOps Γ .nat).eval ρ + 1 = _; rw [hev],
    by change exprWork ctx.WD.f _ ρ + 0 ≤ 250000; exact hu.2⟩

private theorem bytesLitNil_ok (ctx : CCtx) (m : ℕ+) (hm : m.1 ≤ 64) {Γ : List (Ty sSig)}
    (ρ : Env Γ) :
    exprFitsW (O := aOps) w sEnc (sessPureOp (.bytesLit m []) .unit) ρ ∧
      exprWork ctx.WD.f (sessPureOp (.bytesLit m []) .unit) ρ ≤ 250000 :=
  sessPureScalar_ok ctx (.bytesLit m []) .unit ρ (Ba := 0) ⟨trivial, le_rfl⟩
    (valFitsW_bytes_of_le ctx m [] (Nat.zero_le _)) (by scalar_io)
    (by change m.1 + ([] : Bytes).length ≤ 100; simp only [List.length_nil]; omega)

private theorem optBytesLitE_le36_ok (ctx : CCtx) {Γ : List (Ty sSig)} (o : Option Bytes)
    (ho : ∀ bs, o = some bs → bs.length ≤ 36) (ρ : Env Γ) :
    let e : Expr aOps Γ (.opt (B 32)) := optBytesLitE o
    exprFitsW w sEnc e ρ ∧ (∀ bs, e.eval ρ = some bs → bs.length ≤ 36) ∧
      exprWork ctx.WD.f e ρ ≤ 250000 := by
  cases ho' : o with
  | none => exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
  | some bs =>
      have hbs36 := ho bs ho'
      have hlit := sessPureScalar_ok ctx (.bytesLit 32 bs) .unit ρ (Ba := 0) ⟨trivial, le_rfl⟩
        (valFitsW_bytes_of_le ctx 32 bs (hbs36.trans (by norm_num)))
        (by change 1 + ((bs.length + 31) / 32 + 1) ≤ 50; omega)
        (by change 32 + bs.length ≤ 100; omega)
      exact ⟨hlit.1, fun addr h => by
        dsimp only [optBytesLitE, sOpPure] at h
        rw [Expr.eval, eval_sessPureOp, AtomicPureOp.eval] at h
        cases h; exact hbs36, hlit.2⟩

private theorem vn_opt_io_le (vn? : Option (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvn : SatE (.opt spqrVnT) spqrVnWorkShp vn?) :
    (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 25 := by
  cases vn? with
  | none => rw [ty_io_opt_none]; omega
  | some vn =>
      rcases vn with ⟨auth, dir, minV, p?⟩
      have hauth : (sEnc (.bytes 32) auth).length ≤ 577 := hvn.1.2
      rw [aEnc_bytes_length] at hauth
      have hp : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io p? ≤ 4 := by
        cases p? with
        | none => rw [ty_io_opt_none]; omega
        | some p =>
            change (Ty.opt (.prod U32 U32)).io (some (p.1, p.2)) ≤ 4
            rw [ty_io_opt_some, ty_io_prod, ty_io_u32, ty_io_u32]
      change (Ty.opt (.prod (B 32) (.prod U32 (.prod U32 (.opt spqrParamsT))))).io
        (some (auth, dir, minV, p?)) ≤ 25
      rw [ty_io_opt_some, ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_u32, ty_io_prod, ty_io_u32]
      omega

private theorem sat_of_opt_some {t : Ty sSig} {s : Shp t} {o : Option t.denote} {x : t.denote}
    (h : SatE (.opt t) s o) (ho : o = some x) : SatE t s x := by subst ho; exact h

private abbrev StatePartsWF (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp parts

private theorem spqrStateSplit_parts_post' (ctx : CCtx)
    {parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote} (h : StatePartsWF ℓ Pt parts) :
    (∀ v1, parts.1 = some v1 → v1.length ≤ 64000) ∧
      SatE (.opt (B 32)) (200000, 2 ^ 20) parts.1 ∧
      SatE (.opt spqrVnT) spqrVnWorkShp parts.2.1 ∧
      (∀ ch, parts.2.2 = some ch → SpqrChainRaw ℓ Pt ch) := by
  refine ⟨fun v1 hv1 => ?_, ?_, h.2.1, fun ch hch => ?_⟩
  · have hb : (sEnc (.bytes 32) v1).length ≤ 576001 := (sat_of_opt_some h.1 hv1).2
    rw [aEnc_bytes_length] at hb; omega
  · cases h1 : parts.1 with
    | none => exact trivial
    | some v1 =>
        have hv1 := sat_of_opt_some h.1 h1
        exact ⟨hv1.1.trans (by dsimp only [spqrStatePartsConstShp]; omega),
          hv1.2.trans (by dsimp only [spqrStatePartsConstShp]; omega)⟩
  · have h22 := sat_of_opt_some h.2.2 hch
    have henc : (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode ch).length ≤
        2 ^ 23 :=
      (bitCodec_encode_len_le_shpEncCap spqrChainT spqrChain_noTbl spqrStatePartsConstShp.2.2
        ch h22).trans (by
          dsimp only [spqrChainT, spqrParamsT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
            B, U8, U32, U64, BV256, spqrStatePartsConstShp, shpEncCap]; decide)
    exact ⟨sat_capShp_of_encode_le ctx.hPt768 spqrChainT spqrChain_noTbl rfl ch henc, henc⟩

private theorem sessPureOp_spqrStateSplit_ok (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ (B 32)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w sEnc a ρ ∧ (a.eval ρ).length ≤ 3600000 ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    let e := sessPureOp .spqrStateSplit a
    exprFitsW w sEnc e ρ ∧ (∀ parts, e.eval ρ = some parts → StatePartsWF ℓ Pt parts) ∧
      exprWork ctx.WD.f e ρ ≤ Ba + 2 ^ 30 := by
  let sctx := mkPureSpkCtx ctx
  let a0 : Expr aOps [B 32] (B 32) := .v0
  have hok := ok_spqrStateSplit sctx (P := fun ρ' => envHd ρ' = a.eval ρ) a0 (Ba := 0)
    (ok_ret_qFree_of_pure a0 rfl fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨bs, _ | _⟩; dsimp only [envHd] at hp'; subst hp'
      refine ⟨trivial, ?_, le_rfl⟩
      rw [show a0.eval (.cons (a.eval ρ) .nil) = a.eval ρ from rfl, aEnc_bytes_length]
      have h25 : (2 ^ 25 : ℕ) = 33554432 := by norm_num
      have := ha.2.1; omega)
  have hρ0 : EnvFitsW w sEnc (Env.cons (a.eval ρ) .nil : Env [B 32]) :=
    ⟨valFitsW_bytes_of_le ctx 32 (a.eval ρ) (ha.2.1.trans (by norm_num)), trivial⟩
  have hrew : sctx.liftReC (.ret (sessPureOp .spqrStateSplit a0)) =
      .ret (sessPureOp .spqrStateSplit a0) := by
    rw [sctx.liftReC_ret, sctx.liftReE_of_qFree _ rfl]
  have hfits := hok.fits (.cons (a.eval ρ) .nil) rfl hρ0
  have hpost := hok.post (.cons (a.eval ρ) .nil) rfl hρ0 _ (by rw [hrew]; exact pure_mem_gsupp_poly _)
  have hdyn := hok.dyn (.cons (a.eval ρ) .nil) rfl hρ0
  rw [hrew] at hfits hdyn
  dsimp only [Computational.Proofs.WordRAM.Compile.Spec.compFitsW, exprFitsW,
    Computational.Proofs.WordRAM.Compile.DynSites.dynX, exprWork] at hfits hdyn
  refine ⟨⟨ha.1, hfits.2.1, hfits.2.2⟩, fun parts hp => by
    have : (sessPureOp .spqrStateSplit a0).eval (.cons (a.eval ρ) .nil) = some parts := hp
    rw [this] at hpost; exact hpost, ?_⟩
  have := ha.2.2
  change exprWork ctx.WD.f a ρ + ctx.WD.f (.inl (.inl (.inl (.inl .spqrStateSplit)))) (a.eval ρ) ≤ _
  change 0 + ctx.WD.f (.inl (.inl (.inl (.inl .spqrStateSplit)))) (a.eval ρ) ≤ 0 + 2 ^ 30 at hdyn
  omega

private theorem spqrChain_io_le_of_joinable (ctx : CCtx)
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : SpqrChainJoinable ℓ Pt ch) :
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 25000000 := by
  let sctx := mkIoSpkCtx ctx
  let ep : Expr aOps [spqrChainT] spqrStatePartsT := .pair .none (.pair .none (.some .v0))
  have hok := ok_spqrStateJoin sctx (P := fun ρ' => envHd ρ' = ch) ep (Ba := 0)
    (ok_ret_qFree_of_pure ep rfl fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨c0, _ | _⟩; dsimp only [envHd] at hp'; subst hp'
      exact ⟨⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial, fun _ hc => (Option.some.inj hc) ▸ hch⟩, le_rfl⟩)
  have hvf : ValFitsW w sEnc spqrChainT ch := by
    have hcaps := caps_primAnsShp ctx.hw64 ctx.hℓ (ctx.fits64 (by norm_num : 2 ^ 23 < 2 ^ 64))
      (Nat.two_pow_pos w) (spqrChainT (ℓ := ℓ) (Pt := Pt))
    have hsub : SatE spqrChainT (primAnsShp ℓ (2 ^ 23) 0 spqrChainT) ch := by
      have h1 := hch.1
      dsimp only [spqrChainWorkShp, Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.capShp,
        primAnsShp, OuterDFSimDFSOKBase.primBaseShp, spqrChainT, spqrEpochLinkT, spqrDirT,
        spqrPrevEntryT, spqrParamsT, U32, U64, BV256, B, Sat] at h1 ⊢
      refine ⟨h1.1, h1.2.1, ⟨h1.2.2.1.1.trans (Nat.div_le_self _ _), fun lk hlk => ?_⟩,
        ⟨h1.2.2.2.1.1.trans (by omega), h1.2.2.2.1.2⟩, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
      have hlk' := h1.2.2.1.2 lk hlk
      have hdir : ∀ d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote,
          SatE (.opt spqrDirT)
            (Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.capShp ℓ Pt (2 ^ 23) spqrDirT)
            d? → SatE (.opt spqrDirT) (primAnsShp ℓ (2 ^ 23) 0 spqrDirT) d? := fun d? hd => by
        cases d? with
        | none => exact trivial
        | some d =>
            dsimp only [Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.capShp,
              primAnsShp, OuterDFSimDFSOKBase.primBaseShp, spqrDirT, spqrPrevEntryT, U32, U64,
              BV256, B, Sat] at hd ⊢
            exact ⟨hd.1, ⟨hd.2.1.1.trans (by omega), hd.2.1.2⟩,
              ⟨hd.2.2.1.1.trans (Nat.div_le_self _ _), fun e he => hd.2.2.1.2 e he⟩,
              ⟨hd.2.2.2.1.trans (by omega), hd.2.2.2.2⟩⟩
      exact ⟨hdir lk.1 hlk'.1, hdir lk.2 hlk'.2⟩
    exact valFitsW_of_sat sEnc w spqrChainT _ ch hcaps hsub
  have hrew : sctx.liftReC (.ret (sessPureOp .spqrStateJoin ep)) =
      .ret (sessPureOp .spqrStateJoin ep) := by rw [sctx.liftReC_ret, sctx.liftReE_of_qFree _ rfl]
  have hdyn := hok.dyn (.cons ch .nil) rfl ⟨hvf, trivial⟩; rw [hrew] at hdyn
  have hdyn' : 1600 * (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (none, none, some ch) ≤ 2 ^ 35 := by
    have hle : 1600 * (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (none, none, some ch) ≤
        Computational.Proofs.WordRAM.Compile.DynSites.dynX sctx.A sctx.W
          (.ret (sessPureOp .spqrStateJoin ep)) (.cons ch .nil) := by
      dsimp only [Computational.Proofs.WordRAM.Compile.DynSites.dynX, exprWork, ep, sctx,
        mkIoSpkCtx, mkSpkCtxBase, sessPureOp,
        Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz,
        Computational.Proofs.WordRAM.Compile.CompMFTable.compSz, atomicSessionOps,
        ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.Ops.ioW,
        AtomicPureOp.cost, AtomicPureOp.dom, Expr.eval, Expr.v0, Env.get_cons_zero]
      omega
    exact hle.trans (hdyn.trans (by omega))
  have hioGe : (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤
      (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (none, none, some ch) := by
    change (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤
      1 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io none +
        (1 + (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io none +
          (1 + (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch))
    omega
  have h35 : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
  omega

private theorem sessPureOp_spqrStateJoin_ok (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ spqrStatePartsT) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w sEnc a ρ ∧ (∀ v1, (a.eval ρ).1 = some v1 → v1.length ≤ 2 ^ 20) ∧
      SatE (.opt spqrVnT) spqrVnWorkShp (a.eval ρ).2.1 ∧
      (∀ ch, (a.eval ρ).2.2 = some ch → SpqrChainJoinable ℓ Pt ch) ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    let e := sessPureOp .spqrStateJoin a
    exprFitsW w sEnc e ρ ∧ (e.eval ρ).length ≤ 352000 ∧ exprWork ctx.WD.f e ρ ≤ Ba + 2 ^ 37 := by
  have hlen : (AtomicPureOp.eval ℓ Pt .spqrStateJoin (a.eval ρ)).length ≤ 352000 :=
    List.length_take_le (32 * 11000) _
  have hio : (atomicPureOps ℓ Pt).ioW .spqrStateJoin (a.eval ρ) ≤ 26000000 := by
    have hv1P := ha.2.1; have hvnS := ha.2.2.1; have hchP := ha.2.2.2.1
    rcases hav : a.eval ρ with ⟨v1?, vn?, ch?⟩; rw [hav] at hv1P hvnS hchP
    have hv1Io : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 33000 := by
      cases hv1' : v1? with
      | none => rw [ty_io_opt_none]; omega
      | some v1 =>
          have := hv1P v1 hv1'; have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
          rw [ty_io_opt_some, ty_io_bytes]; omega
    have hvnIo := vn_opt_io_le vn? hvnS
    have hchIo : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 25000001 := by
      cases hch' : ch? with
      | none => rw [ty_io_opt_none]; omega
      | some ch =>
          have := spqrChain_io_le_of_joinable ctx ch (hchP ch hch')
          rw [ty_io_opt_some]; omega
    have houtIo : (B (ℓ := ℓ) (Pt := Pt) 32).io
        (AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)) ≤ 11002 := by
      have : (AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)).length ≤ 352000 :=
        List.length_take_le (32 * 11000) _
      rw [ty_io_bytes]; omega
    change (Ty.prod (.opt (B 32)) (.prod (.opt spqrVnT) (.opt spqrChainT))).io (v1?, vn?, ch?) +
      (B (ℓ := ℓ) (Pt := Pt) 32).io (AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)) ≤
      26000000
    rw [ty_io_prod, ty_io_prod]; omega
  have hd := sessPureOp_direct_ok ctx .spqrStateJoin a ρ (Bio := 26000000) (by norm_num)
    ⟨ha.1, ha.2.2.2.2⟩ (valFitsW_bytes_of_le ctx 32 _ (hlen.trans (by norm_num))) hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrStateJoin = 11200 := rfl
  have hbd : 1600 * (11200 + 26000000) ≤ 2 ^ 37 := by norm_num
  exact ⟨hd.1, hlen, hd.2.trans (by rw [hcost]; omega)⟩

private theorem sessPureOp_spqrAssembleMsg_ok (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ (.prod U64 (.prod U32 (B 64)))) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w sEnc a ρ ∧ (a.eval ρ).2.2.length ≤ 2 ^ 20 ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    let e := sessPureOp .spqrAssembleMsg a
    exprFitsW w sEnc e ρ ∧ (e.eval ρ).length ≤ 96 ∧ exprWork ctx.WD.f e ρ ≤ Ba + 2 ^ 26 := by
  have hlen : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (a.eval ρ)).length ≤ 96 :=
    List.length_take_le 96 _
  have hio : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg (a.eval ρ) ≤ 40000 := by
    have hsfx := ha.2.1; rcases hav : a.eval ρ with ⟨ep, idx, sfx⟩; rw [hav] at hsfx; dsimp only at hsfx
    have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
    have hout : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, idx, sfx)).length ≤ 96 :=
      List.length_take_le 96 _
    change (Ty.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 64))).io (ep, idx, sfx) +
      (B (ℓ := ℓ) (Pt := Pt) 32).io (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, idx, sfx)) ≤ 40000
    rw [ty_io_prod, ty_io_u64, ty_io_prod, ty_io_u32, ty_io_bytes, ty_io_bytes]; omega
  have hd := sessPureOp_direct_ok ctx .spqrAssembleMsg a ρ (Bio := 40000) (by norm_num)
    ⟨ha.1, ha.2.2⟩ (valFitsW_bytes_of_le ctx 32 _ (hlen.trans (by norm_num))) hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrAssembleMsg = 6 := rfl
  have hbd : 1600 * (6 + 40000) ≤ 2 ^ 26 := by norm_num
  exact ⟨hd.1, hlen, hd.2.trans (by rw [hcost]; omega)⟩

private theorem exprOps_spqrChain_of_qFree {Γ : List (Ty sSig)} {t : Ty sSig} (e : Expr aOps Γ t)
    (hq : qFree sTbl e = true) :
    ExprOps (fun o => ∀ (h : (sTbl o).isSome = true),
      isSpqrChainTag (I := I) (.inl ⟨o, h⟩) = true) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
      dsimp only [qFree] at hq
      cases htb : sTbl o with
      | none => rw [htb] at hq; exact ⟨(fun h => by rw [htb] at h; cases h), ih hq⟩
      | some _ => rw [htb] at hq; cases hq
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hq
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 =>
      simp only [qFree, Bool.and_eq_true] at hq; exact ⟨i1 hq.1, i2 hq.2⟩
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
      simp only [qFree, Bool.and_eq_true] at hq; exact ⟨i1 hq.1.1, i2 hq.1.2, i3 hq.2⟩

private theorem compOps_spqrChainOps_of_e2e :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr eOps Γ t),
      ExprOps isE2EAllowedSpqrChainOp e →
      ExprOps (fun o => ∀ (h : (sTbl o).isSome = true),
        isSpqrChainTag (I := I) (.inl ⟨o, h⟩) = true) (csLiftE e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, ho => by
      have iha := compOps_spqrChainOps_of_e2e a ho.2
      rcases o with p | (_ | c)
      · cases p <;> exact ⟨(fun h => nomatch h), iha⟩
      · exact ho.1.elim
      · cases c with
        | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey => exact ⟨fun _ => rfl, iha⟩
        | _ => exact Bool.noConfusion ho.1
  | _, _, .mulK _ a, ho | _, _, .divK _ a, ho | _, _, .modK _ a, ho | _, _, .not a, ho
  | _, _, .fst a, ho | _, _, .snd a, ho | _, _, .inl a, ho | _, _, .inr a, ho
  | _, _, .some a, ho | _, _, .len a, ho | _, _, .tconst a, ho =>
      compOps_spqrChainOps_of_e2e a ho
  | _, _, .add a b, ho | _, _, .sub a b, ho | _, _, .lt a b, ho | _, _, .eqN a b, ho
  | _, _, .and a b, ho | _, _, .pair a b, ho | _, _, .cons a b, ho | _, _, .take a b, ho
  | _, _, .appendL _ a b, ho | _, _, .findB _ a b, ho | _, _, .anyB _ a b, ho
  | _, _, .mapB _ a b, ho | _, _, .tget a b, ho | _, _, .letE a b, ho =>
      ⟨compOps_spqrChainOps_of_e2e a ho.1, compOps_spqrChainOps_of_e2e b ho.2⟩
  | _, _, .ite a b c, ho | _, _, .caseOpt a b c, ho | _, _, .caseSum a b c, ho
  | _, _, .foldrB _ a b c, ho | _, _, .tset a b c, ho =>
      ⟨compOps_spqrChainOps_of_e2e a ho.1, compOps_spqrChainOps_of_e2e b ho.2.1,
       compOps_spqrChainOps_of_e2e c ho.2.2⟩

private theorem compOps_spqrChainComp_of_e2e :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp eOps (emptyE2EIface (withAtomicSmp I)) Γ t),
      CompOps isE2EAllowedSpqrChainOp c →
      CompOps (fun o => ∀ (h : (sTbl o).isSome = true),
        isSpqrChainTag (I := I) (.inl ⟨o, h⟩) = true) (csLiftCE c)
  | _, _, .ret e, ho => compOps_spqrChainOps_of_e2e e ho
  | _, _, .bind c k, ho => ⟨compOps_spqrChainComp_of_e2e c ho.1, compOps_spqrChainComp_of_e2e k ho.2⟩
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho =>
      ⟨compOps_spqrChainOps_of_e2e b ho.1, compOps_spqrChainComp_of_e2e c ho.2.1,
       compOps_spqrChainComp_of_e2e d ho.2.2⟩
  | _, _, .sample s _, _ => s.elim
  | _, _, .query g _, _ => g.elim
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho | _, _, .mapM _ e b, ho =>
      ⟨compOps_spqrChainOps_of_e2e e ho.1, compOps_spqrChainComp_of_e2e b ho.2⟩
  | _, _, .consumeFirstM _ l p mk, ho =>
      ⟨compOps_spqrChainOps_of_e2e l ho.1, compOps_spqrChainComp_of_e2e p ho.2.1,
       compOps_spqrChainOps_of_e2e mk ho.2.2⟩
  | _, _, .foldM _ l z f, ho =>
      ⟨compOps_spqrChainOps_of_e2e l ho.1, compOps_spqrChainOps_of_e2e z ho.2.1,
       compOps_spqrChainComp_of_e2e f ho.2.2⟩

local macro "spqr_chain_ops" h:term : tactic =>
  `(tactic| (
    apply compOps_spqrChainComp_of_e2e
    dsimp only [spqrRunSendChainComp, spqrRecvGreaterComp, spqrRunRecvChainComp,
      spqrResolveChainComp, Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrChainFromVnC,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrAddEpochOptComp,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrChainAddEpochC,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrChainSendKeyComp,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrChainNextKeyC,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrEpochIdxExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.linksClearSendPrefixExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.clearLinkSendNextExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.listDropExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.listGetExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimChain.listSetExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrChainRecvKeyComp,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrDirKeyComp,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrDirKeyFwdComp,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrKeyAdvanceComp,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrKeyAdvanceFuelComp,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrKeyAdvanceStep,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrListRevExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrPrevGetExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrPrevGetFuelExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrPrevGcExpr,
      Computational.Proofs.E2E.Dsl.SpqrSimHist.spqrPrevGcFuelExpr,
      CompOps, ExprOps, e2ePureOp, e2eCryptoOp, isE2EAllowedSpqrChainOp, isE2ESpqrChainOp]
    exact ⟨$h, by repeat' (first | exact trivial | exact rfl | constructor)⟩))

private theorem lift_spqrResolveChainComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (vn? : Expr eOps Γ (.opt EVnT))
    (ch? : Expr eOps Γ (.opt EChainT)) {Bvn Bch : ℕ}
    (hvn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE vn?) ρ ∧
      SatE (.opt spqrVnT) spqrVnWorkShp ((csLiftE vn?).eval ρ) ∧
      exprWork ctx.WD.f (csLiftE vn?) ρ ≤ Bvn)
    (hch : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE ch?) ρ ∧
      (∀ ch, (csLiftE ch?).eval ρ = some ch → SpqrChainRaw ℓ Pt ch) ∧
      exprWork ctx.WD.f (csLiftE ch?) ρ ≤ Bch)
    (hqvn : qFree sTbl (csLiftE vn?) = true) (hqch : qFree sTbl (csLiftE ch?) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrResolveChainComp (emptyE2EIface (withAtomicSmp I)) vn? ch?)))
      (fun _ y => ∀ ch, y = some ch → SpqrChainRaw ℓ Pt ch) (Bvn + Bch + 2 ^ 36 + 2 ^ 20) :=
  lift_spqrChain_sessOK_of_ctx ctx (by
    dsimp only [spqrResolveChainComp, Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrChainFromVnC,
      liftCompEmpty, liftExpr, e2eCryptoOp, liftOpExpr, CompOps, ExprOps]
    exact ⟨exprOps_spqrChain_of_qFree _ hqch,
      ⟨exprOps_spqrChain_of_qFree _ hqvn, trivial, ⟨fun _ => rfl, trivial⟩⟩, trivial⟩)
    (compNoSQ_liftCompEmpty _)
    (ok_spqrResolveChainComp (mkSpqrChainCtx ctx) (emptyE2ECompLift _) vn? ch?
      (ok_ret_qFree_of_pure (csLiftE vn?) hqvn hvn) (ok_ret_qFree_of_pure (csLiftE ch?) hqch hch))

private theorem lift_spqrRunSendChainComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (vn? : Expr eOps Γ (.opt EVnT))
    (ch? : Expr eOps Γ (.opt EChainT)) (epSec? : Expr eOps Γ (.opt (.prod EU64 EBV256)))
    (msgEpoch : Expr eOps Γ EU64)
    (hvn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE vn?) ρ ∧
      SatE (.opt spqrVnT) spqrVnWorkShp ((csLiftE vn?).eval ρ) ∧
      exprWork ctx.WD.f (csLiftE vn?) ρ ≤ 0)
    (hch : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE ch?) ρ ∧
      (∀ ch, (csLiftE ch?).eval ρ = some ch → SpqrChainRaw ℓ Pt ch) ∧
      exprWork ctx.WD.f (csLiftE ch?) ρ ≤ 0)
    (ho : ExprOps isE2EAllowedSpqrChainOp (.pair (.pair vn? ch?) (.pair epSec? msgEpoch)))
    (hqvn : qFree sTbl (csLiftE vn?) = true) (hqch : qFree sTbl (csLiftE ch?) = true)
    (hqep : qFree sTbl (csLiftE epSec?) = true) (hqm : qFree sTbl (csLiftE msgEpoch) = true)
    (hep : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE epSec?) ρ ∧ True ∧ exprWork ctx.WD.f (csLiftE epSec?) ρ ≤ 0)
    (hm : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgEpoch) ρ ∧ True ∧ exprWork ctx.WD.f (csLiftE msgEpoch) ρ ≤ 0) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRunSendChainComp (emptyE2EIface (withAtomicSmp I))
      vn? ch? epSec? msgEpoch))) (fun _ y => ∀ out, y = some out → SpqrChainJoinable ℓ Pt out.1)
      (2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32) :=
  (lift_spqrChain_sessOK_of_ctx ctx (by spqr_chain_ops ho) (compNoSQ_liftCompEmpty _)
    (ok_spqrRunSendChainComp (mkSpqrChainCtx ctx) (emptyE2ECompLift _) vn? ch? epSec? msgEpoch
      (Bvn := 0) (Bch := 0) (Bep := 0) (Bm := 0)
      (ok_ret_qFree_of_pure (csLiftE vn?) hqvn hvn) (ok_ret_qFree_of_pure (csLiftE ch?) hqch hch)
      (ok_ret_qFree_of_pure (csLiftE epSec?) hqep hep)
      (ok_ret_qFree_of_pure (csLiftE msgEpoch) hqm hm))) <~ (by omega)

private theorem lift_spqrRecvGreaterComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (parts : Expr eOps Γ EPartsT)
    (msgIdx : Expr eOps Γ EU32)
    (hp : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE parts) ρ ∧
      StatePartsWF ℓ Pt ((csLiftE parts).eval ρ) ∧ exprWork ctx.WD.f (csLiftE parts) ρ ≤ 0)
    (hm : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgIdx) ρ ∧ True ∧ exprWork ctx.WD.f (csLiftE msgIdx) ρ ≤ 0)
    (ho : ExprOps isE2EAllowedSpqrChainOp (.pair parts msgIdx))
    (hqp : qFree sTbl (csLiftE parts) = true) (hqm : qFree sTbl (csLiftE msgIdx) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRecvGreaterComp (emptyE2EIface (withAtomicSmp I)) parts msgIdx)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (2 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 27) :=
  (lift_spqrChain_sessOK_of_ctx ctx (by spqr_chain_ops ho) (compNoSQ_liftCompEmpty _)
    (ok_spqrRecvGreaterComp (mkSpqrChainCtx ctx) (emptyE2ECompLift _) parts msgIdx (Bp := 0) (Bm := 0)
      (ok_ret_qFree_of_pure (csLiftE parts) hqp fun ρ hp0 hρ0 =>
        let ⟨h1, h2, h3⟩ := hp ρ hp0 hρ0
        let ⟨_, hv1, hvn, hch⟩ := spqrStateSplit_parts_post' ctx h2
        ⟨h1, ⟨hv1, hvn, hch⟩, h3⟩)
      (ok_ret_qFree_of_pure (csLiftE msgIdx) hqm hm))).conseq
    (fun _ h => h) (fun _ _ _ hy out hout => by
      subst hout; have hb : (sEnc (.bytes 32) out.1).length ≤ 9 * 352000 + 1 := hy.1.2
      rw [aEnc_bytes_length] at hb; omega) (by omega)

private theorem lift_spqrRunRecvChainComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (vn? : Expr eOps Γ (.opt EVnT))
    (ch? : Expr eOps Γ (.opt EChainT)) (epSec? : Expr eOps Γ (.opt (.prod EU64 EBV256)))
    (msgEpoch : Expr eOps Γ EU64) (msgIdx : Expr eOps Γ EU32)
    (hvn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE vn?) ρ ∧
      SatE (.opt spqrVnT) spqrVnWorkShp ((csLiftE vn?).eval ρ) ∧
      exprWork ctx.WD.f (csLiftE vn?) ρ ≤ 0)
    (hch : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE ch?) ρ ∧
      (∀ ch, (csLiftE ch?).eval ρ = some ch → SpqrChainRaw ℓ Pt ch) ∧
      exprWork ctx.WD.f (csLiftE ch?) ρ ≤ 0)
    (hep : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE epSec?) ρ ∧ True ∧ exprWork ctx.WD.f (csLiftE epSec?) ρ ≤ 0)
    (hm : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgEpoch) ρ ∧ True ∧ exprWork ctx.WD.f (csLiftE msgEpoch) ρ ≤ 0)
    (hi : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgIdx) ρ ∧ True ∧ exprWork ctx.WD.f (csLiftE msgIdx) ρ ≤ 0)
    (ho : ExprOps isE2EAllowedSpqrChainOp (.pair (.pair vn? ch?) (.pair epSec? (.pair msgEpoch msgIdx))))
    (hqvn : qFree sTbl (csLiftE vn?) = true) (hqch : qFree sTbl (csLiftE ch?) = true)
    (hqep : qFree sTbl (csLiftE epSec?) = true) (hqm : qFree sTbl (csLiftE msgEpoch) = true)
    (hqi : qFree sTbl (csLiftE msgIdx) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRunRecvChainComp (emptyE2EIface (withAtomicSmp I))
      vn? ch? epSec? msgEpoch msgIdx)))
      (fun _ y => ∀ out, y = some out → SpqrChainJoinable ℓ Pt out.1)
      (3 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 31) :=
  (lift_spqrChain_sessOK_of_ctx ctx (by spqr_chain_ops ho) (compNoSQ_liftCompEmpty _)
    (ok_spqrRunRecvChainComp (mkSpqrChainCtx ctx) (emptyE2ECompLift _) vn? ch? epSec? msgEpoch
      msgIdx (Bvn := 0) (Bch := 0) (Bep := 0) (Bm := 0) (Bi := 0)
      (ok_ret_qFree_of_pure (csLiftE vn?) hqvn hvn) (ok_ret_qFree_of_pure (csLiftE ch?) hqch hch)
      (ok_ret_qFree_of_pure (csLiftE epSec?) hqep hep)
      (ok_ret_qFree_of_pure (csLiftE msgEpoch) hqm hm)
      (ok_ret_qFree_of_pure (csLiftE msgIdx) hqi hi))) <~ (by omega)

/-! ### §3C. SPQR Send & `mkPub*AtomicC` -/

private theorem sat_pqShp_of_len_le {pq' : Bytes} (hpq' : pq'.length ≤ 352000) :
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq' := by
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  dsimp only [B, Sat, atomicSig, AtomicSort.blocks, outerPrimCap]; simp only [hp32]
  rw [aEnc_bytes_length]; have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
  exact ⟨by omega, by omega⟩

/-- Shared `wk1Comp`-bind bridge unifying `spqrSendAtomicC_sessOK` and `spqrRecvAtomicC_sessOK`. -/
private theorem lift_wk1Comp_bind_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {Ra : a.denote → Prop} {Q0 Q : b.denote → Prop}
    {inpE : Expr aOps Γ a} {body : Comp aOps (withAtomicSmp I) [a] b} {Be Bb : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ x => Ra x) Be)
    (hbody0 : ctx.OK (fun ρ0 => Ra (envHd ρ0)) (ctx.lC body) (fun _ y => Q0 y) Bb)
    (hQ : ∀ y, Q0 y → Q y) :
    ctx.OK P (ctx.lC (.bind (.ret inpE) (wk1Comp (Γ := Γ) body))) (fun _ y => Q y) (Be + Bb) := by
  dsimp only [CryptoSOKCtx.lC]; rw [liftSessReC_bind]
  have hwk : lReC ctx.hw0 (wk1Comp (Γ := Γ) body) =
      (ctx.lC body).renameM (fun ⦃_⦄ v => wk1Ren v) := by
    dsimp only [wk1Comp, CryptoSOKCtx.lC]; rw [renComp_eq_renameM wk1Ren body, liftSessReC_renameM]
  rw [hwk]
  have hbody := hbody0.renameM (fun ⦃_⦄ v => wk1Ren v)
    (P' := fun ρ1 : Env (a :: Γ) => P (envTl ρ1) ∧ Ra (envHd ρ1)) (Q' := fun _ y => Q y)
    fun ρ1 hp1 hρ1 => by
      rcases ρ1 with _ | ⟨x, _⟩
      exact ⟨.cons x .nil, hp1.2, ⟨hρ1.1, trivial⟩,
        fun _ v => by rcases v with _ | v' <;> [rfl; nomatch v'], fun _ hy => hQ _ hy⟩
  exact (SessOK.bind he hbody) <~ le_rfl

private theorem effSaltE_ok (ctx : CCtx) {Γ : List (Ty sSig)} (s : Expr aOps Γ (.opt BV256))
    (ρ : Env Γ) {Bs : ℕ} (hs : exprFitsW w sEnc s ρ ∧ exprWork ctx.WD.f s ρ ≤ Bs) :
    exprFitsW w sEnc (effSaltE s) ρ ∧ exprWork ctx.WD.f (effSaltE s) ρ ≤ Bs + 250000 := by
  have hlit := sessPureScalar_ok ctx (.bv256Lit 0) .unit ρ (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv256 ctx 0)
  dsimp only [effSaltE, sOpPure]
  exact ⟨exprFitsW_caseOpt hs.1 (fun _ => hlit.1) (fun _ _ => trivial),
    exprWork_caseOpt_le hs.2 (fun _ => hlit.2) (fun _ _ => Nat.zero_le _)⟩

private theorem lift_spqrSendComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (e : Expr eOps Γ (.prod (EB 32) EBV512)) {Be : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE e) ρ ∧
      ((csLiftE e).eval ρ).1.length ≤ 3600000 ∧ exprWork ctx.WD.f (csLiftE e) ρ ≤ Be)
    (hqe : qFree sTbl (csLiftE e) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrSendComp (emptyE2EIface (withAtomicSmp I)) e)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧ out.2.2.length ≤ 96)
      (Be + 4 * w + 2 ^ 39) := by
  let braidOutT : Ty (e2eSig ℓ) := .prod (EB 32) (.prod EU64 (.prod (.opt (.prod EU64 EBV256)) (EB 64)))
  dsimp only [spqrSendComp, spqrBraidSendC]
  rw [hlcBind, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet, hlcBind, hlcRet, hlcOpt, hlcRet,
    hlcBind, hlcOpt, hlcRet, hlcRet]
  refine liftSessReC_bind_sessOK ctx (R := fun _ (p : Bytes × BitVec 512) => p.1.length ≤ 3600000)
    (B₁ := Be) (B₂ := 4 * w + 2 ^ 39) (liftSessReC_ret_qFree_sessOK ctx hqe he) ?_ (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx (Qa := fun _ parts => StatePartsWF ℓ Pt parts)
    (Be := 2 ^ 30) (Bn := 4 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨pq, coins⟩, ρ0⟩
      have hsp := sessPureOp_spqrStateSplit_ok ctx
        (csLiftE (.fst .v0 : Expr _ (.prod (EB 32) EBV512 :: Γ) (EB 32)))
        (.cons (pq, coins) ρ0) (Ba := 0) ⟨trivial, hp1.2, le_rfl⟩
      exact ⟨hsp.1, hsp.2.2, hsp.2.1⟩) (ret_none_sessOK ctx) ?_ (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx (Qa := fun _ (v1 : Bytes) => v1.length ≤ 64000)
    (Be := 0) (Bn := 4 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨_, _⟩
      exact ⟨trivial, le_rfl, (spqrStateSplit_parts_post' ctx hp2.2).1⟩)
    (liftSessReC_ret_qFree_sessOK ctx rfl fun ρ2 _ _ => by
      have hnil := bytesLitNil_ok ctx 32 (by decide) ρ2
      exact ⟨⟨hnil.1, trivial, hnil.1⟩, fun out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
          AtomicPureOp.eval] at hout
        cases hout; exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
        by have hw0 := hnil.2
           dsimp only [CryptoSOKCtx.WD, liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp,
             exprWork] at hw0 ⊢; omega⟩) ?_ (by omega)
  refine liftSessReC_bind_sessOK ctx
    (R := fun _ (res : Bool × Option (liftTy (Pt := Pt) braidOutT).denote) =>
      ∀ bo, res.2 = some bo → bo.1.length ≤ 2 ^ 20 ∧ bo.2.2.2.length ≤ 2 ^ 20)
    (B₁ := w + 2 ^ 35) (B₂ := 3 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 27) ?_ ?_ (by omega)
  · have ha : ctx.OK (fun ρ3 : Env (liftCtx (Pt := Pt)
        (EB 32 :: EPartsT :: .prod (EB 32) EBV512 :: Γ)) => (envHd ρ3).length ≤ 64000)
        (ctx.lE (csLiftE (.pair .v0 (.snd .v2) : Expr _ _ (.prod (EB 32) EBV512))))
        (fun _ va => (layEnc sEnc (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrBraidSend.dom ℓ Pt)
          (noTbl_of_check _ rfl)) va).length ≤ 600000) 0 :=
      liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 hp3 _ => by
        rcases ρ3 with _ | ⟨v1, _ | ⟨_, _ | ⟨⟨_, coins⟩, _⟩⟩⟩
        refine ⟨⟨trivial, trivial⟩, ?_, le_rfl⟩
        simp only [Expr.v0, Expr.v2, liftExpr, liftVar, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ, envHd] at hp3 ⊢
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl), layEnc_sLayPt_base,
          layEnc_sLayPt_base, List.length_append, aEnc_bytes_length ℓ Pt 32 v1,
          show (sEnc .bv512 coins).length = 512 from encode_bv_length coins]; omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrBraidSend.cod ℓ Pt)
    have hK0 : K0 ≤ 2000 := by dsimp only [K0, AtomicSpqrKemOp.cod, U64, BV256, B, sLayPtK]; norm_num
    have hcap : sessOpAnsCap ℓ (.spqr .spqrBraidSend) = 8388608 := by
      dsimp only [sessOpAnsCap]; norm_num
    change ctx.OK _ (ctx.lE (sessSpqrKemOp .spqrBraidSend _)) _ (w + 2 ^ 35)
    exact (liftSessReE_spqrOp_lay_sessOK ctx .spqrBraidSend 600000 ha).conseq (fun _ hp => hp.2)
      (fun _ res _ hres bo hbo => by
        have hlay := hres.2.1; rcases res with ⟨okB, bo?⟩; dsimp only at hbo; subst hbo
        rcases bo with ⟨v1', msgEp, epSec?, sfx⟩
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl), layEnc_sLayPt_bool,
          layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base (b := .bytes 32), layEnc_sLayPt_base (b := .bytes 64), hcap] at hlay
        simp only [List.length_append, List.length_singleton, List.length_cons,
          aEnc_bytes_length ℓ Pt 32 v1', aEnc_bytes_length ℓ Pt 64 sfx] at hlay
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; rw [hcap]
          have hm := Nat.mul_le_mul_right 8388608 (by omega : K0 + 2 ≤ 2002)
          have h35 : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
          omega)
  · refine liftSessReC_caseOpt_qFree_sessOK ctx
      (Qa := fun _ (bo : (liftTy (Pt := Pt) braidOutT).denote) =>
        bo.1.length ≤ 2 ^ 20 ∧ bo.2.2.2.length ≤ 2 ^ 20)
      (Be := 0) (Bn := 3 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 27) rfl
      (fun ρ4 hp4 _ => by rcases ρ4 with _ | ⟨_, _⟩; exact ⟨trivial, le_rfl, hp4.2⟩)
      (ret_none_sessOK ctx) ?_ (by omega)
    let Γ5 := braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT :: .prod (EB 32) EBV512 :: Γ
    refine liftSessReC_bind_sessOK ctx
      (R := fun _ y => ∀ out, y = some out → SpqrChainJoinable ℓ Pt out.1)
      (B₁ := 3 * w + 2 ^ 38) (B₂ := 2 ^ 37 + 2 ^ 27)
      ((lift_spqrRunSendChainComp_sessOK ctx (Γ := Γ5)
        (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0))
        (fun ρ5 hp5 _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨trivial, (spqrStateSplit_parts_post' ctx hp5.1.1.1.1.1.2).2.2.1, le_rfl⟩)
        (fun ρ5 hp5 _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨trivial, (spqrStateSplit_parts_post' ctx hp5.1.1.1.1.1.2).2.2.2, le_rfl⟩)
        (by repeat' (first | exact trivial | constructor))
        rfl rfl rfl rfl (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)) <~ (by omega)) ?_ (by omega)
    refine liftSessReC_caseOpt_v0_none_sessOK ctx
      (Qa := fun _ (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × _) => SpqrChainJoinable ℓ Pt out.1)
      (fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2) ?_
    refine liftSessReC_ret_qFree_sessOK ctx rfl fun ρ7 hp7 _ => by
      let Γ7 := .prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) :: Γ5
      rcases ρ7 with _ | ⟨⟨ch', idx, mkBv⟩, _ | ⟨r1, _ | ⟨⟨v1', msgEp, epSec?, sfx⟩,
        _ | ⟨r2, _ | ⟨r3, _ | ⟨parts, ρ0⟩⟩⟩⟩⟩⟩
      let ρ7' : Env (liftCtx (Pt := Pt) Γ7) := .cons (ch', (idx, mkBv)) (.cons r1
        (.cons (v1', (msgEp, (epSec?, sfx))) (.cons r2 (.cons r3 (.cons parts ρ0)))))
      have hj := sessPureOp_spqrStateJoin_ok ctx
        (csLiftE (.pair (.some (.fst .v2)) (.pair (.fst (.snd .v5)) (.some (.fst .v0))) :
          Expr _ Γ7 EPartsT)) ρ7' (Ba := 0)
        ⟨⟨trivial, trivial, trivial⟩, fun _ hv => by cases hv; exact hp7.1.1.1.2.1,
          (spqrStateSplit_parts_post' ctx hp7.1.1.1.1.1.1.1.1.2).2.2.1,
          fun _ hc => by cases hc; exact hp7.2, le_rfl⟩
      have hm := sessPureOp_spqrAssembleMsg_ok ctx
        (csLiftE (.pair (.fst (.snd .v2)) (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v2)))) :
          Expr _ Γ7 (.prod EU64 (.prod EU32 (EB 64))))) ρ7' (Ba := 0)
        ⟨⟨trivial, trivial, trivial⟩, hp7.1.1.1.2.2, le_rfl⟩
      refine ⟨⟨hj.1, trivial, hm.1⟩, fun out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp] at hout
        cases hout; exact ⟨List.length_take_le (32 * 11000) _, List.length_take_le 96 _⟩, ?_⟩
      have hjw := hj.2.2; have hmw := hm.2.2
      have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
      have h27 : (2 ^ 27 : ℕ) = 134217728 := by norm_num
      simp only [CryptoSOKCtx.WD, ρ7', liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp,
        Expr.v0, Expr.v2, Expr.v5, liftVar, exprWork] at hjw hmw ⊢; omega

private theorem spqrSendAtomicC_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (inpE : Expr aOps Γ (.prod (B 32) BV512)) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ p => p.1.length ≤ 3600000) Be) :
    ctx.OK P (ctx.lC (spqrSendAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.length ≤ 96)
      (Be + 4 * w + 2 ^ 39) :=
  (lift_wk1Comp_bind_sessOK ctx he
    (lift_spqrSendComp_sessOK ctx (Γ := [.prod (EB 32) EBV512])
      (P := fun ρ0 => (envHd ρ0).1.length ≤ 3600000) .v0 (Be := 0)
      (fun ρ0 hp0 _ => by rcases ρ0 with _ | ⟨_, _⟩; exact ⟨trivial, hp0, le_rfl⟩) rfl)
    (fun _ hy out hout => let ⟨h1, h2⟩ := hy out hout; ⟨h1, sat_pqShp_of_len_le h1, h2⟩)) <~
    (by omega)

private theorem mkPubRawAtomicC_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (inpE : Expr aOps Γ (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ p => p.1.length ≤ 3600000 ∧
      ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be) :
    ctx.OK P (ctx.lC (mkPubRawAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.1.length ≤ 96 ∧
        (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 4 * w + 2 ^ 39 + 2 ^ 20) := by
  dsimp only [mkPubRawAtomicC, CryptoSOKCtx.lC]; rw [liftSessReC_bind, liftSessReC_bind]
  let inpT : Ty sSig := .prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))
  let sendOutT : Ty sSig := .prod (B 32) (.prod (.opt BV256) (B 32))
  let retE : Expr aOps (.opt sendOutT :: inpT :: Γ) (.opt (.prod (B 32) lpubT)) :=
    .caseOpt .v0 .none (.some (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v2)))
      (.pair (.snd (.snd .v0)) (.pair (effSaltE (.fst (.snd .v0))) (.snd (.snd (.snd .v2))))))))
  have hsend := spqrSendAtomicC_sessOK ctx (.pair (.fst .v0) (.fst (.snd .v0))) (Be := 0)
    (liftSessReE_ret_qFree_sessOK ctx
      (P := fun ρ1 : Env (inpT :: Γ) => P (envTl ρ1) ∧ (envHd ρ1).1.length ≤ 3600000 ∧
        ∀ addr, (envHd ρ1).2.2.2 = some addr → addr.length ≤ 64)
      (e := (.pair (.fst .v0) (.fst (.snd .v0)) : Expr _ (inpT :: Γ) (.prod (B 32) BV512))) rfl
      fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact ⟨⟨trivial, trivial⟩, hp1.2.1, le_rfl⟩)
  have hret : ctx.OK (fun ρ2 : Env (.opt sendOutT :: inpT :: Γ) =>
      (P (envTl (envTl ρ2)) ∧ (envHd (envTl ρ2)).1.length ≤ 3600000 ∧
        ∀ addr, (envHd (envTl ρ2)).2.2.2 = some addr → addr.length ≤ 64) ∧
      ∀ out, envHd ρ2 = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.length ≤ 96)
      (ctx.lC (.ret retE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.1.length ≤ 96 ∧
        (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2) 250000 :=
    liftSessReC_ret_qFree_sessOK ctx rfl fun ρ2 hp2 _ => by
      have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
      refine ⟨exprFitsW_caseOpt trivial (fun _ => trivial) (fun sv _ =>
        ⟨trivial, trivial, trivial,
          (effSaltE_ok ctx (.fst (.snd .v0)) (.cons sv ρ2) (Bs := 0) ⟨trivial, le_rfl⟩).1, trivial⟩),
        fun out hout => ?_,
        (exprWork_caseOpt_le (show exprWork ctx.WD.f .v0 ρ2 ≤ 0 by rfl) (fun _ => Nat.zero_le _)
          fun sv _ => by
            have hs := (effSaltE_ok ctx (.fst (.snd .v0)) (.cons sv ρ2) (Bs := 0) ⟨trivial, le_rfl⟩).2
            change 0 + (0 + (0 + (exprWork ctx.WD.f (effSaltE (.fst (.snd .v0))) (.cons sv ρ2) + 0)))
              ≤ 250000; omega).trans (by omega)⟩
      rcases ρ2 with _ | ⟨_ | ⟨pq1, s1?, msg1⟩, _ | ⟨⟨pq0, r0, pn0, addr?⟩, ρ0⟩⟩
      · cases hout
      · obtain ⟨hpq', hpqSat, hmsg⟩ := hp2.2 (pq1, s1?, msg1) rfl; dsimp only at hmsg
        have haddr := hp2.1.2.2; dsimp only [envHd, envTl] at haddr
        simp only [retE, Expr.v0, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hout
        cases hout
        refine ⟨hpq', hpqSat, hmsg, haddr, sat_u32 pn0,
          ⟨by dsimp only [B, Sat, atomicSig, AtomicSort.blocks]; simp only [hp32]; omega,
           by show (sEnc (.bytes 32) msg1).length ≤ 865; rw [aEnc_bytes_length]; omega⟩,
          sat_bv256 _, ?_⟩
        cases haddr' : addr? with
        | none => exact trivial
        | some av =>
            have hav := haddr av haddr'
            exact ⟨by dsimp only [B, Sat, atomicSig, AtomicSort.blocks]; simp only [hp32]; omega,
              by show (sEnc (.bytes 32) av).length ≤ 577; rw [aEnc_bytes_length]; omega⟩
  exact (SessOK.bind he (SessOK.bind hsend hret)) <~ (by omega)

private theorem mkPubAtomicC_impl (ctx : CCtx) (idA idB : IdentityKey) {Γ : List (Ty sSig)}
    {P : Env Γ → Prop} (sBaseE : Expr aOps Γ (simBaseT ℓ Pt)) (qBE : Expr aOps Γ .bool)
    (rqE : Expr aOps Γ BV512) (pnE : Expr aOps Γ U32) {Bs Bq Br Bp : ℕ}
    (hs : ctx.OK P (ctx.lE sBaseE)
      (fun _ sb => sb.2.1.1.length ≤ 3600000 ∧ sb.2.1.2.length ≤ 3600000) Bs)
    (hq : ctx.OK P (ctx.lE qBE) (fun _ _ => True) Bq)
    (hr : ctx.OK P (ctx.lE rqE) (fun _ _ => True) Br)
    (hp : ctx.OK P (ctx.lE pnE) (fun _ _ => True) Bp) :
    ctx.OK P (ctx.lC (mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.1.length ≤ 96 ∧
        (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Bs + Bq + Br + Bp + 4 * w + 2 ^ 39 + 2 ^ 21) := by
  dsimp only [mkPubAtomicC]
  have htup := (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq
    (liftSessReE_pair_sessOK hr hp))).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
  let tB := Ty.prod (simBaseT ℓ Pt) (.prod .bool (.prod BV512 U32))
  let bodyE : Expr aOps (tB :: Γ) (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))) :=
    .pair (pGet (ssPq (.fst .v0)) (.fst (.snd .v0))) (.pair (.fst (.snd (.snd .v0)))
      (.pair (.snd (.snd (.snd .v0))) (.ite (.and (.not (.fst (.snd .v0))) (ssUnackA (.fst .v0)))
        (optBytesLitE (paramsV1 C K_ml idA idB).addrAB) .none)))
  have hqb : qFree sTbl bodyE = true := by
    dsimp only [bodyE, pGet, ssPq, ssUnackA, optBytesLitE, sOpPure]
    cases (paramsV1 C K_ml idA idB).addrAB <;> rfl
  have hbody : ctx.OK (fun ρ1 : Env (tB :: Γ) => P (envTl ρ1) ∧
      (envHd ρ1).1.2.1.1.length ≤ 3600000 ∧ (envHd ρ1).1.2.1.2.length ≤ 3600000) (ctx.lE bodyE)
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) 250000 :=
    liftSessReE_ret_qFree_sessOK ctx hqb fun ρ1 hp1 _ => by
      have hoptLit := optBytesLitE_le36_ok ctx (paramsV1 C K_ml idA idB).addrAB
        (serializedPartyAddresses_len_le_36 .A .B) ρ1
      have hpget := pGet_pure_ok (w := w) sEnc ctx.WD.f (ssPq (.fst .v0)) (.fst (.snd .v0)) ρ1
        ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      refine ⟨⟨hpget.1, trivial, trivial,
        exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => hoptLit.1) (fun _ => trivial)⟩, ⟨?_, ?_⟩, ?_⟩
      · rcases ρ1 with _ | ⟨⟨_, qv, _, _⟩, _⟩
        dsimp only [bodyE, Expr.eval]; rw [hpget.2.1]; cases qv <;> [exact hp1.2.1; exact hp1.2.2]
      · intro addr h; dsimp only [bodyE, Expr.eval] at h
        by_cases hc : (!((Expr.v0 (O := aOps)).eval ρ1).2.1 &&
            (ssUnackA (O' := aOps) Expr.v0.fst).eval ρ1) = true
        · simp only [hc, ↓reduceIte] at h; exact (hoptLit.2.1 addr h).trans (by decide)
        · simp only [hc, ↓reduceIte] at h; cases h
      · have hw1 : exprWork ctx.WD.f (pGet (ssPq (.fst .v0)) (.fst (.snd .v0))) ρ1 = 0 :=
          exprWork_of_exprNoOp ctx.WD.f _ rfl ρ1
        have hw2 := exprWork_ite_le (c := .and (.not (.fst (.snd .v0))) (ssUnackA (.fst .v0)))
          (b := .none) (wf := ctx.WD.f) (ρ := ρ1) (B := 250000)
          (Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f _ rfl ρ1)) hoptLit.2.2 (Nat.zero_le 250000)
        change exprWork ctx.WD.f _ ρ1 + (0 + (0 + exprWork ctx.WD.f _ ρ1)) ≤ 250000; omega
  exact (mkPubRawAtomicC_sessOK ctx _ (liftSessReE_letE_sessOK htup hbody)) <~ (by omega)

/-! ### §3D. SPQR Recv & `parseRecv*AtomicC` -/

private def PrepPartsWF (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ v1, parts.1 = some v1 → v1.length ≤ 2 ^ 20) ∧
    Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp parts.2.1 ∧
    (∀ ch, parts.2.2 = some ch → SpqrChainRaw ℓ Pt ch)

private theorem prepPartsWF_of_statePartsWF (ctx : CCtx)
    {parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote} (h : StatePartsWF ℓ Pt parts) :
    PrepPartsWF ℓ Pt parts :=
  let ⟨hv1, _, hvn, hch⟩ := spqrStateSplit_parts_post' ctx h
  ⟨fun v1 hv => (hv1 v1 hv).trans (by norm_num), hvn, hch⟩

private theorem lift_spqrRecvPrepStateComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (parts : Expr eOps Γ EPartsT)
    (msgVer curVer : Expr eOps Γ EU8) (stillNeg : Expr eOps Γ .bool) {Bprt Bmv Bcv Bsn : ℕ}
    (hprt : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE parts) ρ ∧
      StatePartsWF ℓ Pt ((csLiftE parts).eval ρ) ∧ exprWork ctx.WD.f (csLiftE parts) ρ ≤ Bprt)
    (hmv : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgVer) ρ ∧ exprWork ctx.WD.f (csLiftE msgVer) ρ ≤ Bmv)
    (hcv : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE curVer) ρ ∧ exprWork ctx.WD.f (csLiftE curVer) ρ ≤ Bcv)
    (hsn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE stillNeg) ρ ∧ exprWork ctx.WD.f (csLiftE stillNeg) ρ ≤ Bsn)
    (hqprt : qFree sTbl (csLiftE parts) = true) (hqmv : qFree sTbl (csLiftE msgVer) = true)
    (hqcv : qFree sTbl (csLiftE curVer) = true) (hqsn : qFree sTbl (csLiftE stillNeg) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRecvPrepStateComp (emptyE2EIface (withAtomicSmp I))
      parts msgVer curVer stillNeg)))
      (fun _ y => ∀ parts', y = some parts' → PrepPartsWF ℓ Pt parts')
      (Bprt + Bmv + Bcv + Bsn + 2 * w + 2 ^ 37) := by
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT (.prod EU8 (.prod EU8 .bool))
  dsimp only [spqrRecvPrepStateComp, spqrNegotiateInitC]
  rw [hlcBind, hlcRet, hlcIte, hlcRet, hlcIte, hlcRet, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet,
    hlcBind, hlcOpt, hlcRet, hlcRet]
  have hqargs : qFree sTbl (csLiftE (.pair parts (.pair msgVer (.pair curVer stillNeg)))) = true := by
    simp only [liftExpr, qFree, hqprt, hqmv, hqcv, hqsn, Bool.and_self]
  refine liftSessReC_bind_sessOK ctx (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      StatePartsWF ℓ Pt p.1) (B₁ := Bprt + Bmv + Bcv + Bsn) (B₂ := 2 * w + 2 ^ 37)
    (liftSessReC_ret_qFree_sessOK ctx hqargs fun ρ hp hρ =>
      ⟨⟨(hprt ρ hp hρ).1, ⟨(hmv ρ hp hρ).1, ⟨(hcv ρ hp hρ).1, (hsn ρ hp hρ).1⟩⟩⟩,
        (hprt ρ hp hρ).2.1, (Nat.add_le_add (hprt ρ hp hρ).2.2 (Nat.add_le_add (hmv ρ hp hρ).2
          (Nat.add_le_add (hcv ρ hp hρ).2 (hsn ρ hp hρ).2))).trans (by omega)⟩) ?_ (by omega)
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 250000) (Bt := 2 * w + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 _ _ => sessPureScalar_ok ctx .u8Eq
      (csLiftE (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) : Expr _ (argsT :: Γ) (.prod EU8 EU8)))
      ρ1 (Ba := 0) ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial)
    (liftSessReC_ret_qFree_sessOK ctx rfl fun ρ1 hp1 _ => ⟨trivial, fun parts' hp' => by
      rcases ρ1 with _ | ⟨⟨prts, _⟩, _⟩
      simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hp'
      injection hp' with hp''; subst hp''; exact prepPartsWF_of_statePartsWF ctx hp1.1.2,
      Nat.zero_le _⟩) ?_ (by omega)
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 500000) (Bt := 2 * w + 2 ^ 36 + 2 ^ 34 + 2 ^ 21) rfl
    (fun ρ1 _ _ => by
      have hl8 := sessPureScalar_ok ctx (.u8Lit 0#8) .unit ρ1 (Ba := 0) ⟨trivial, le_rfl⟩
        (valFitsW_bv8 ctx _)
      have hlt8 := sessPureScalar_ok ctx .u8Lt
        (.pair (sessPureOp (.u8Lit 0#8) .unit) (csLiftE (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU8)))
        ρ1 (Ba := 250000) ⟨⟨hl8.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 250000; exact hl8.2⟩ trivial
      exact ⟨⟨hlt8.1, trivial⟩, (Nat.add_le_add hlt8.2 (Nat.zero_le 0)).trans (by norm_num)⟩)
    (ret_none_sessOK ctx) ?_ (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx
    (Qa := fun _ vn => SatE (.opt spqrVnT) spqrVnWorkShp (some vn))
    (Be := 0) (Bn := 2 * w + 2 ^ 36 + 2 ^ 34 + 2 ^ 21) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨prts, _⟩, _⟩
      have hvnSat : SatE (.opt spqrVnT) spqrVnWorkShp prts.2.1 :=
        (spqrStateSplit_parts_post' ctx hp1.1.1.2).2.2.1
      exact ⟨trivial, le_rfl, fun vn hvn => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hvn
        rw [hvn] at hvnSat; exact hvnSat⟩) (ret_none_sessOK ctx) ?_ (by omega)
  let negResT : Ty (e2eSig ℓ) := .prod .bool (.opt (.opt (EB 32)))
  refine liftSessReC_bind_sessOK ctx
    (R := fun _ (res : Bool × Option (Option Bytes)) =>
      ∀ v1?, res.2 = some v1? → ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20)
    (B₁ := w + 2 ^ 34) (B₂ := 2 ^ 36 + 2 ^ 20) ?_ ?_ (by omega)
  · have ha : ctx.OK (fun ρ2 : Env (liftCtx (Pt := Pt) (EVnT :: argsT :: Γ)) =>
        SatE (.opt spqrVnT) spqrVnWorkShp (some (envHd ρ2)))
        (ctx.lE (csLiftE (.pair (.fst (.snd .v1)) (.pair (.fst (.snd .v0)) (.fst .v0)) :
          Expr _ (EVnT :: argsT :: Γ) (.prod EU8 (.prod EU32 (EB 32))))))
        (fun _ va => (layEnc sEnc (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrNegotiateInit.dom ℓ Pt)
          (noTbl_of_check _ rfl)) va).length ≤ 1024) 0 :=
      liftSessReE_ret_qFree_sessOK ctx rfl fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨⟨auth, dirI, _⟩, _ | ⟨⟨_, mv, _⟩, _⟩⟩
        refine ⟨⟨trivial, trivial, trivial⟩, ?_, le_rfl⟩
        have hauth : (sEnc (.bytes 32) auth).length ≤ 577 := hp2.1.2
        have hmv8 : (sEnc .u8 mv).length = 8 := encode_bv_length mv
        have hdir32 : (sEnc .u32 dirI).length = 32 := encode_bv_length dirI
        simp only [liftExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ]
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base,
          List.length_append, List.length_append, hmv8, hdir32]; omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrNegotiateInit.cod ℓ Pt)
    have hK0 : K0 ≤ 800 := by dsimp only [K0, AtomicSpqrKemOp.cod, B, sLayPtK]; norm_num
    have hcapNi : sessOpAnsCap ℓ (.spqr .spqrNegotiateInit) = 8388608 := by
      dsimp only [sessOpAnsCap]; norm_num
    change ctx.OK _ (ctx.lE (sessSpqrKemOp .spqrNegotiateInit _)) _ (w + 2 ^ 34)
    exact (liftSessReE_spqrOp_lay_sessOK ctx .spqrNegotiateInit 1024 ha).conseq (fun _ hp => hp.2)
      (fun _ res _ hres v1? hv1? v1 hv1 => by
        have hlay := hres.2.1; rcases res with ⟨okB, out?⟩; dsimp only at hv1?; subst hv1?; subst hv1
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl), layEnc_sLayPt_bool,
          layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_base (b := .bytes 32), hcapNi, List.length_append, List.length_singleton,
          List.length_cons, List.length_cons, aEnc_bytes_length ℓ Pt 32 v1] at hlay; omega)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; rw [hcapNi]
          have hm := Nat.mul_le_mul_right 8388608 (by omega : K0 + 2 ≤ 802)
          have h34 : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
          omega)
  · refine liftSessReC_caseOpt_qFree_sessOK ctx
      (Qa := fun _ (v1? : Option Bytes) => ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20)
      (Be := 0) (Bn := 2 ^ 36 + 2 ^ 20) rfl
      (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨_, _⟩; exact ⟨trivial, le_rfl, hp3.2⟩)
      (ret_none_sessOK ctx) ?_ (by omega)
    let Γ4 : List (Ty (e2eSig ℓ)) := .opt (EB 32) :: negResT :: EVnT :: argsT :: Γ
    refine liftSessReC_bind_sessOK ctx (R := fun _ y => ∀ ch, y = some ch → SpqrChainRaw ℓ Pt ch)
      (B₁ := 2 ^ 36 + 2 ^ 20) (B₂ := 0)
      ((lift_spqrResolveChainComp_sessOK ctx (Γ := Γ4) (.some .v2) (.snd (.snd (.fst .v3)))
        (Bvn := 0) (Bch := 0)
        (fun ρ4 hp4 _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨trivial, hp4.1.1.1.2, le_rfl⟩)
        (fun ρ4 hp4 _ => by
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
          exact ⟨trivial, (spqrStateSplit_parts_post' ctx hp4.1.1.1.1.1.1.1.2).2.2.2, le_rfl⟩)
        rfl rfl) <~ (by omega)) ?_ (by omega)
    refine liftSessReC_caseOpt_v0_none_sessOK ctx (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
      (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _⟩; exact hp5.2) ?_
    exact liftSessReC_ret_qFree_sessOK ctx rfl fun ρ6 hp6 _ => ⟨⟨trivial, trivial, trivial⟩,
      fun parts' hp' => by
        rcases ρ6 with _ | ⟨ch, _ | ⟨_, _ | ⟨v1?, _⟩⟩⟩
        simp only [liftExpr, Expr.v0, Expr.v2, liftVar, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ] at hp'
        injection hp' with hp''; subst hp''
        exact ⟨hp6.1.1.1.2, trivial, fun _ hc => (Option.some.inj hc) ▸ hp6.2⟩, Nat.zero_le _⟩

private theorem lift_spqrRecvV1BodyComp_sessOK (ctx : CCtx) {bW : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (stateParts : Expr eOps Γ EPartsT)
    (msgEp : Expr eOps Γ EU64) (msgIdx : Expr eOps Γ EU32) (msgRem : Expr eOps Γ (EB 32))
    {Bprt Bme Bmi Bmr : ℕ}
    (hprt : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE stateParts) ρ ∧
      PrepPartsWF ℓ Pt ((csLiftE stateParts).eval ρ) ∧ exprWork ctx.WD.f (csLiftE stateParts) ρ ≤ Bprt)
    (hme : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgEp) ρ ∧ exprWork ctx.WD.f (csLiftE msgEp) ρ ≤ Bme)
    (hmi : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (csLiftE msgIdx) ρ ∧ exprWork ctx.WD.f (csLiftE msgIdx) ρ ≤ Bmi)
    (hmr : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE msgRem) ρ ∧
      ((csLiftE msgRem).eval ρ).length ≤ bW ∧ exprWork ctx.WD.f (csLiftE msgRem) ρ ≤ Bmr)
    (hqprt : qFree sTbl (csLiftE stateParts) = true) (hqme : qFree sTbl (csLiftE msgEp) = true)
    (hqmi : qFree sTbl (csLiftE msgIdx) = true) (hqmr : qFree sTbl (csLiftE msgRem) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRecvV1BodyComp (emptyE2EIface (withAtomicSmp I))
      stateParts msgEp msgIdx msgRem)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (Bprt + Bme + Bmi + Bmr + 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) := by
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT (.prod EU64 (.prod EU32 (EB 32)))
  let braidOutT : Ty (e2eSig ℓ) := .prod (.opt (.prod EU64 EBV256)) (EB 32)
  let braidResT : Ty (e2eSig ℓ) := .prod .bool (.prod .bool (.opt braidOutT))
  dsimp only [spqrRecvV1BodyComp, spqrBraidRecvC]
  rw [hlcBind, hlcRet, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcRet]
  have hqargs : qFree sTbl (csLiftE (.pair stateParts (.pair msgEp (.pair msgIdx msgRem)))) = true := by
    simp only [liftExpr, qFree, hqprt, hqme, hqmi, hqmr, Bool.and_self]
  refine liftSessReC_bind_sessOK ctx (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      PrepPartsWF ℓ Pt p.1 ∧ p.2.2.2.length ≤ bW)
    (B₁ := Bprt + Bme + Bmi + Bmr)
    (B₂ := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    (liftSessReC_ret_qFree_sessOK ctx hqargs fun ρ hp hρ =>
      ⟨⟨(hprt ρ hp hρ).1, ⟨(hme ρ hp hρ).1, ⟨(hmi ρ hp hρ).1, (hmr ρ hp hρ).1⟩⟩⟩,
        ⟨(hprt ρ hp hρ).2.1, (hmr ρ hp hρ).2.1⟩,
        (Nat.add_le_add (hprt ρ hp hρ).2.2 (Nat.add_le_add (hme ρ hp hρ).2
          (Nat.add_le_add (hmi ρ hp hρ).2 (hmr ρ hp hρ).2.2))).trans (by omega)⟩) ?_ (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx (Qa := fun _ (v1 : Bytes) => v1.length ≤ 2 ^ 20)
    (Be := 0) (Bn := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨trivial, le_rfl, hp1.2.1.1⟩)
    (liftSessReC_ret_qFree_sessOK ctx rfl fun ρ1 _ _ => by
      have hnil := bytesLitNil_ok ctx 32 (by decide) ρ1
      exact ⟨⟨hnil.1, trivial⟩, fun out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
          AtomicPureOp.eval] at hout; cases hout; exact Nat.zero_le _,
        (Nat.add_le_add hnil.2 (Nat.zero_le 0)).trans (by omega)⟩) ?_ (by omega)
  refine liftSessReC_bind_sessOK ctx (R := fun _ (res : (liftTy (Pt := Pt) braidResT).denote) =>
      ∀ bo, res.2.2 = some bo → bo.2.length ≤ 2 ^ 20)
    (B₁ := 873 * bW + w + 2 ^ 34 + 2 ^ 33) (B₂ := 25003 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 20)
    ?_ ?_ (by omega)
  · have ha : ctx.OK (fun ρ2 : Env (liftCtx (Pt := Pt) (EB 32 :: argsT :: Γ)) =>
        (envHd (envTl ρ2)).2.2.2.length ≤ bW ∧ (envHd ρ2).length ≤ 2 ^ 20)
        (ctx.lE (csLiftE (.pair .v0 (.pair (.fst (.snd .v1)) (.snd (.snd (.snd .v1)))) :
          Expr _ (EB 32 :: argsT :: Γ) (.prod (EB 32) (.prod EU64 (EB 32))))))
        (fun _ va => (layEnc sEnc (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrBraidRecv.dom ℓ Pt)
          (noTbl_of_check _ rfl)) va).length ≤ 9500000 + 9 * bW) 0 :=
      liftSessReE_ret_qFree_sessOK ctx rfl fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨v1, _ | ⟨⟨_, mep, _, mrem⟩, _⟩⟩
        refine ⟨⟨trivial, trivial, trivial⟩, ?_, le_rfl⟩
        have hmrem := hp2.1; have hv1 := hp2.2; simp only [envHd, envTl] at hv1 hmrem
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        simp only [liftExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ]
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base,
          List.length_append, List.length_append, aEnc_bytes_length ℓ Pt 32 v1,
          aEnc_bytes_length ℓ Pt 32 mrem, show (sEnc .u64 mep).length = 64 from encode_bv_length mep]
        omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrBraidRecv.cod ℓ Pt)
    have hK0 : K0 ≤ 2000 := by
      dsimp only [K0, AtomicSpqrKemOp.cod, U64, BV256, B, sLayPtK]; norm_num
    have hcapBr : sessOpAnsCap ℓ (.spqr .spqrBraidRecv) = 8388608 := by
      dsimp only [sessOpAnsCap]; norm_num
    change ctx.OK _ (ctx.lE (sessSpqrKemOp .spqrBraidRecv _)) _ (873 * bW + w + 2 ^ 34 + 2 ^ 33)
    exact (liftSessReE_spqrOp_lay_sessOK ctx .spqrBraidRecv (9500000 + 9 * bW) ha).conseq
      (fun _ hp => ⟨hp.1.1.2.2, hp.2⟩)
      (fun _ res _ hres bo hbo => by
        have hlay := hres.2.1; rcases res with ⟨_, _, bo?⟩; dsimp only at hbo; subst hbo
        rcases bo with ⟨_, v1'⟩
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_bool, layEnc_sLayPt_bool, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base (b := .bytes 32), hcapBr] at hlay
        simp only [List.length_append, List.length_singleton, List.length_cons,
          aEnc_bytes_length ℓ Pt 32 v1'] at hlay; dsimp only; omega)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; rw [hcapBr]
          have hm := Nat.mul_le_mul_right 8388608 (by omega : K0 + 2 ≤ 2002)
          have h34 : (2 ^ 34 + 2 ^ 33 : ℕ) = 25769803776 := by norm_num
          omega)
  · refine liftSessReC_caseOpt_qFree_sessOK ctx
      (Qa := fun _ (bo : Option (BitVec 64 × BitVec 256) × Bytes) => bo.2.length ≤ 2 ^ 20)
      (Be := 0) (Bn := 25003 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 20) rfl
      (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨_, _⟩; exact ⟨trivial, le_rfl, hp3.2⟩)
      (ret_none_sessOK ctx) ?_ (by omega)
    let Γ4 : List (Ty (e2eSig ℓ)) := braidOutT :: braidResT :: EB 32 :: argsT :: Γ
    refine liftSessReC_bind_sessOK ctx
      (R := fun _ y => ∀ out, y = some out → SpqrChainJoinable ℓ Pt out.1)
      (B₁ := 25003 * w + 2 ^ 38 + 2 ^ 36) (B₂ := 2 ^ 37 + 2 ^ 20)
      ((lift_spqrRunRecvChainComp_sessOK ctx (Γ := Γ4)
        (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0) (.fst (.snd .v3))
        (.fst (.snd (.snd .v3)))
        (fun ρ4 hp4 _ => by
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
          exact ⟨trivial, hp4.1.1.1.1.1.2.1.2.1, le_rfl⟩)
        (fun ρ4 hp4 _ => by
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
          exact ⟨trivial, hp4.1.1.1.1.1.2.1.2.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩) (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
        (by repeat' (first | exact trivial | constructor)) rfl rfl rfl rfl rfl) <~ (by omega))
      ?_ (by omega)
    refine liftSessReC_caseOpt_v0_none_sessOK ctx
      (fun _ (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)) =>
        SpqrChainJoinable ℓ Pt out.1) (fun _ hp5 => hp5.2)
      (liftSessReC_ret_qFree_sessOK ctx rfl fun ρ6 hp6 _ => by
        rcases ρ6 with _ | ⟨⟨ch', mk?⟩, _ | ⟨r1, _ | ⟨⟨epSec?, v1'⟩, ρTail⟩⟩⟩
        let Γ6 := .prod EChainT (.opt EBV256) :: .opt (.prod EChainT (.opt EBV256)) :: Γ4
        let ρ6' : Env (liftCtx (Pt := Pt) Γ6) := .cons (ch', mk?) (.cons r1 (.cons (epSec?, v1') ρTail))
        have hj := sessPureOp_spqrStateJoin_ok ctx
          (csLiftE (.pair (.some (.snd .v2)) (.pair .none (.some (.fst .v0))) : Expr _ Γ6 EPartsT))
          ρ6' (Ba := 0) ⟨⟨trivial, trivial, trivial⟩, fun _ hvx => by cases hvx; exact hp6.1.1.1.2,
            trivial, fun _ hchx => by cases hchx; exact hp6.2, le_rfl⟩
        exact ⟨⟨hj.1, trivial⟩, fun out hout => by
          simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
            AtomicPureOp.eval] at hout; cases hout; exact List.length_take_le (32 * 11000) _,
          (Nat.add_le_add hj.2.2 (Nat.zero_le 0)).trans (by norm_num)⟩)

private theorem sessPureOp_spqrParsePreamble_ok (ctx : CCtx) {bW : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) {Γ : List (Ty sSig)} (a : Expr aOps Γ (B 32)) (ρ : Env Γ)
    {Ba : ℕ} (ha : exprFitsW w sEnc a ρ ∧ (a.eval ρ).length ≤ bW ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    let e := sessPureOp .spqrParsePreamble a
    exprFitsW w sEnc e ρ ∧ (∀ pre, e.eval ρ = some pre → pre.2.2.2.length ≤ bW) ∧
      exprWork ctx.WD.f e ρ ≤ Ba + 100 * bW + 50000 := by
  intro e
  have hpre : ∀ pre, AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ) = some pre →
      pre.2.2.2.length ≤ bW := by
    intro pre hp; dsimp only [AtomicPureOp.eval] at hp
    rcases hm : CryptoVerification.LibsignalSpqrV1.msgPreamble (a.eval ρ) with _ | p <;> rw [hm] at hp
    · cases hp
    · dsimp only [Option.map] at hp; injection hp with hp'; subst hp'
      exact (List.length_take_le (a.eval ρ).length _).trans ha.2.1
  have hvf : ValFitsW w sEnc (.opt (.prod U8 (.prod U64 (.prod U32 (B 32)))))
      (AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ)) := by
    cases hp : AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ) with
    | none => exact trivial
    | some pre =>
        have hrem := hpre pre hp; rcases pre with ⟨ver, ep, idx, rem⟩
        exact ⟨valFitsW_bv8 ctx ver, valFitsW_bv64 ctx ep, valFitsW_bv32 ctx idx,
          valFitsW_bytes_of_fits hbW 32 rem (hrem.trans (by omega))⟩
  have hio : (atomicPureOps ℓ Pt).ioW .spqrParsePreamble (a.eval ρ) ≤ 2 * (bW / 32) + 15 := by
    have hin : (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) ≤ bW / 32 + 2 := by
      have := ha.2.1; rw [ty_io_bytes]; omega
    have hout : (Ty.opt (.prod U8 (.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ)) ≤ bW / 32 + 12 := by
      cases hp : AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ) with
      | none => rw [ty_io_opt_none]; omega
      | some pre =>
          have hrem := hpre pre hp; rcases pre with ⟨ver, ep, idx, rem⟩; dsimp only at hrem
          rw [ty_io_opt_some, ty_io_prod, ty_io_prod, ty_io_prod, ty_io_u64, ty_io_u32, ty_io_bytes]
          have hu8 : (U8 (ℓ := ℓ) (Pt := Pt)).io ver = 1 := rfl; rw [hu8]; omega
    exact (Nat.add_le_add hin hout).trans (by omega)
  have hd := sessPureOp_fits_ok ctx .spqrParsePreamble a ρ (Bio := 2 * (bW / 32) + 15)
    (bio_fits_of_fits400 hbW (by omega)) ⟨ha.1, ha.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrParsePreamble = 4 := rfl
  exact ⟨hd.1, fun pre hp => by dsimp only [e] at hp; rw [eval_sessPureOp] at hp; exact hpre pre hp,
    hd.2.trans (by rw [hcost]; omega)⟩

private theorem lift_spqrRecvComp_sessOK (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr eOps Γ (.prod (EB 32) (EB 32))) {Be : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (csLiftE e) ρ ∧
      ((csLiftE e).eval ρ).1.length ≤ 3600000 ∧ ((csLiftE e).eval ρ).2.length ≤ bW ∧
      exprWork ctx.WD.f (csLiftE e) ρ ≤ Be)
    (hqe : qFree sTbl (csLiftE e) = true) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRecvComp (emptyE2EIface (withAtomicSmp I)) e)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (Be + 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) := by
  unfold spqrRecvComp
  rw [hlcBind, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet, hlcBind, hlcRet, hlcIte, hlcRet,
    hlcIte, hlcRet, hlcIte, hlcRet, hlcIte, hlcBind, hlcOpt, hlcRet]
  refine liftSessReC_bind_sessOK ctx
    (R := fun _ (p : Bytes × Bytes) => p.1.length ≤ 3600000 ∧ p.2.length ≤ bW)
    (B₁ := Be) (B₂ := 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38)
    (liftSessReC_ret_qFree_sessOK ctx hqe fun ρ hp hρ =>
      ⟨(he ρ hp hρ).1, ⟨(he ρ hp hρ).2.1, (he ρ hp hρ).2.2.1⟩, (he ρ hp hρ).2.2.2⟩) ?_ (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx
    (Qa := fun _ (pre : BitVec 8 × BitVec 64 × BitVec 32 × Bytes) => pre.2.2.2.length ≤ bW)
    (Be := 100 * bW + 50000) (Bn := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨pq0, msg0⟩, ρ0⟩
      have hpp := sessPureOp_spqrParsePreamble_ok ctx hbW
        (csLiftE (.snd .v0 : Expr _ (.prod (EB 32) (EB 32) :: Γ) (EB 32)))
        (.cons (pq0, msg0) ρ0) (Ba := 0) ⟨trivial, hp1.2.2, le_rfl⟩
      exact ⟨hpp.1, hpp.2.2.trans (by omega), hpp.2.1⟩) (ret_none_sessOK ctx) ?_ (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx (Qa := fun _ parts => StatePartsWF ℓ Pt parts)
    (Be := 2 ^ 30) (Bn := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨pre0, _ | ⟨⟨pq0, msg0⟩, ρ0⟩⟩
      have hsp := sessPureOp_spqrStateSplit_ok ctx
        (csLiftE (.fst .v1 : Expr _ (spqrPreambleT :: .prod (EB 32) (EB 32) :: Γ) (EB 32)))
        (.cons pre0 (.cons (pq0, msg0) ρ0)) (Ba := 0) ⟨trivial, hp2.1.1.2.1, le_rfl⟩
      exact ⟨hsp.1, hsp.2.2, hsp.2.1⟩) (ret_none_sessOK ctx) ?_ (by omega)
  let Γ3 : List (Ty (e2eSig ℓ)) := EPartsT :: spqrPreambleT :: .prod (EB 32) (EB 32) :: Γ
  refine liftSessReC_bind_sessOK ctx (R := fun _ _ => True)
    (B₁ := 2000000) (B₂ := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 33)
    (liftSessReC_ret_qFree_sessOK ctx rfl fun ρ3 _ _ => by
      have hl0 := sessPureScalar_ok ctx (.u8Lit 0#8) .unit ρ3 (Ba := 0) ⟨trivial, le_rfl⟩
        (valFitsW_bv8 ctx _)
      have hl1 : ∀ v1 : (B (ℓ := ℓ) (Pt := Pt) 32).denote,
          let ρv : Env (liftCtx (Pt := Pt) (EB 32 :: Γ3)) := .cons v1 ρ3
          exprFitsW w sEnc (sessPureOp (.u8Lit 1#8) .unit) ρv ∧
            exprWork ctx.WD.f (sessPureOp (.u8Lit 1#8) .unit) ρv ≤ 250000 := fun v1 =>
        sessPureScalar_ok ctx (.u8Lit 1#8) .unit (Γ := liftCtx (Pt := Pt) (EB 32 :: Γ3))
          (.cons v1 ρ3) (Ba := 0) ⟨trivial, le_rfl⟩ (valFitsW_bv8 ctx _)
      let cvE : Expr eOps Γ3 EU8 :=
        .caseOpt (.fst .v0) (e2ePureOp (.u8Lit 0#8) .unit) (e2ePureOp (.u8Lit 1#8) .unit)
      have hcvFit := exprFitsW_caseOpt (w := w) (enc := sEnc)
        (e := csLiftE (.fst .v0 : Expr _ Γ3 (.opt (EB 32)))) (ρ := ρ3) trivial
        (fun _ => hl0.1) (fun v1 _ => (hl1 v1).1)
      have hwCv : exprWork ctx.WD.f (csLiftE cvE) ρ3 ≤ 250000 :=
        (exprWork_caseOpt_le (wf := ctx.WD.f) (e := csLiftE (.fst .v0 : Expr _ Γ3 (.opt (EB 32))))
          (ρ := ρ3) (Nat.zero_le 0) (fun _ => hl0.2) (fun v1 _ => (hl1 v1).2)).trans (by norm_num)
      let ρ3a : Env (liftCtx (Pt := Pt) (EU8 :: Γ3)) := .cons ((csLiftE cvE).eval ρ3) ρ3
      have hl0a := sessPureScalar_ok ctx (.u8Lit 0#8) .unit ρ3a (Ba := 0) ⟨trivial, le_rfl⟩
        (valFitsW_bv8 ctx _)
      have heq0 := sessPureScalar_ok ctx .u8Eq
        (.pair (csLiftE (.v0 : Expr _ (EU8 :: Γ3) EU8)) (sessPureOp (.u8Lit 0#8) .unit)) ρ3a
        (Ba := 250000) ⟨⟨trivial, hl0a.1⟩, (Nat.add_le_add (Nat.zero_le 0) hl0a.2).trans (by norm_num)⟩
        trivial
      have hvnOk : ∀ vn, let ρvn : Env (liftCtx (Pt := Pt) (EVnT :: EU8 :: Γ3)) := .cons vn ρ3a
          let e := sessPureOp .u8OfNat (sessPureOp .u32ToNat
            (csLiftE (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)))
          exprFitsW w sEnc e ρvn ∧ exprWork ctx.WD.f e ρvn ≤ 500000 := fun vn => by
        let ρvn : Env (liftCtx (Pt := Pt) (EVnT :: EU8 :: Γ3)) := .cons vn ρ3a
        have hu32 := sessPureU32ToNat_ok ctx
          (csLiftE (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)) ρvn (Ba := 0)
          ⟨trivial, le_rfl⟩
        exact sessPureScalar_ok ctx .u8OfNat _ ρvn (Ba := 250000) hu32 (valFitsW_bv8 ctx _) (by
          let bv := (csLiftE (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)).eval ρvn
          change (bits bv.toNat / 256 + 1) + (U8 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
          have := bits_le_64_of_lt (lt_trans (BitVec.isLt bv) (by norm_num : 2 ^ 32 < 2 ^ 64))
          have hu8io : ∀ x, (U8 (ℓ := ℓ) (Pt := Pt)).io x = 1 := fun _ => rfl
          rw [hu8io]; omega)
      have hwOpt2 : exprWork ctx.WD.f (csLiftE (.caseOpt (.fst (.snd .v1))
          (.pair .v0 (e2ePureOp .u8Eq (.pair .v0 (e2ePureOp (.u8Lit 0#8) .unit))))
          (.pair (e2ePureOp .u8OfNat (e2ePureOp .u32ToNat (.fst (.snd (.snd .v0))))) (.bool true)) :
            Expr eOps (EU8 :: Γ3) (.prod EU8 .bool))) ρ3a ≤ 750000 :=
        (exprWork_caseOpt_le (e := csLiftE (.fst (.snd .v1) : Expr _ (EU8 :: Γ3) (.opt EVnT)))
          (wf := ctx.WD.f) (ρ := ρ3a) (B := 500000) (Nat.zero_le 0)
          (fun _ => by
            dsimp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, liftVar]
            exact (Nat.zero_add _).le.trans (heq0.2.trans (by norm_num)))
          (fun vn _ => by
            dsimp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, liftVar]
            exact (Nat.add_zero _).le.trans (hvnOk vn).2)).trans (by norm_num)
      exact ⟨⟨hcvFit, trivial, exprFitsW_caseOpt (w := w) (enc := sEnc)
          (e := csLiftE (.fst (.snd .v1) : Expr _ (EU8 :: Γ3) (.opt EVnT))) (ρ := ρ3a) trivial
          (fun _ => ⟨trivial, heq0.1⟩) (fun vn _ => ⟨(hvnOk vn).1, trivial⟩)⟩, trivial,
        (Nat.add_le_add hwCv (Nat.add_le_add (Nat.zero_le 0) hwOpt2)).trans (by norm_num)⟩)
    ?_ (by omega)
  let hdrT' : Ty (e2eSig ℓ) := .prod EU8 (.prod EU8 .bool)
  let Γ4 : List (Ty (e2eSig ℓ)) := hdrT' :: Γ3
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 250000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 32) rfl
    (fun ρ4 _ _ => sessPureScalar_ok ctx .u8Lt
      (csLiftE (.pair (.fst .v2) (.fst (.snd .v0)) : Expr _ Γ4 (.prod EU8 EU8))) ρ4 (Ba := 0)
      ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial) (ret_none_sessOK ctx) ?_ (by omega)
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 250000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 31) rfl
    (fun ρ4 _ _ => by
      have hc := sessPureScalar_ok ctx .u8Eq
        (csLiftE (.pair (.fst .v2) (.fst .v0) : Expr _ Γ4 (.prod EU8 EU8))) ρ4 (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨⟨hc.1, trivial⟩, (Nat.add_le_add hc.2 (Nat.zero_le 0)).trans (by norm_num)⟩)
    (ret_none_sessOK ctx) ?_ (by omega)
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 500000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 30) rfl
    (fun ρ4 _ _ => by
      have hl0 := sessPureScalar_ok ctx (.u8Lit 0#8) .unit ρ4 (Ba := 0) ⟨trivial, le_rfl⟩
        (valFitsW_bv8 ctx _)
      exact sessPureScalar_ok ctx .u8Eq
        (.pair (csLiftE (.fst .v0 : Expr _ Γ4 EU8)) (sessPureOp (.u8Lit 0#8) .unit)) ρ4 (Ba := 250000)
        ⟨⟨trivial, hl0.1⟩, (Nat.zero_add _).le.trans hl0.2⟩ trivial)
    (liftSessReC_ret_qFree_sessOK ctx rfl fun ρ4 _ _ => by
      have hnil := bytesLitNil_ok ctx 32 (by decide) ρ4
      exact ⟨⟨hnil.1, trivial⟩, fun out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
          AtomicPureOp.eval] at hout; cases hout; exact Nat.zero_le _,
        (Nat.add_le_add hnil.2 (Nat.zero_le 0)).trans (by omega)⟩) ?_ (by omega)
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 250000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 29) rfl
    (fun ρ4 _ _ => sessPureScalar_ok ctx .u8Lt
      (csLiftE (.pair (.fst .v0) (.fst .v2) : Expr _ Γ4 (.prod EU8 EU8))) ρ4 (Ba := 0)
      ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial)
    ((lift_spqrRecvGreaterComp_sessOK ctx (Γ := Γ4) .v1 (.fst (.snd (.snd .v2)))
      (fun ρ4 hp4 _ => by
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩
        simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
        exact ⟨trivial, hp4.1.1.1.1.1.2, le_rfl⟩)
      (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
      (by repeat' (first | exact trivial | constructor)) rfl rfl) <~ (by omega)) ?_ (by omega)
  refine liftSessReC_bind_sessOK ctx
    (R := fun _ y => ∀ parts', y = some parts' → PrepPartsWF ℓ Pt parts')
    (B₁ := 2 * w + 2 ^ 37) (B₂ := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    ((lift_spqrRecvPrepStateComp_sessOK ctx (Γ := Γ4) .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0))
      (Bprt := 0) (Bmv := 0) (Bcv := 0) (Bsn := 0)
      (fun ρ4 hp4 _ => by
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩
        simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
        exact ⟨trivial, hp4.1.1.1.1.1.2, le_rfl⟩)
      (fun _ _ _ => ⟨trivial, le_rfl⟩) (fun _ _ _ => ⟨trivial, le_rfl⟩)
      (fun _ _ _ => ⟨trivial, le_rfl⟩) rfl rfl rfl rfl) <~ (by omega))
    (liftSessReC_caseOpt_qFree_sessOK ctx (Qa := fun _ parts' => PrepPartsWF ℓ Pt parts')
      (Be := 0) (Bn := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
      (fun ρ5 hp5 _ => by
        rcases ρ5 with _ | ⟨_, _⟩
        exact ⟨trivial, le_rfl, fun p' hp' => by
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hp'
          exact hp5.2 p' hp'⟩) (ret_none_sessOK ctx)
      ((lift_spqrRecvV1BodyComp_sessOK ctx (bW := bW) (Γ := EPartsT :: .opt EPartsT :: Γ4)
        .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))
        (Bprt := 0) (Bme := 0) (Bmi := 0) (Bmr := 0)
        (fun ρ6 hp6 _ => by
          rcases ρ6 with _ | ⟨_, _⟩
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp6.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩) (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun ρ6 hp6 _ => by
          rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
          simp only [liftExpr, Expr.v4, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨trivial, hp6.1.1.1.1.1.1.1.1.1.1.2, le_rfl⟩)
        rfl rfl rfl rfl) <~ (by omega)) (by omega)) (by omega)

private theorem spqrRecvAtomicC_sessOK (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (inpE : Expr aOps Γ (.prod (B 32) (B 32))) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ p => p.1.length ≤ 3600000 ∧ p.2.length ≤ bW) Be) :
    ctx.OK P (ctx.lC (spqrRecvAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
      (Be + 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) :=
  (lift_wk1Comp_bind_sessOK ctx he
    (lift_spqrRecvComp_sessOK ctx hbW (Γ := [.prod (EB 32) (EB 32)])
      (P := fun ρ0 => (envHd ρ0).1.length ≤ 3600000 ∧ (envHd ρ0).2.length ≤ bW) .v0 (Be := 0)
      (fun ρ0 hp0 _ => by rcases ρ0 with _ | ⟨_, _⟩; exact ⟨trivial, hp0.1, hp0.2, le_rfl⟩) rfl)
    (fun _ hy out hout => let h1 := hy out hout; ⟨h1, sat_pqShp_of_len_le h1⟩)) <~ (by omega)

private theorem sessPureOp_signalMsgParse_ok (ctx : CCtx) {bW : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) {Γ : List (Ty sSig)} (a : Expr aOps Γ (B 32)) (ρ : Env Γ)
    {Ba : ℕ} (ha : exprFitsW w sEnc a ρ ∧ (a.eval ρ).length ≤ bW ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    let e := sessPureOp .signalMsgParse a
    exprFitsW w sEnc e ρ ∧
      (∀ sp, e.eval ρ = some sp → sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
        (∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW)) ∧
      exprWork ctx.WD.f e ρ ≤ Ba + 200 * bW + 52000000 := by
  intro e
  have hsp : ∀ sp, AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) = some sp →
      sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
        ∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW := by
    intro sp hp; dsimp only [AtomicPureOp.eval] at hp
    rcases hm : CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec (a.eval ρ) with _ | m <;>
      rw [hm] at hp
    · cases hp
    · dsimp only at hp; injection hp with hp'; subst hp'
      refine ⟨(List.length_take_le _ _).trans ha.2.1, (List.length_take_le _ _).trans ha.2.1, ?_⟩
      intro addr haddr; rcases had : m.addresses with _ | ad <;> rw [had] at haddr
      · cases haddr
      · dsimp only [Option.map] at haddr; injection haddr with haddr'; subst haddr'
        exact (List.length_take_le _ _).trans ha.2.1
  have hvf : ValFitsW w sEnc (.opt signalParsedT)
      (AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ)) := by
    cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) with
    | none => exact trivial
    | some sp =>
        obtain ⟨hct, hpq, had⟩ := hsp sp hp; rcases sp with ⟨⟨ver, rk, ctr, pctr⟩, ct, pqm, ad?⟩
        refine ⟨⟨valFitsW_bv8 ctx ver,
          lt_of_le_of_lt (by change (BitCodec.encode rk).length ≤ 256; rw [pk_len])
            (ctx.fits64 (by norm_num)),
          valFitsW_bv32 ctx ctr, valFitsW_bv32 ctx pctr⟩,
          valFitsW_bytes_of_fits hbW 32 ct (hct.trans (by omega)),
          valFitsW_bytes_of_fits hbW 32 pqm (hpq.trans (by omega)), ?_⟩
        cases had' : ad? with
        | none => exact trivial
        | some av => exact valFitsW_bytes_of_fits hbW 32 av ((had av had').trans (by omega))
  have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse (a.eval ρ) ≤ 4 * (bW / 32) + 35 := by
    have hin : (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) ≤ bW / 32 + 2 := by
      have := ha.2.1; rw [ty_io_bytes]; omega
    have hout : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ)) ≤ 3 * (bW / 32) + 30 := by
      cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) with
      | none => rw [ty_io_opt_none]; omega
      | some sp =>
          obtain ⟨hct, hpq, had⟩ := hsp sp hp; rcases sp with ⟨⟨ver, rk, ctr, pctr⟩, ct, pqm, ad?⟩
          dsimp only at hct hpq had
          have hadIo : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io ad? ≤ bW / 32 + 3 := by
            cases had' : ad? with
            | none => rw [ty_io_opt_none]; omega
            | some av => have := had av had'; rw [ty_io_opt_some, ty_io_bytes]; omega
          have hu8 : (U8 (ℓ := ℓ) (Pt := Pt)).io ver = 1 := rfl
          have hpk : (PK (ℓ := ℓ) (Pt := Pt)).io rk = 2 := rfl
          change (Ty.opt (.prod (.prod U8 (.prod PK (.prod U32 U32)))
            (.prod (B 32) (.prod (B 32) (.opt (B 32)))))).io _ ≤ 3 * (bW / 32) + 30
          rw [ty_io_opt_some, ty_io_prod, ty_io_prod, ty_io_prod, ty_io_prod, ty_io_prod,
            ty_io_prod, hu8, hpk, ty_io_u32, ty_io_u32, ty_io_bytes, ty_io_bytes]; omega
    exact (Nat.add_le_add hin hout).trans (by omega)
  have hd := sessPureOp_fits_ok ctx .signalMsgParse a ρ (Bio := 4 * (bW / 32) + 35)
    (bio_fits_of_fits400 hbW (by omega)) ⟨ha.1, ha.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 := rfl
  exact ⟨hd.1, fun sp hp => by dsimp only [e] at hp; rw [eval_sessPureOp] at hp; exact hsp sp hp,
    hd.2.trans (by rw [hcost]; have := ctx.hℓ; omega)⟩

private theorem addrCheckE_ok (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (idA idB : IdentityKey) {Γ : List (Ty sSig)} (qBE : Expr aOps Γ .bool)
    (addrs : Expr aOps Γ (.opt (B 32))) (ρ : Env Γ) {Bq Ba : ℕ}
    (hq : exprFitsW w sEnc qBE ρ ∧ exprWork ctx.WD.f qBE ρ ≤ Bq)
    (had : exprFitsW w sEnc addrs ρ ∧ (∀ addr, addrs.eval ρ = some addr → addr.length ≤ bW) ∧
      exprWork ctx.WD.f addrs ρ ≤ Ba) :
    exprFitsW w sEnc (addrCheckE idA idB qBE addrs) ρ ∧
      exprWork ctx.WD.f (addrCheckE idA idB qBE addrs) ρ ≤ Bq + Ba + 50 * bW + 750000 := by
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hab := optBytesLitE_le36_ok ctx (paramsV1 C K_ml idA idB).addrAB
    (serializedPartyAddresses_len_le_36 .A .B) ρ
  have hba := optBytesLitE_le36_ok ctx (paramsV1 C K_ml idA idB).addrBA
    (serializedPartyAddresses_len_le_36 .B .A) ρ
  let expE : Expr aOps Γ (.opt (B 32)) :=
    .ite qBE (optBytesLitE (paramsV1 C K_ml idA idB).addrAB)
      (optBytesLitE (paramsV1 C K_ml idA idB).addrBA)
  have hexpLen : ∀ bs, expE.eval ρ = some bs → bs.length ≤ 36 :=
    expr_ite_eval_cases (t := .opt (B (ℓ := ℓ) (Pt := Pt) 32)) qBE _ _ ρ
      (fun v : Option Bytes => ∀ bs, v = some bs → bs.length ≤ 36)
      (fun _ => hab.2.1) (fun _ => hba.2.1)
  have hexpWork : exprWork ctx.WD.f expE ρ ≤ Bq + 250000 := exprWork_ite_le hq.2 hab.2.2 hba.2.2
  let ρ1 : Env (.prod (.opt (B 32)) (.opt (B 32)) :: Γ) := .cons (addrs.eval ρ, expE.eval ρ) ρ
  have hbeq : ∀ ad ex, addrs.eval ρ = some ad → expE.eval ρ = some ex →
      let e : Expr _ (B 32 :: B 32 :: .prod (.opt (B 32)) (.opt (B 32)) :: Γ) .bool :=
        sOpPure (.bytesEq 32 32) (.pair .v1 .v0)
      exprFitsW w sEnc e (.cons ex (.cons ad ρ1)) ∧
        exprWork ctx.WD.f e (.cons ex (.cons ad ρ1)) ≤ 50 * bW + 500000 := fun ad ex hadEq hexEq => by
    have hadL := had.2.1 ad hadEq; have hexL := hexpLen ex hexEq
    have hcost : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := rfl
    have h := sessPureOp_fits_ok ctx (.bytesEq 32 32) (.pair .v1 .v0) (.cons ex (.cons ad ρ1))
      (Ba := 0) (Bio := bW / 32 + 10) (bio_fits_of_fits400 hbW (by omega))
      ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      (by change (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)).io (ad, ex) + Ty.bool.io _ ≤ _
          rw [ty_io_prod, ty_io_bytes, ty_io_bytes]; simp only [Ty.io, hp32]; omega)
    exact ⟨h.1, h.2.trans (by rw [hcost]; omega)⟩
  dsimp only [addrCheckE, eLet]
  exact ⟨⟨⟨had.1, exprFitsW_ite hq.1 (fun _ => hab.1) (fun _ => hba.1)⟩,
    exprFitsW_caseOpt trivial (fun _ => trivial) fun ad hadEq =>
      exprFitsW_caseOpt trivial (fun _ => trivial) fun ex hexEq => (hbeq ad ex hadEq hexEq).1⟩,
    (Nat.add_le_add (Nat.add_le_add had.2.2 hexpWork)
      (exprWork_caseOpt_le (wf := ctx.WD.f) (e := .fst .v0) (ρ := ρ1) (B := 50 * bW + 500000)
        (Nat.zero_le 0) (fun _ => Nat.zero_le _) fun ad hadEq =>
        (exprWork_caseOpt_le (wf := ctx.WD.f) (e := .snd .v1) (ρ := .cons ad ρ1)
          (B := 50 * bW + 500000) (Nat.zero_le 0) (fun _ => Nat.zero_le _) fun ex hexEq =>
          (hbeq ad ex hadEq hexEq).2).trans (Nat.zero_add _).le)).trans (by omega)⟩

private theorem qFree_addrCheckE (idA idB : IdentityKey) {Γ : List (Ty sSig)}
    (qBE : Expr aOps Γ .bool) (addrs : Expr aOps Γ (.opt (B 32)))
    (hq : qFree sTbl qBE = true) (ha : qFree sTbl addrs = true) :
    qFree sTbl (addrCheckE idA idB qBE addrs).not = true := by
  have hopt : ∀ o : Option Bytes, qFree sTbl (optBytesLitE (Γ := Γ) o) = true := fun o => by
    cases o <;> rfl
  dsimp only [addrCheckE, eLet, qFree]; rw [ha, hq, hopt, hopt]; rfl

private theorem parseBodyE_lct_ok (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty sSig)} (rv : Bytes × Option (BitVec 256))
    (rOpt : Option (Bytes × Option (BitVec 256))) (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote)
    (qb : Bool) (pq0 w0 : Bytes) (ρ0 : Env Γ) (hw0Len : w0.length ≤ bW) (hw9 : 9 ≤ w0.length) :
    let Γb : List (Ty sSig) := (.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
      signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ
    let wE : Expr aOps Γb (B 32) := .snd (.snd .v3)
    let n8E : Expr aOps Γb .nat := .sub (sOpPure (.bytesLen 32) wE) (.nat 8)
    let ctrNE : Expr aOps Γb .nat := .add (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) (.nat 1)
    let lctPartE : Expr aOps Γb (lctT (ℓ := ℓ) (Pt := Pt)) :=
      .pair ctrNE (.pair (.pair (sOpPure (.bytesTake 32) (.pair n8E wE)) (sOpPure .bytesToU64Le
        (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))))) (effSaltE (.snd .v0)))
    let ρ4' : Env Γb := .cons rv (.cons rOpt (.cons sp (.cons (qb, (pq0, w0)) ρ0)))
    exprFitsW w sEnc lctPartE ρ4' ∧ (lctPartE.eval ρ4').1 ≤ 2 ^ 32 ∧
      (lctPartE.eval ρ4').2.1.1.length + 8 ≤ w0.length ∧
      exprWork ctx.WD.f lctPartE ρ4' ≤ 360 * bW + 2000000 := by
  intro Γb wE n8E ctrNE lctPartE ρ4'
  have hctr := ctrAdd1_ok ctx (.fst (.snd (.snd (.fst .v2)))) ρ4' ⟨trivial, le_rfl⟩
  have hbl := bytesLen32_ok ctx hbW wE ρ4' trivial hw0Len rfl
  have hn8Fit : exprFitsW w sEnc n8E ρ4' := ⟨hbl.1, ctx.fits64 (by norm_num)⟩
  have hwBl : exprWork ctx.WD.f n8E ρ4' ≤ 50 * bW + 50000 :=
    (Nat.add_le_add_right hbl.2 0).trans (by omega)
  have hn8Ev : n8E.eval ρ4' = w0.length - 8 := by
    change (sessPureOp (.bytesLen 32) wE).eval ρ4' - 8 = _; rw [eval_sessPureOp]; rfl
  let k8 := n8E.eval ρ4'
  have hk8Le : k8 ≤ bW := by dsimp only [k8]; rw [hn8Ev]; exact (Nat.sub_le _ 8).trans hw0Len
  have htyNat : ∀ m : ℕ, (Ty.nat : Ty sSig).io m = bits m / 256 + 1 := fun _ => rfl
  have htake := sessPureOp_fits_ok ctx (.bytesTake 32) (.pair n8E wE) ρ4'
    (Bio := 2 * (bW / 32) + 10) (bio_fits_of_fits400 hbW (by omega))
    ⟨⟨hn8Fit, trivial⟩, Nat.add_le_add_right hwBl 0⟩
    (valFitsW_bytes_of_fits hbW 32 _ ((List.length_take_le' _ w0).trans (hw0Len.trans (by omega))))
    (by have : (w0.take k8).length ≤ bW := (List.length_take_le' k8 w0).trans hw0Len
        change (Ty.prod .nat (B (ℓ := ℓ) (Pt := Pt) 32)).io (k8, w0) +
          (B (ℓ := ℓ) (Pt := Pt) 32).io (w0.take k8) ≤ _
        rw [ty_io_prod, htyNat, ty_io_bytes, ty_io_bytes, bits_div256_zero_of_fits ctx hbW hk8Le]
        omega)
  have hcostTk : (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 := rfl
  have hwTake : exprWork ctx.WD.f (sOpPure (.bytesTake 32) (.pair n8E wE)) ρ4' ≤ 150 * bW + 200000 :=
    htake.2.trans (by rw [hcostTk]; omega)
  have hdrop := sessPureOp_fits_ok ctx (.bytesDrop 32) (.pair n8E wE) ρ4'
    (Bio := 2 * (bW / 32) + 10) (bio_fits_of_fits400 hbW (by omega))
    ⟨⟨hn8Fit, trivial⟩, Nat.add_le_add_right hwBl 0⟩
    (valFitsW_bytes_of_fits hbW 32 _ ((by simp only [List.length_drop]; exact Nat.sub_le _ _ :
      (w0.drop k8).length ≤ w0.length).trans (hw0Len.trans (by omega))))
    (by have : (w0.drop k8).length ≤ bW := by simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hw0Len
        change (Ty.prod .nat (B (ℓ := ℓ) (Pt := Pt) 32)).io (k8, w0) +
          (B (ℓ := ℓ) (Pt := Pt) 32).io (w0.drop k8) ≤ _
        rw [ty_io_prod, htyNat, ty_io_bytes, ty_io_bytes, bits_div256_zero_of_fits ctx hbW hk8Le]
        omega)
  have hcostDr : (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 := rfl
  have hwDrop : exprWork ctx.WD.f (sOpPure (.bytesDrop 32) (.pair n8E wE)) ρ4' ≤ 150 * bW + 200000 :=
    hdrop.2.trans (by rw [hcostDr]; omega)
  let drBs := (sOpPure (.bytesDrop 32) (.pair n8E wE)).eval ρ4'
  have hdrLen : drBs.length ≤ bW := by
    have : drBs = w0.drop k8 := by
      change (sessPureOp (.bytesDrop 32) (.pair n8E wE)).eval ρ4' = _; rw [eval_sessPureOp]; rfl
    rw [this]; simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hw0Len
  have htk8 := sessPureOp_fits_ok ctx (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE)) ρ4'
    (Bio := bW / 32 + 10) (bio_fits_of_fits400 hbW (by omega)) ⟨hdrop.1, hwDrop⟩
    (valFitsW_bytes_of_le ctx 8 _ ((List.length_take_le 8 _).trans (by norm_num)))
    (by have : (drBs.take 8).length ≤ 8 := List.length_take_le 8 _
        change (B (ℓ := ℓ) (Pt := Pt) 32).io drBs + (B (ℓ := ℓ) (Pt := Pt) 8).io (drBs.take 8) ≤ _
        rw [ty_io_bytes, ty_io_bytes]; omega)
  have hcostTk8 : (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 := rfl
  have hwTk8 : exprWork ctx.WD.f (sOpPure (.bytesTakeK 32 8)
      (sOpPure (.bytesDrop 32) (.pair n8E wE))) ρ4' ≤ 200 * bW + 300000 :=
    htk8.2.trans (by rw [hcostTk8]; omega)
  let tk8Bs := (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))).eval ρ4'
  have htk8Len : tk8Bs.length ≤ 8 := by
    have : tk8Bs = drBs.take 8 := by
      change (sessPureOp (.bytesTakeK 32 8) _).eval ρ4' = _; rw [eval_sessPureOp]; rfl
    rw [this]; exact List.length_take_le 8 _
  have hu64 := sessPureScalar_ok ctx .bytesToU64Le _ ρ4' (Ba := 200 * bW + 300000) ⟨htk8.1, hwTk8⟩
    (valFitsW_bv64 ctx _)
    (by change (B (ℓ := ℓ) (Pt := Pt) 8).io tk8Bs + (U64 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
        rw [ty_io_bytes, ty_io_u64]; omega)
  have hsalt := effSaltE_ok ctx (.snd .v0) ρ4' (Bs := 0) ⟨trivial, le_rfl⟩
  have hlct211 : (lctPartE.eval ρ4').2.1.1 = w0.take (w0.length - 8) := by
    change (sessPureOp (.bytesTake 32) (.pair n8E wE)).eval ρ4' = _
    rw [eval_sessPureOp]; change w0.take (n8E.eval ρ4') = _; rw [hn8Ev]
  refine ⟨⟨hctr.1, ⟨htake.1, hu64.1⟩, hsalt.1⟩, ?_, ?_, ?_⟩
  · change ctrNE.eval ρ4' ≤ 2 ^ 32; rw [hctr.2.1]; exact Nat.succ_le_of_lt sp.1.2.2.1.isLt
  · rw [hlct211, List.length_take, Nat.min_eq_left (Nat.sub_le _ 8)]; omega
  · exact (Nat.add_le_add hctr.2.2 (Nat.add_le_add (Nat.add_le_add hwTake hu64.2) hsalt.2)).trans
      (by omega)

private theorem parseBodyE_some_sessOK (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty sSig)} (Pw : Env Γ → Bytes → Prop) :
    ctx.OK (fun ρ4 : Env ((.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
        signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ) =>
      let rv := envHd ρ4
      let inp0 := envHd (envTl (envTl (envTl ρ4)))
      let ρ0 := envTl (envTl (envTl (envTl ρ4)))
      (rv.1.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) rv.1) ∧
      inp0.2.2.length ≤ bW ∧ 9 ≤ inp0.2.2.length ∧ Pw ρ0 inp0.2.2)
      (ctx.lE (.some (parseBodyE Bc)))
      (fun ρ4 y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.1 ≤ Bc ∧
        SatE (.opt PtT) (1, 768) out.2.2.2.1 ∧ out.2.2.2.2.1 ≤ 2 ^ 32 ∧
        (∃ w0, Pw (envTl (envTl (envTl (envTl ρ4)))) w0 ∧
          out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (370 * bW + w + 2 ^ 23) := by
  let Γb : List (Ty sSig) := (.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
    signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ
  have hBcFit := ctx.fits64 hBc
  let wE : Expr aOps Γb (B 32) := .snd (.snd .v3)
  let n8E : Expr aOps Γb .nat := .sub (sOpPure (.bytesLen 32) wE) (.nat 8)
  let ctrNE : Expr aOps Γb .nat := .add (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) (.nat 1)
  let lctPartE : Expr aOps Γb (lctT (ℓ := ℓ) (Pt := Pt)) :=
    .pair ctrNE (.pair (.pair (sOpPure (.bytesTake 32) (.pair n8E wE)) (sOpPure .bytesToU64Le
      (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))))) (effSaltE (.snd .v0)))
  refine (liftSessReE_some_sessOK (liftSessReE_pair_sessOK
    (Qa := fun _ (b : Bytes) => b.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) b)
    (Ba := 0) (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ4 hp4 _ => by
      rcases ρ4 with _ | ⟨_, _⟩; exact ⟨trivial, hp4.1, le_rfl⟩)
    (liftSessReE_pair_sessOK (Qa := fun _ (c : ℕ) => c ≤ Bc) (Ba := 500000)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ4 _ _ => by
        have hc := ctrAdd1_ok ctx (.fst (.snd (.snd (.fst .v2)))) ρ4 ⟨trivial, le_rfl⟩
        exact ⟨exprFitsW_ite ⟨hc.1, hBcFit⟩ (fun _ => hc.1) (fun _ => hBcFit),
          expr_ite_eval_cases (.lt ctrNE (.nat Bc)) ctrNE (.nat Bc) ρ4 (fun v => v ≤ Bc)
            (fun hlt => Nat.le_of_lt (of_decide_eq_true hlt)) (fun _ => le_rfl),
          (exprWork_ite_le (B := 250000) (b := .nat Bc)
            (by change exprWork ctx.WD.f ctrNE ρ4 + 0 ≤ 250000; exact hc.2.2) hc.2.2
            (Nat.zero_le 250000)).trans (by norm_num)⟩)
      (liftSessReE_pair_sessOK (Qa := fun _ _ => True) (Ba := 0)
        (liftSessReE_ret_qFree_sessOK ctx rfl fun _ _ _ => by exact ⟨trivial, trivial, le_rfl⟩)
        (liftSessReE_pair_sessOK (Qa := fun _ pt? => SatE (.opt PtT) (1, 768) pt?) (Ba := w + 800000)
          ((liftSessReE_ptDec_sessOK ctx (Ba := 0) (liftSessReE_ret_qFree_sessOK ctx
            (e := (.fst (.snd (.fst .v2)) : Expr aOps Γb PK)) rfl fun _ _ _ =>
              ⟨trivial, sat_pk _, le_rfl⟩)) <~ (by omega))
          (Qb := fun ρ4 (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
            lct.1 ≤ 2 ^ 32 ∧ ∃ w0, Pw (envTl (envTl (envTl (envTl ρ4)))) w0 ∧
              lct.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW)
          (Bb := 360 * bW + 2000000)
          (liftSessReE_ret_qFree_sessOK ctx (e := lctPartE) rfl fun ρ4 hp4 _ => by
            dsimp only [Γb] at ρ4; rcases ρ4 with _ | ⟨rv, _ | ⟨rOpt, _ | ⟨sp, _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩⟩⟩⟩
            have hlct := parseBodyE_lct_ok ctx hbW rv rOpt sp qb pq0 w0 ρ0 hp4.2.1 hp4.2.2.1
            exact ⟨hlct.1, ⟨hlct.2.1, w0, hp4.2.2.2, hlct.2.2.1, hp4.2.1⟩, hlct.2.2.2⟩)))))).conseq
    (fun _ h => h) (fun _ _ _ hy out hout => by
      obtain ⟨_, rfl, h1, h2, _, h4, h5, h6⟩ := hy; injection hout with hout'; subst hout'
      exact ⟨h1.1, h1.2, h2, h4, h5, h6⟩) (by omega)

private theorem parseRecvRawAtomicC_pw_impl (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (idA idB : IdentityKey) (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {Pw : Env Γ → Bytes → Prop} (inpE : Expr aOps Γ (.prod .bool (.prod (B 32) (B 32)))) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE)
      (fun ρ p => p.2.1.length ≤ 3600000 ∧ p.2.2.length ≤ bW ∧ Pw ρ p.2.2) Be) :
    ctx.OK P (ctx.lC (parseRecvRawAtomicC (withAtomicSmp I) idA idB Bc inpE))
      (fun ρ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.1 ≤ Bc ∧
        SatE (.opt PtT) (1, 768) out.2.2.2.1 ∧ out.2.2.2.2.1 ≤ 2 ^ 32 ∧
        (∃ w0, Pw ρ w0 ∧ out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (Be + 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) := by
  dsimp only [parseRecvRawAtomicC, CryptoSOKCtx.lC]; rw [liftSessReC_bind]
  refine (SessOK.bind (Bk := 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) he ?_) <~ (by omega)
  let t0 : Ty sSig := .prod .bool (.prod (B 32) (B 32))
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 50 * bW + 50000)
    (Bt := 1600 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 26 + 2 ^ 25) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩
      have hbl := bytesLen32_ok ctx hbW (.snd (.snd .v0)) (.cons (qb, (pq0, w0)) ρ0) trivial
        hp1.2.2.1 rfl
      exact ⟨⟨hbl.1, ctx.fits64 (by norm_num)⟩, (Nat.add_le_add hbl.2 (Nat.zero_le 0)).trans (by omega)⟩)
    (ret_none_sessOK ctx)
    (SessOK.conseq (P := fun ρ1 : Env (t0 :: Γ) => (envHd ρ1).2.1.length ≤ 3600000 ∧
        (envHd ρ1).2.2.length ≤ bW ∧ 9 ≤ (envHd ρ1).2.2.length ∧ Pw (envTl ρ1) (envHd ρ1).2.2) ?_
      (fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩
        have hltEv : (Expr.lt (sOpPure (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (.bytesLen 32) (.snd (.snd .v0)))
            (.nat 9)).eval (.cons (qb, (pq0, w0)) ρ0) = decide (w0.length < 9) := by
          change decide ((sessPureOp (.bytesLen 32) (.snd (.snd .v0))).eval _ < 9) = _
          rw [eval_sessPureOp]; rfl
        exact ⟨hp1.1.2.1, hp1.1.2.2.1, Nat.not_lt.mp (of_decide_eq_false (hltEv ▸ hp1.2)),
          hp1.1.2.2.2⟩) (fun _ _ _ h => h) le_rfl) (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK ctx
    (Qa := fun _ (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧ ∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW)
    (Be := 200 * bW + 52000000) (Bn := 1400 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 25) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩
      have hsmp := sessPureOp_signalMsgParse_ok ctx hbW (.snd (.snd .v0)) (.cons (qb, (pq0, w0)) ρ0)
        (Ba := 0) ⟨trivial, hp1.2.1, le_rfl⟩
      exact ⟨hsmp.1, hsmp.2.2.trans (by omega), hsmp.2.1⟩) (ret_none_sessOK ctx)
    (SessOK.conseq (P := fun ρ2 : Env (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) =>
        ((envHd (envTl ρ2)).2.1.length ≤ 3600000 ∧ (envHd (envTl ρ2)).2.2.length ≤ bW ∧
          9 ≤ (envHd (envTl ρ2)).2.2.length ∧ Pw (envTl (envTl ρ2)) (envHd (envTl ρ2)).2.2) ∧
        (envHd ρ2).2.2.1.length ≤ bW ∧ ∀ addr, (envHd ρ2).2.2.2 = some addr → addr.length ≤ bW) ?_
      (fun _ hp2 => ⟨hp2.1.1, hp2.2.2.1, hp2.2.2.2⟩) (fun _ _ _ h => h) le_rfl) (by omega)
  refine liftSessReC_ite_qFree_sessOK ctx (Bb := 50 * bW + 750000)
    (Bt := 1350 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 24) (qFree_addrCheckE idA idB _ _ rfl rfl)
    (fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨sp, _ | ⟨inp0, ρ0⟩⟩
      have hac := addrCheckE_ok ctx hbW idA idB (.fst .v1) (.snd (.snd (.snd .v0)))
        (.cons sp (.cons inp0 ρ0)) (Bq := 0) (Ba := 0) ⟨trivial, le_rfl⟩ ⟨trivial, hp2.2.2, le_rfl⟩
      exact ⟨hac.1, hac.2.trans (by omega)⟩) (ret_none_sessOK ctx)
    (SessOK.conseq (P := fun ρ2 : Env (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) =>
        ((envHd (envTl ρ2)).2.1.length ≤ 3600000 ∧ (envHd (envTl ρ2)).2.2.length ≤ bW ∧
          9 ≤ (envHd (envTl ρ2)).2.2.length ∧ Pw (envTl (envTl ρ2)) (envHd (envTl ρ2)).2.2) ∧
        (envHd ρ2).2.2.1.length ≤ bW) ?_
      (fun _ hp2 => ⟨hp2.1.1, hp2.1.2.1⟩) (fun _ _ _ h => h) le_rfl) (by omega)
  refine liftSessReC_bind_sessOK ctx
    (R := fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
    (B₁ := 0 + 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) (B₂ := 370 * bW + w + 2 ^ 23)
    (spqrRecvAtomicC_sessOK ctx hbW (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v0)))) (Be := 0)
      (liftSessReE_ret_qFree_sessOK ctx (e := (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v0))) :
          Expr aOps (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) (.prod (B 32) (B 32)))) rfl
        fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact ⟨⟨trivial, trivial⟩, ⟨hp2.1.1, hp2.2⟩, le_rfl⟩))
    ?_ (by omega)
  change ctx.OK _ (ctx.lE (.caseOpt .v0 .none (.some (parseBodyE Bc)))) _ (370 * bW + w + 2 ^ 23)
  exact (liftSessReE_caseOpt_sessOK
    (Qa := fun _ (rv : Bytes × Option (BitVec 256)) =>
      rv.1.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) rv.1)
    (Be := 0) (Bbody := 370 * bW + w + 2 ^ 23)
    (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 hp3 _ => by
      rcases ρ3 with _ | ⟨_, _⟩; exact ⟨trivial, hp3.2, le_rfl⟩)
    (ret_none_sessOK ctx)
    ((parseBodyE_some_sessOK ctx hbW Bc hBc Pw).conseq
      (fun _ hp4 => ⟨hp4.2, hp4.1.1.1.2⟩) (fun _ _ _ h => h) le_rfl)) <~ (by omega)

/-! ### §3E. Snapshot Candidate Scan, Chain-Key Iteration, & `knownSeedDecryptAtomicFastC` -/

private theorem pkEq_ok (ctx : CCtx) {Γ : List (Ty sSig)} (a : Expr aOps Γ (.prod PK PK))
    (ρ : Env Γ) (ha : exprFitsW w sEnc a ρ ∧ exprWork ctx.WD.f a ρ ≤ 0) :
    exprFitsW w sEnc (sOpPure .pkEq a) ρ ∧ exprWork ctx.WD.f (sOpPure .pkEq a) ρ ≤ 250000 :=
  sessPureScalar_ok ctx .pkEq a ρ (Ba := 0) ha trivial (by
    change (Ty.prod PK (PK (ℓ := ℓ) (Pt := Pt))).io _ + Ty.bool.io _ ≤ 50
    rw [ty_io_prod]; have hpk : ∀ pk, (PK (ℓ := ℓ) (Pt := Pt)).io pk = 2 := fun _ => rfl
    rw [hpk, hpk]; simp only [Ty.io]; norm_num)

private theorem u32Eq_ok (ctx : CCtx) {Γ : List (Ty sSig)} (a : Expr aOps Γ (.prod U32 U32))
    (ρ : Env Γ) (ha : exprFitsW w sEnc a ρ ∧ exprWork ctx.WD.f a ρ ≤ 0) :
    exprFitsW w sEnc (sOpPure .u32Eq a) ρ ∧ exprWork ctx.WD.f (sOpPure .u32Eq a) ρ ≤ 250000 :=
  sessPureScalar_ok ctx .u32Eq a ρ (Ba := 0) ha trivial (by
    change (Ty.prod U32 (U32 (ℓ := ℓ) (Pt := Pt))).io _ + Ty.bool.io _ ≤ 50
    rw [ty_io_prod, ty_io_u32, ty_io_u32]; simp only [Ty.io]; norm_num)

private theorem rootCreateChain_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (argE : Expr aOps Γ (.prod BV256 (.prod PK BV256))) (hq : qFree sTbl argE = true)
    (hf : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc argE ρ ∧ exprWork ctx.WD.f argE ρ ≤ 0) :
    ctx.OK P (ctx.lE (sOpSym .sessionRootCreateChain argE)) (fun _ y => ∀ v, y = some v → True)
      (w + 2 ^ 20) :=
  (liftSessReE_symOp_sessOK ctx .sessionRootCreateChain ((1, 256), ((2, 256), (1, 256))) (Ba := 0)
    (liftSessReE_ret_qFree_sessOK ctx hq fun ρ hp hρ =>
      ⟨(hf ρ hp hρ).1, ⟨sat_bv256 _, sat_pk _, sat_bv256 _⟩, (hf ρ hp hρ).2⟩)).conseq
    (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) (by
      have hdom : tyDomBits (AtomicSymOp.sessionRootCreateChain.dom ℓ Pt)
        ((1, 256), ((2, 256), (1, 256))) = 768 := by change 256 + (256 + 256) = 768; norm_num
      have hcap : sessOpAnsCap ℓ (.sym .sessionRootCreateChain) = 1024 := rfl
      dsimp only; rw [hdom, hcap]; omega)

private theorem ckCandNatE_pure_ok (ctx : CCtx) {Γ : List (Ty sSig)} (ckKeyE : Expr aOps Γ BV256)
    (ckIdxNatE nNatE lckNatE : Expr aOps Γ .nat) (ρ : Env Γ) {Bk Bi Bn Bl Lck : ℕ}
    (hk : exprFitsW w sEnc ckKeyE ρ ∧ exprWork ctx.WD.f ckKeyE ρ ≤ Bk)
    (hi : exprFitsW w sEnc ckIdxNatE ρ ∧ exprWork ctx.WD.f ckIdxNatE ρ ≤ Bi)
    (hn : exprFitsW w sEnc nNatE ρ ∧ exprWork ctx.WD.f nNatE ρ ≤ Bn)
    (hl : exprFitsW w sEnc lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck ∧ exprWork ctx.WD.f lckNatE ρ ≤ Bl) :
    let e := ckCandNatE ckKeyE ckIdxNatE nNatE lckNatE
    exprFitsW w sEnc e ρ ∧ (∀ k d, e.eval ρ = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ctx.WD.f e ρ ≤ Bk + Bi + Bn + Bl := by
  intro e
  let inner : Expr aOps (.prod BV256 (.prod .nat (.prod .nat .nat)) :: Γ) (.opt (candT ℓ Pt)) :=
    .ite (.lt (.fst (.snd (.snd .v0))) (.fst (.snd .v0))) .none
      (.ite (.lt (.snd (.snd (.snd .v0))) (.sub (.fst (.snd (.snd .v0))) (.fst (.snd .v0)))) .none
        (.some (.inr (.pair (.fst .v0) (.sub (.fst (.snd (.snd .v0))) (.fst (.snd .v0)))))))
  refine ⟨⟨⟨hk.1, hi.1, hn.1, hl.1⟩, exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) fun _ =>
    exprFitsW_ite ⟨trivial, trivial, trivial⟩ (fun _ => trivial) fun _ => ⟨trivial, trivial, trivial⟩⟩,
    fun k d hev => ?_, ?_⟩
  · dsimp only [e, ckCandNatE, eLet, Expr.v0, Expr.eval, Env.get_cons_zero] at hev
    by_cases h1 : nNatE.eval ρ < ckIdxNatE.eval ρ
    · simp only [h1, decide_true, ↓reduceIte] at hev; cases hev
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hev
      by_cases h2 : lckNatE.eval ρ < nNatE.eval ρ - ckIdxNatE.eval ρ
      · simp only [h2, decide_true, ↓reduceIte] at hev; cases hev
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hev
        cases hev; exact (Nat.not_lt.mp h2).trans hl.2.1
  · have h1 := hk.2; have h2 := hi.2; have h3 := hn.2; have h4 := hl.2.2
    have hiw : exprWork ctx.WD.f inner (.cons (ckKeyE.eval ρ, (ckIdxNatE.eval ρ,
        (nNatE.eval ρ, lckNatE.eval ρ))) ρ) = 0 := exprWork_of_exprNoOp ctx.WD.f inner rfl _
    change (exprWork ctx.WD.f ckKeyE ρ + (exprWork ctx.WD.f ckIdxNatE ρ +
      (exprWork ctx.WD.f nNatE ρ + exprWork ctx.WD.f lckNatE ρ))) +
      exprWork ctx.WD.f inner _ ≤ _
    dsimp only [Expr.eval]; rw [hiw]; omega

private theorem ghostStateSplit_snap_ok (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ (GhostStT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w sEnc a ρ ∧ GhostSnapWF (a.eval ρ) ∧ exprWork ctx.WD.f a ρ ≤ Ba) :
    exprFitsW w sEnc (sOpPure .ghostStateSplit a) ρ ∧
      exprWork ctx.WD.f (sOpPure .ghostStateSplit a) ρ ≤ Ba + 2 ^ 33 := by
  have hd := sessPureOp_direct_ok ctx .ghostStateSplit a ρ (Bio := 2 ^ 22) (by norm_num)
    ⟨ha.1, ha.2.2⟩ (ghostSnapWF_valFitsW_parts (ℓ := ℓ) (Pt := Pt) ctx.hw64 ha.2.1)
    (ghostSnapWF_ioW_split (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 ha.2.1).1
  have hcost : (atomicPureOps ℓ Pt).cost .ghostStateSplit = 16 := rfl
  exact ⟨hd.1, by rw [hcost] at hd; exact hd.2.trans (by norm_num)⟩

private theorem getLastOptB_pure_ok {O : Ops sSig} (enc : (b : (sSig).Base) → (sSig).den b → List Bool)
    (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty sSig)} {α : Ty sSig} (K : ℕ)
    (xs : Expr O Γ (.list α)) (ρ : Env Γ) {Bxs : ℕ} (hK : Fits w K)
    (hxs : exprFitsW w enc xs ρ ∧ exprWork wf xs ρ ≤ Bxs) :
    exprFitsW w enc (getLastOptB K xs) ρ ∧ exprWork wf (getLastOptB K xs) ρ ≤ Bxs := by
  have hf := foldrB_pure_ok enc wf K xs .none (.caseOpt .v1 (.some .v0) (.some .v0)) ρ
    (fun _ => True) (fun _ _ => True) Bxs 0 0 hK ⟨hxs.1, fun _ _ => trivial, hxs.2⟩
    ⟨trivial, trivial, le_rfl⟩ (fun _ x acc _ _ _ =>
      ⟨exprFitsW_caseOpt trivial (fun _ => trivial) (fun _ _ => trivial), trivial,
        Nat.le_of_eq (exprWork_of_exprNoOp wf (.caseOpt .v1 (.some .v0) (.some .v0)) rfl
          (.cons x (.cons acc ρ)))⟩)
  exact ⟨hf.1, hf.2.2.trans (by omega)⟩

private theorem candK1EntryE_pure_ok (ctx : CCtx) {Γ : List (Ty sSig)} (eE : Expr aOps Γ (snapT ℓ Pt))
    (qBE : Expr aOps Γ .bool) (yE : Expr aOps Γ PK) (nE : Expr aOps Γ U32)
    (nNatE lckNatE : Expr aOps Γ .nat) (ρ : Env Γ) {Lck : ℕ}
    (he : exprFitsW w sEnc eE ρ ∧ SnapEntryWF (eE.eval ρ) ∧ exprWork ctx.WD.f eE ρ = 0)
    (hq : exprFitsW w sEnc qBE ρ ∧ exprWork ctx.WD.f qBE ρ = 0)
    (hy : exprFitsW w sEnc yE ρ ∧ exprWork ctx.WD.f yE ρ = 0)
    (hn : exprFitsW w sEnc nE ρ ∧ exprWork ctx.WD.f nE ρ = 0)
    (hnn : exprFitsW w sEnc nNatE ρ ∧ exprWork ctx.WD.f nNatE ρ = 0)
    (hlck : exprFitsW w sEnc lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck ∧ exprWork ctx.WD.f lckNatE ρ = 0) :
    let outE := candK1EntryE eE qBE yE nE nNatE lckNatE
    exprFitsW w sEnc outE ρ ∧ (∀ k d, outE.eval ρ = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ctx.WD.f outE ρ ≤ 2 ^ 34 := by
  intro outE
  have h5 := ctx.fits64 (by norm_num : 5 < 2 ^ 64); have h2000 := ctx.fits64 (by norm_num : 2000 < 2 ^ 64)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod PK (.prod U32 (.prod .nat .nat))))
  let ρ1 : Env (tB :: Γ) := .cons (eE.eval ρ, (qBE.eval ρ, (yE.eval ρ, (nE.eval ρ,
    (nNatE.eval ρ, lckNatE.eval ρ))))) ρ
  have hgsp := ghostStateSplit_snap_ok ctx (.snd (.snd (.fst .v0))) ρ1 (Ba := 0)
    ⟨trivial, he.2.1.2, le_rfl⟩
  let rcsE : Expr aOps (tB :: Γ) (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) :=
    gpRecvChains (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0))))
  have hpkPred := fun rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote =>
    pkEq_ok ctx (.pair (.fst .v0) (.fst (.snd (.snd .v1)))) (.cons rc ρ1) ⟨⟨trivial, trivial⟩, le_rfl⟩
  let findRcE : Expr aOps (tB :: Γ) (.opt (drRecvChainT (ℓ := ℓ) (Pt := Pt))) :=
    .findB 5 rcsE (sOpPure .pkEq (.pair (.fst .v0) (.fst (.snd (.snd .v1)))))
  have hfindRcWk : exprWork ctx.WD.f findRcE ρ1 ≤ 2 ^ 33 + 5 * 250000 :=
    Nat.add_le_add hgsp.2 (loopX_le_mul 5 250000 _ (fun rc => (hpkPred rc).2))
  let rcBodyE : Expr aOps (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
    .caseOpt (.findB 2000 (.snd (.snd .v0)) (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2)))))))
      (.caseOpt (.fst (.snd .v0)) .none (ckCandNatE (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2))))))) (.some (.inl (.fst .v0)))
  have hrcSome : ∀ rc, exprFitsW w sEnc rcBodyE (.cons rc ρ1) ∧
      (∀ k d, rcBodyE.eval (.cons rc ρ1) = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ctx.WD.f rcBodyE (.cons rc ρ1) ≤ 600000000 := fun rc => by
    let ρ2 : Env (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons rc ρ1
    have hu32 := fun mk : (Ty.prod BV256 U32).denote =>
      u32Eq_ok ctx (Γ := .prod BV256 U32 :: drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ)
        (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2))))) (.cons mk ρ2) ⟨⟨trivial, trivial⟩, le_rfl⟩
    let findMkE : Expr aOps (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (.prod BV256 U32)) :=
      .findB 2000 (.snd (.snd .v0)) (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2))))))
    have hfindMkWk : exprWork ctx.WD.f findMkE ρ2 ≤ 2000 * 250000 :=
      (Nat.zero_add _).le.trans (loopX_le_mul 2000 250000 rc.2.2 (fun mk => (hu32 mk).2))
    have hckSome : ∀ ck : (Ty.prod BV256 U32).denote,
        let ρ3 : Env (.prod BV256 U32 :: drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons ck ρ2
        let ckE := ckCandNatE (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
          (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2)))))
        exprFitsW w sEnc ckE ρ3 ∧ (∀ k d, ckE.eval ρ3 = some (.inr (k, d)) → d ≤ Lck) ∧
          exprWork ctx.WD.f ckE ρ3 ≤ 250000 := fun ck => by
      let ρ3 : Env (.prod BV256 U32 :: drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons ck ρ2
      have hck := ckCandNatE_pure_ok ctx (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2))))) ρ3
        (Bk := 0) (Bi := 250000) (Bn := 0) (Bl := 0) (Lck := Lck) ⟨trivial, le_rfl⟩
        (sessPureU32ToNat_ok ctx (.snd .v0) ρ3 (Ba := 0) ⟨trivial, le_rfl⟩) ⟨trivial, le_rfl⟩
        ⟨trivial, hlck.2.1, le_rfl⟩
      exact ⟨hck.1, hck.2.1, hck.2.2.trans (by omega)⟩
    exact ⟨exprFitsW_caseOpt ⟨h2000, trivial, fun mk _ => (hu32 mk).1⟩
        (fun _ => exprFitsW_caseOpt trivial (fun _ => trivial) (fun ck _ => (hckSome ck).1))
        (fun _ _ => trivial),
      expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) findMkE _ (.some (.inl (.fst .v0))) ρ2
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
        (fun _ => expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) (.fst (.snd .v0)) .none _ ρ2
          (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
          (fun _ _ _ h => by cases h) (fun ck _ => (hckSome ck).2.1))
        (fun _ _ _ _ h => by cases h),
      (exprWork_caseOpt_le (B := 250000) hfindMkWk (fun _ => exprWork_caseOpt_le (B := 250000)
        (e := .fst (.snd .v0)) (Nat.zero_le 0) (fun _ => Nat.zero_le _)
        (fun ck _ => (hckSome ck).2.2)) (fun _ _ => Nat.zero_le _)).trans (by omega)⟩
  dsimp only [outE, candK1EntryE, eLet]
  have hcondFit : exprFitsW (O := aOps) w sEnc (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) ρ1 :=
    exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial)
  have hcondWk : exprWork ctx.WD.f (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)) : Expr aOps _ .bool) ρ1 = 0 :=
    exprWork_of_exprNoOp ctx.WD.f _ rfl ρ1
  refine ⟨⟨⟨he.1, hq.1, hy.1, hn.1, hnn.1, hlck.1⟩, exprFitsW_ite hcondFit
      (fun _ => exprFitsW_caseOpt ⟨h5, hgsp.1, fun rc _ => (hpkPred rc).1⟩
        (fun _ => trivial) (fun rc _ => (hrcSome rc).1)) (fun _ => trivial)⟩,
    expr_ite_eval_cases (t := .opt (candT ℓ Pt)) (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
      (.caseOpt findRcE .none rcBodyE) .none ρ1 (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
      (fun _ => expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) findRcE .none rcBodyE ρ1
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck) (fun _ _ _ h => by cases h)
        (fun rc _ => (hrcSome rc).2.1)) (fun _ _ _ h => by cases h), ?_⟩
  have h0 : exprWork ctx.WD.f (.pair eE (.pair qBE (.pair yE (.pair nE (.pair nNatE lckNatE))))) ρ =
      0 := by simp only [exprWork, he.2.2, hq.2, hy.2, hn.2, hnn.2, hlck.2.2]
  change exprWork ctx.WD.f (.pair eE (.pair qBE (.pair yE (.pair nE (.pair nNatE lckNatE))))) ρ +
      exprWork ctx.WD.f (.ite (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.caseOpt findRcE .none rcBodyE) .none) ρ1 ≤ 2 ^ 34
  rw [h0, Nat.zero_add]
  exact (exprWork_ite_le (B := (2 ^ 33 + 5 * 250000) + 600000000)
    (Nat.le_of_eq hcondWk) (exprWork_caseOpt_le (B := 600000000) hfindRcWk
      (fun _ => Nat.zero_le _) (fun rc _ => (hrcSome rc).2.2)) (Nat.zero_le _)).trans (by norm_num)

private theorem candK3EntryE_pure_ok (ctx : CCtx) {Γ : List (Ty sSig)} (eE : Expr aOps Γ (snapT ℓ Pt))
    (qoBE : Expr aOps Γ .bool) (yE : Expr aOps Γ PK) (nNatE lckNatE : Expr aOps Γ .nat) (ρ : Env Γ)
    {Lck : ℕ} (he : exprFitsW w sEnc eE ρ ∧ SnapEntryWF (eE.eval ρ) ∧ exprWork ctx.WD.f eE ρ = 0)
    (hqo : exprFitsW w sEnc qoBE ρ ∧ exprWork ctx.WD.f qoBE ρ = 0)
    (hy : exprFitsW w sEnc yE ρ ∧ exprWork ctx.WD.f yE ρ = 0)
    (hnn : exprFitsW w sEnc nNatE ρ ∧ exprWork ctx.WD.f nNatE ρ = 0)
    (hlck : exprFitsW w sEnc lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck ∧ exprWork ctx.WD.f lckNatE ρ = 0) :
    let outE := candK3EntryE eE qoBE yE nNatE lckNatE
    exprFitsW w sEnc outE ρ ∧ (∀ k d, outE.eval ρ = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ctx.WD.f outE ρ ≤ 2 ^ 34 := by
  intro outE
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod PK (.prod .nat .nat)))
  let ρ1 : Env (tB :: Γ) := .cons (eE.eval ρ, (qoBE.eval ρ, (yE.eval ρ, (nNatE.eval ρ, lckNatE.eval ρ)))) ρ
  have hgsp := ghostStateSplit_snap_ok ctx (.snd (.snd (.fst .v0))) ρ1 (Ba := 0) ⟨trivial, he.2.1.2, le_rfl⟩
  let scOptE : Expr aOps (tB :: Γ) (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) :=
    gpSenderChain (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0))))
  let scBodyE : Expr aOps (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
    .ite (sOpPure .pkEq (.pair (.fst (.fst .v0)) (.fst (.snd (.snd .v1)))))
      (ckCandNatE (.fst (.snd .v0)) (sOpPure .u32ToNat (.snd (.snd .v0)))
        (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))) .none
  have hscSome : ∀ sc, exprFitsW w sEnc scBodyE (.cons sc ρ1) ∧
      (∀ k d, scBodyE.eval (.cons sc ρ1) = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ctx.WD.f scBodyE (.cons sc ρ1) ≤ 1000000 := fun sc => by
    let ρ2 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons sc ρ1
    have hpk := pkEq_ok ctx (.pair (.fst (.fst .v0)) (.fst (.snd (.snd .v1)))) ρ2 ⟨⟨trivial, trivial⟩, le_rfl⟩
    have hck := ckCandNatE_pure_ok ctx (.fst (.snd .v0)) (sOpPure .u32ToNat (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1)))) ρ2
      (Bk := 0) (Bi := 250000) (Bn := 0) (Bl := 0) (Lck := Lck) ⟨trivial, le_rfl⟩
      (sessPureU32ToNat_ok ctx (.snd (.snd .v0)) ρ2 (Ba := 0) ⟨trivial, le_rfl⟩) ⟨trivial, le_rfl⟩
      ⟨trivial, hlck.2.1, le_rfl⟩
    exact ⟨exprFitsW_ite hpk.1 (fun _ => hck.1) (fun _ => trivial),
      expr_ite_eval_cases (t := .opt (candT ℓ Pt)) _ _ .none ρ2
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck) (fun _ => hck.2.1) (fun _ _ _ h => nomatch h),
      (exprWork_ite_le (B := 250000) hpk.2 hck.2.2 (Nat.zero_le _)).trans (by norm_num)⟩
  dsimp only [outE, candK3EntryE, eLet]
  have hcondFit : exprFitsW (O := aOps) w sEnc (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) ρ1 :=
    exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial)
  have hcondWk : exprWork ctx.WD.f (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)) : Expr aOps _ .bool) ρ1 = 0 :=
    exprWork_of_exprNoOp ctx.WD.f _ rfl ρ1
  have h0Wk : exprWork ctx.WD.f eE ρ + (exprWork ctx.WD.f qoBE ρ + (exprWork ctx.WD.f yE ρ +
      (exprWork ctx.WD.f nNatE ρ + exprWork ctx.WD.f lckNatE ρ))) = 0 := by
    rw [he.2.2, hqo.2, hy.2, hnn.2, hlck.2.2]
  refine ⟨⟨⟨he.1, hqo.1, hy.1, hnn.1, hlck.1⟩, exprFitsW_ite hcondFit
      (fun _ => exprFitsW_caseOpt hgsp.1 (fun _ => trivial) (fun sc _ => (hscSome sc).1)) (fun _ => trivial)⟩,
    expr_ite_eval_cases (t := .opt (candT ℓ Pt)) (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
      (.caseOpt scOptE .none scBodyE) .none ρ1 (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
      (fun _ => expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) scOptE .none scBodyE ρ1
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck) (fun _ _ _ h => nomatch h)
        (fun sc _ => (hscSome sc).2.1)) (fun _ _ _ h => nomatch h), ?_⟩
  have h0 : exprWork ctx.WD.f (.pair eE (.pair qoBE (.pair yE (.pair nNatE lckNatE)))) ρ = 0 := by
    simp only [exprWork, he.2.2, hqo.2, hy.2, hnn.2, hlck.2.2]
  change exprWork ctx.WD.f (.pair eE (.pair qoBE (.pair yE (.pair nNatE lckNatE)))) ρ +
      exprWork ctx.WD.f (.ite (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.caseOpt scOptE .none scBodyE) .none) ρ1 ≤ 2 ^ 34
  rw [h0, Nat.zero_add]
  exact (exprWork_ite_le (B := (0 + 2 ^ 33) + 1000000)
    (Nat.le_of_eq hcondWk) (exprWork_caseOpt_le (B := 1000000) (e := scOptE) hgsp.2
      (fun _ => Nat.zero_le _) (fun sc _ => (hscSome sc).2.2)) (Nat.zero_le _)).trans (by norm_num)

private theorem candK4CurE_pure_ok (ctx : CCtx) {Γ : List (Ty sSig)}
    (eCurE : Expr aOps Γ (snapT ℓ Pt)) (qoBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat)
    (yE : Expr aOps Γ PK) (ρ : Env Γ)
    (he : exprFitsW w sEnc eCurE ρ ∧ SnapEntryWF (eCurE.eval ρ) ∧ exprWork ctx.WD.f eCurE ρ = 0)
    (hqo : exprFitsW w sEnc qoBE ρ ∧ exprWork ctx.WD.f qoBE ρ = 0)
    (ht : exprFitsW w sEnc tE ρ ∧ exprWork ctx.WD.f tE ρ = 0)
    (hy : exprFitsW w sEnc yE ρ ∧ exprWork ctx.WD.f yE ρ = 0) :
    let outE := candK4CurE eCurE qoBE tE yE
    exprFitsW w sEnc outE ρ ∧ exprWork ctx.WD.f outE ρ ≤ 2 ^ 34 := by
  intro outE; have h5 := ctx.fits64 (by norm_num : 5 < 2 ^ 64)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat PK))
  let ρ1 : Env (tB :: Γ) := .cons (eCurE.eval ρ, (qoBE.eval ρ, (tE.eval ρ, yE.eval ρ))) ρ
  have hgsp := ghostStateSplit_snap_ok ctx (.snd (.snd (.fst .v0))) ρ1 (Ba := 0) ⟨trivial, he.2.1.2, le_rfl⟩
  let gspE : Expr aOps (tB :: Γ) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) := sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))
  let ρ2 : Env (ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons (gspE.eval ρ1) ρ1
  let scBody4E : Expr aOps (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ)
      (.opt (.prod PK BV256)) :=
    .ite (sOpPure .pkEq (.pair (.fst (.fst .v0)) (.snd (.snd (.snd .v2)))))
      (.caseOpt (getLastOptB 5 (gpRecvChains .v1)) .none (.some (.pair (.fst .v0) (.snd (.fst .v1))))) .none
  have hscSome : ∀ sc, exprFitsW w sEnc scBody4E (.cons sc ρ2) ∧
      exprWork ctx.WD.f scBody4E (.cons sc ρ2) ≤ 500000 := fun sc => by
    let ρ3 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons sc ρ2
    have hpk := pkEq_ok ctx (.pair (.fst (.fst .v0)) (.snd (.snd (.snd .v2)))) ρ3 ⟨⟨trivial, trivial⟩, le_rfl⟩
    have hgl := getLastOptB_pure_ok sEnc ctx.WD.f 5 (gpRecvChains .v1) ρ3 (Bxs := 0) h5 ⟨trivial, le_rfl⟩
    exact ⟨exprFitsW_ite hpk.1 (fun _ => exprFitsW_caseOpt hgl.1 (fun _ => trivial)
        (fun _ _ => ⟨trivial, trivial⟩)) (fun _ => trivial),
      (exprWork_ite_le hpk.2 (exprWork_caseOpt_le (B := 0) hgl.2 (fun _ => Nat.zero_le _)
        (fun _ _ => Nat.zero_le _)) (Nat.zero_le _)).trans (by omega)⟩
  dsimp only [outE, candK4CurE, eLet]
  have hcondFit : exprFitsW (O := aOps) w sEnc
      (.and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) (.eqN (.fst (.snd (.fst .v0))) (.fst (.snd (.snd .v0))))) ρ1 :=
    ⟨exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial), trivial, trivial⟩
  have hcondWk : exprWork ctx.WD.f (.and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
      (.eqN (.fst (.snd (.fst .v0))) (.fst (.snd (.snd .v0)))) : Expr aOps _ .bool) ρ1 = 0 :=
    exprWork_of_exprNoOp ctx.WD.f _ rfl ρ1
  refine ⟨⟨⟨he.1, hqo.1, ht.1, hy.1⟩, exprFitsW_ite hcondFit
      (fun _ => ⟨hgsp.1, exprFitsW_caseOpt trivial (fun _ => trivial) (fun sc _ => (hscSome sc).1)⟩)
      (fun _ => trivial)⟩, ?_⟩
  have h0 : exprWork ctx.WD.f (.pair eCurE (.pair qoBE (.pair tE yE))) ρ = 0 := by
    simp only [exprWork, he.2.2, hqo.2, ht.2, hy.2]
  change exprWork ctx.WD.f (.pair eCurE (.pair qoBE (.pair tE yE))) ρ +
      exprWork ctx.WD.f (.ite _ (.letE gspE (.caseOpt (gpSenderChain .v0) .none scBody4E)) .none)
        ρ1 ≤ 2 ^ 34
  rw [h0, Nat.zero_add]
  exact (exprWork_ite_le (Nat.le_of_eq hcondWk)
    (Nat.add_le_add hgsp.2 (exprWork_caseOpt_le (B := 500000) (e := gpSenderChain .v0)
      (Nat.zero_le 0) (fun _ => Nat.zero_le _) (fun sc _ => (hscSome sc).2))) (Nat.zero_le _)).trans
    (by omega)

/-- Shared `ite (epochCond d) (let ghostStateSplit ... caseOpt gpSenderChain ... body) .none`
wrapper unifying `candK2EntryE_sessOK` (`d = 1`) and `candK4InnerE_sessOK` (`d = 2`). -/
private theorem candEpochGhost_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {tRest : Ty sSig}
    {P : Env (.prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest)) :: Γ) → Prop}
    {Q : Env (.prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest)) :: Γ) →
      Option (candT ℓ Pt).denote → Prop}
    (d : ℕ) (hd : d ≤ 2) (hSnap : ∀ ρ, P ρ → SnapEntryWF (envHd ρ).1)
    (hNone : ∀ ρ, P ρ → Q ρ none)
    {body : Expr aOps (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) ::
      .prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest)) :: Γ) (.opt (candT ℓ Pt))}
    {Bb : ℕ}
    (hbody : ctx.OK (fun ρ3 => (P (envTl (envTl ρ3)) ∧ True) ∧ True) (ctx.lE body)
      (fun ρ3 y => Q (envTl (envTl ρ3)) y) Bb) :
    let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest))
    let condE : Expr aOps (tB :: Γ) .bool :=
      .and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.and (sendsInE (.fst (.snd .v0)) (.fst (.snd (.fst .v0))))
          (.eqN (.fst (.snd (.snd .v0))) (.add (.fst (.snd (.fst .v0))) (.nat d))))
    ctx.OK P (ctx.lE (.ite condE (.letE (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0))))
      (.caseOpt (gpSenderChain .v0) .none body)) .none)) Q (2 ^ 33 + Bb) := by
  intro tB condE
  have h0 := ctx.fits64 (by norm_num : 0 < 2 ^ 64)
  have h2 := ctx.fits64 (by norm_num : 2 < 2 ^ 64)
  have hdFit := ctx.fits64 (by omega : d < 2 ^ 64)
  refine (liftSessReE_ite_sessOK (Bc := 0) (Bbody := 2 ^ 33 + Bb)
    (liftSessReE_ret_qFree_sessOK ctx (e := condE) rfl fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨⟨_, (ep : ℕ), _⟩, _⟩, _⟩
      have hep : ep ≤ 2 ^ 62 := (hSnap _ hp1).1
      have h62 : (2 ^ 62 : ℕ) = 4611686018427387904 := by norm_num
      exact ⟨⟨exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial),
          ⟨⟨trivial, trivial⟩, exprFitsW_ite trivial (fun _ => ⟨⟨h2, trivial⟩, h0⟩)
            (fun _ => ⟨⟨h2, trivial⟩, ctx.fits64 (by norm_num)⟩)⟩,
          trivial, trivial, hdFit, ctx.fits64 (by dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero]; omega)⟩,
        trivial, Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f condE rfl _)⟩)
    ?_ (liftSessReE_none_sessOK ctx fun ρ hp => hNone ρ hp)) <~ (by omega)
  refine (liftSessReE_letE_sessOK (Qe := fun _ (_ : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) => True)
    (Be := 2 ^ 33) (Bb := Bb)
    (liftSessReE_ret_qFree_sessOK ctx (e := sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))) rfl
      fun ρ1 hp1 _ => by
        have hgs := (hSnap ρ1 hp1).2
        rcases ρ1 with _ | ⟨p1, ρ0⟩
        have hg := ghostStateSplit_snap_ok ctx (.snd (.snd (.fst .v0))) (.cons p1 ρ0) (Ba := 0)
          ⟨trivial, hgs, le_rfl⟩
        exact ⟨hg.1, trivial, hg.2⟩) ?_) <~ (by omega)
  refine (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) => True)
    (Be := 0) (Bbody := Bb)
    (liftSessReE_ret_qFree_sessOK ctx (e := gpSenderChain .v0) rfl fun _ _ _ => by
      dsimp only [gpSenderChain, exprFitsW]; exact ⟨trivial, fun _ _ => trivial, le_rfl⟩)
    (liftSessReE_none_sessOK ctx fun ρ hp => hNone (envTl ρ) hp.1)
    (hbody.conseq (fun _ h => ⟨⟨h.1.1, trivial⟩, trivial⟩) (fun _ _ _ h => h) le_rfl)) <~
    (by omega)

private theorem candK2EntryE_sessOK (ctx : CCtx) {Lck : ℕ} {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (eE : Expr aOps Γ (snapT ℓ Pt)) (qBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat)
    (yE : Expr aOps Γ PK) (nNatE lckNatE : Expr aOps Γ .nat)
    (hqe : exprNoOp eE = true) (hqq : exprNoOp qBE = true) (hqt : exprNoOp tE = true)
    (hqy : exprNoOp yE = true) (hqn : exprNoOp nNatE = true) (hql : exprNoOp lckNatE = true)
    (he : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc eE ρ ∧ SnapEntryWF (eE.eval ρ))
    (hq : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc qBE ρ)
    (ht : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc tE ρ)
    (hy : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc yE ρ)
    (hnn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc nNatE ρ)
    (hlck : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck) :
    ctx.OK P (ctx.lE (candK2EntryE eE qBE tE yE nNatE lckNatE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) (w + 2 ^ 34) := by
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat (.prod PK (.prod .nat .nat))))
  let tupE : Expr aOps Γ tB := .pair eE (.pair qBE (.pair tE (.pair yE (.pair nNatE lckNatE))))
  have hnoTup : exprNoOp tupE = true := by
    simp only [tupE, AutoSessOuterdfSimPolyBase.exprNoOp, AutoSessOuterdfSimPolyBase.noOpE,
      hqe, hqq, hqt, hqy, hqn, hql, Bool.and_self]
  dsimp only [candK2EntryE, eLet]
  refine (liftSessReE_letE_sessOK
    (liftSessReE_ret_qFree_sessOK ctx (e := tupE)
      (Q := fun _ (p : tB.denote) => SnapEntryWF p.1 ∧ p.2.2.2.2.2 ≤ Lck) (B := 0)
      (qFree_of_exprNoOp _ tupE hnoTup) fun ρ hp hρ =>
        ⟨⟨(he ρ hp hρ).1, hq ρ hp hρ, ht ρ hp hρ, hy ρ hp hρ, hnn ρ hp hρ, (hlck ρ hp hρ).1⟩,
          ⟨(he ρ hp hρ).2, (hlck ρ hp hρ).2⟩, Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f tupE hnoTup ρ)⟩)
    (Bb := 2 ^ 33 + (w + 2 ^ 20)) ?_) <~ (by omega)
  refine candEpochGhost_sessOK ctx 1 (by decide) (fun _ h => h.2.1) (fun _ _ _ _ h => nomatch h) ?_
  exact (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : BitVec 256 × BitVec 256) => True) (Be := w + 2 ^ 20)
    (rootCreateChain_sessOK ctx (.pair (gpRootKey .v1) (.pair (.fst (.snd (.snd (.snd .v2)))) (.snd (.fst .v0)))) rfl
      fun _ _ _ => by dsimp only [gpRootKey, exprFitsW]; exact ⟨⟨trivial, trivial, trivial⟩, le_rfl⟩)
    (Bbody := 0) (liftSessReE_none_sessOK ctx fun _ _ _ _ h => nomatch h)
    (liftSessReE_ret_qFree_sessOK ctx
      (e := ckCandNatE (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd .v3)))))
        (.snd (.snd (.snd (.snd (.snd .v3)))))) rfl fun ρ4 hp4 _ => by
        rcases ρ4 with _ | ⟨rcOut, _ | ⟨sc0, _ | ⟨gp0, _ | ⟨p1, ρ0⟩⟩⟩⟩
        exact ckCandNatE_pure_ok ctx (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd .v3)))))
          (.snd (.snd (.snd (.snd (.snd .v3))))) (.cons rcOut (.cons sc0 (.cons gp0 (.cons p1 ρ0))))
          (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := Lck) ⟨trivial, le_rfl⟩
          ⟨ctx.fits64 (by norm_num), le_rfl⟩ ⟨trivial, le_rfl⟩
          ⟨trivial, hp4.1.1.1.2.2, le_rfl⟩)) <~ (by omega)

private theorem candK4InnerE_sessOK (ctx : CCtx) {Lck : ℕ} {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (ePrevE : Expr aOps Γ (snapT ℓ Pt)) (qoBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat)
    (rcSrkE : Expr aOps Γ PK) (scCurPrivE : Expr aOps Γ BV256) (nNatE lckNatE : Expr aOps Γ .nat)
    (hqe : exprNoOp ePrevE = true) (hqq : exprNoOp qoBE = true) (hqt : exprNoOp tE = true)
    (hqr : exprNoOp rcSrkE = true) (hqp : exprNoOp scCurPrivE = true) (hqn : exprNoOp nNatE = true)
    (hql : exprNoOp lckNatE = true)
    (he : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc ePrevE ρ ∧ SnapEntryWF (ePrevE.eval ρ))
    (hqo : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc qoBE ρ)
    (ht : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc tE ρ)
    (hrc : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc rcSrkE ρ)
    (hpr : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc scCurPrivE ρ)
    (hnn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc nNatE ρ)
    (hlck : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck) :
    ctx.OK P (ctx.lE (candK4InnerE ePrevE qoBE tE rcSrkE scCurPrivE nNatE lckNatE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) (2 * w + 2 ^ 34) := by
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat (.prod PK (.prod BV256 (.prod .nat .nat)))))
  let tupE : Expr aOps Γ tB :=
    .pair ePrevE (.pair qoBE (.pair tE (.pair rcSrkE (.pair scCurPrivE (.pair nNatE lckNatE)))))
  have hnoTup : exprNoOp tupE = true := by
    simp only [tupE, AutoSessOuterdfSimPolyBase.exprNoOp, AutoSessOuterdfSimPolyBase.noOpE,
      hqe, hqq, hqt, hqr, hqp, hqn, hql, Bool.and_self]
  dsimp only [candK4InnerE, eLet]
  refine (liftSessReE_letE_sessOK
    (liftSessReE_ret_qFree_sessOK ctx (e := tupE)
      (Q := fun _ (p : tB.denote) => SnapEntryWF p.1 ∧ p.2.2.2.2.2.2 ≤ Lck) (B := 0)
      (qFree_of_exprNoOp _ tupE hnoTup) fun ρ hp hρ =>
        ⟨⟨(he ρ hp hρ).1, hqo ρ hp hρ, ht ρ hp hρ, hrc ρ hp hρ, hpr ρ hp hρ, hnn ρ hp hρ,
          (hlck ρ hp hρ).1⟩, ⟨(he ρ hp hρ).2, (hlck ρ hp hρ).2⟩,
          Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f tupE hnoTup ρ)⟩)
    (Bb := 2 ^ 33 + (2 * w + 2 ^ 21)) ?_) <~ (by omega)
  refine candEpochGhost_sessOK ctx 2 le_rfl (fun _ h => h.2.1) (fun _ _ _ _ h => nomatch h) ?_
  refine (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : BitVec 256 × BitVec 256) => True) (Be := w + 2 ^ 20)
    (rootCreateChain_sessOK ctx (.pair (gpRootKey .v1) (.pair (.fst (.snd (.snd (.snd .v2)))) (.snd (.fst .v0)))) rfl
      fun _ _ _ => by dsimp only [gpRootKey, exprFitsW]; exact ⟨⟨trivial, trivial, trivial⟩, le_rfl⟩)
    (Bbody := w + 2 ^ 20) (liftSessReE_none_sessOK ctx fun _ _ _ _ h => nomatch h) ?_) <~ (by omega)
  exact (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : BitVec 256 × BitVec 256) => True) (Be := w + 2 ^ 20)
    (rootCreateChain_sessOK ctx (.pair (.fst .v0) (.pair (.fst (.snd (.snd (.snd .v3))))
      (.fst (.snd (.snd (.snd (.snd .v3))))))) rfl fun _ _ _ => by
        dsimp only [exprFitsW]; exact ⟨⟨trivial, trivial, trivial⟩, le_rfl⟩)
    (Bbody := 0) (liftSessReE_none_sessOK ctx fun _ _ _ _ h => nomatch h)
    (liftSessReE_ret_qFree_sessOK ctx
      (e := ckCandNatE (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))
        (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))) rfl fun ρ5 hp5 _ => by
        rcases ρ5 with _ | ⟨rc2, _ | ⟨rc1, _ | ⟨sc0, _ | ⟨gp0, _ | ⟨p1, ρ0⟩⟩⟩⟩⟩
        exact ckCandNatE_pure_ok ctx (.snd .v0) (.nat 0)
          (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))
          (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))
          (.cons rc2 (.cons rc1 (.cons sc0 (.cons gp0 (.cons p1 ρ0)))))
          (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := Lck) ⟨trivial, le_rfl⟩
          ⟨ctx.fits64 (by norm_num), le_rfl⟩ ⟨trivial, le_rfl⟩
          ⟨trivial, hp5.1.1.1.1.2.2, le_rfl⟩)) <~ (by omega)

private theorem snapCandFastE_sessOK (ctx : CCtx) {bW Ls Lck : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hLck : Lck < 2 ^ 64) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (snapsE : Expr aOps Γ (.list (snapT ℓ Pt))) (qBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat)
    (wE : Expr aOps Γ (B 32)) {Bsn Bq Bt Bw : ℕ}
    (hsn : ctx.OK P (ctx.lE snapsE) (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : ctx.OK P (ctx.lE qBE) (fun _ _ => True) Bq)
    (ht : ctx.OK P (ctx.lE tE) (fun _ _ => True) Bt)
    (hw : ctx.OK P (ctx.lE wE) (fun _ w0 => w0.length ≤ bW) Bw) :
    ctx.OK P (ctx.lE (snapCandFastE Ls Lck snapsE qBE tE wE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck)
      (Bsn + Bq + Bt + Bw + 200 * bW + Ls * (3 * w + 2 ^ 37) + 2 ^ 27) := by
  have hLsFits := ctx.fits64 hLs; have hLckFits := ctx.fits64 hLck
  have hinp := liftSessReE_pair_sessOK hsn (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK ht hw))
  dsimp only [snapCandFastE, eLet]
  refine (liftSessReE_letE_sessOK hinp (Bb := 200 * bW + Ls * (3 * w + 2 ^ 37) + 2 ^ 27) ?_) <~
    (by linarith)
  refine (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) => True)
    (Be := 200 * bW + 52000000)
    (liftSessReE_ret_qFree_sessOK ctx (e := sOpPure .signalMsgParse (.snd (.snd (.snd .v0)))) rfl
      fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨snaps0, qb0, t0, w0⟩, ρ0⟩
        have hs := sessPureOp_signalMsgParse_ok ctx hbW (.snd (.snd (.snd .v0)))
          (.cons (snaps0, (qb0, (t0, w0))) ρ0) (Ba := 0) ⟨trivial, hp1.2.2.2.2, le_rfl⟩
        exact ⟨hs.1, fun _ _ => trivial, hs.2.2.trans (by omega)⟩)
    (Bbody := Ls * (3 * w + 2 ^ 37) + 500000)
    (liftSessReE_none_sessOK ctx fun _ _ _ _ h => nomatch h) ?_) <~
    (by have : (2 ^ 27 : ℕ) = 134217728 := by norm_num
        linarith)
  let tCtx := Ty.prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .bool (.prod .nat
    (.prod PK (.prod U32 (.prod .nat .nat))))))
  let ctxInitE : Expr aOps (signalParsedT (ℓ := ℓ) (Pt := Pt) ::
      .prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .nat (B 32))) :: Γ) tCtx :=
    .pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (otherE (.fst (.snd .v1)))
      (.pair (.fst (.snd (.snd .v1))) (.pair (.fst (.snd (.fst .v0)))
        (.pair (.fst (.snd (.snd (.fst .v0)))) (.pair (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v0)))))
          (.nat Lck)))))))
  refine (liftSessReE_letE_sessOK
    (Qe := fun _ (c : tCtx.denote) => (∀ e ∈ c.1.take Ls, SnapEntryWF e) ∧ c.2.2.2.2.2.2.2 = Lck)
    (Be := 500000) (liftSessReE_ret_qFree_sessOK ctx (e := ctxInitE) rfl fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨sp0, _ | ⟨⟨snaps0, qb0, t0, w0⟩, ρ0⟩⟩
      let ρ2' : Env (signalParsedT (ℓ := ℓ) (Pt := Pt) ::
        .prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .nat (B 32))) :: Γ) :=
        .cons sp0 (.cons (snaps0, (qb0, (t0, w0))) ρ0)
      have hu := sessPureU32ToNat_ok ctx (.fst (.snd (.snd (.fst .v0)))) ρ2' (Ba := 0) ⟨trivial, le_rfl⟩
      exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, hu.1, hLckFits⟩, ⟨hp2.1.2.1, rfl⟩,
        by have := hu.2; change 0 + (0 + (0 + (0 + (0 + (0 + (exprWork ctx.WD.f _ _ + 0)))))) ≤ 500000
           dsimp only [sOpPure, ρ2'] at this ⊢; omega⟩) (Bb := Ls * (3 * w + 2 ^ 37)) ?_) <~ (by linarith)
  let Δctx : List (Ty sSig) := tCtx :: signalParsedT (ℓ := ℓ) (Pt := Pt) ::
    .prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .nat (B 32))) :: Γ
  let Pctx : Env Δctx → Prop := fun ρ3 =>
    ((P (envTl (envTl (envTl ρ3))) ∧ ((∀ e ∈ (envHd (envTl (envTl ρ3))).1.take Ls, SnapEntryWF e) ∧
      True ∧ True ∧ (envHd (envTl (envTl ρ3))).2.2.2.length ≤ bW)) ∧ True) ∧
      ((∀ e ∈ (envHd ρ3).1.take Ls, SnapEntryWF e) ∧ (envHd ρ3).2.2.2.2.2.2.2 = Lck)
  let Qcand : ∀ {Δ : List (Ty sSig)}, Env Δ → (candT ℓ Pt).denote → Prop :=
    fun _ b => ∀ k d, b = .inr (k, d) → d ≤ Lck
  have hsn0 : ctx.OK Pctx (ctx.lE (.fst .v0 : Expr _ Δctx _))
      (fun _ l => ∀ e ∈ l.take Ls, SnapEntryWF e) 0 :=
    liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 hp3 _ => by
      dsimp only [Δctx] at ρ3; rcases ρ3 with _ | ⟨_, _⟩; exact ⟨trivial, hp3.2.1, le_rfl⟩
  have hk1 := liftSessReE_findSomeOptB_sessOK ctx (Qβ := Qcand) Ls hLsFits hsn0
    (liftSessReE_ret_qFree_sessOK ctx (e := candK1EntryE .v0 (.fst (.snd .v2))
      (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) rfl fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨ev, _ | ⟨acc, _ | ⟨c0, ρ0⟩⟩⟩
      have h := candK1EntryE_pure_ok ctx .v0 (.fst (.snd .v2))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
        (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))) (.cons ev (.cons acc (.cons c0 ρ0)))
        (Lck := Lck) ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
        ⟨trivial, rfl⟩ ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩
      exact ⟨h.1, fun b hb k d hbk => by subst hbk; exact h.2.1 k d hb, h.2.2⟩)
  have hk3 := liftSessReE_findSomeOptB_sessOK ctx (Qβ := Qcand) Ls hLsFits hsn0
    (liftSessReE_ret_qFree_sessOK ctx (e := candK3EntryE .v0 (.fst (.snd (.snd .v2)))
      (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) rfl fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨ev, _ | ⟨acc, _ | ⟨c0, ρ0⟩⟩⟩
      have h := candK3EntryE_pure_ok ctx .v0 (.fst (.snd (.snd .v2)))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))) (.cons ev (.cons acc (.cons c0 ρ0)))
        (Lck := Lck) ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
        ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩
      exact ⟨h.1, fun b hb k d hbk => by subst hbk; exact h.2.1 k d hb, h.2.2⟩)
  have hk2 := liftSessReE_findSomeOptB_sessOK ctx (Qβ := Qcand) Ls hLsFits hsn0
    ((candK2EntryE_sessOK ctx (Lck := Lck) (Γ := snapT ℓ Pt :: .opt (candT ℓ Pt) :: Δctx)
      .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd (.snd (.snd .v2)))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))) rfl rfl rfl rfl rfl rfl
      (fun ρ' hp' _ => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨trivial, hp'.2⟩)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun ρ' hp' _ => by
        dsimp only [Δctx] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
        exact ⟨trivial, Nat.le_of_eq hp'.1.2.2⟩)).conseq (fun _ hp => hp)
      (fun _ _ _ h b hb k d hbk => by subst hbk; exact h k d hb) le_rfl)
  have hk4Cur := liftSessReE_findSomeOptB_sessOK ctx (Qβ := fun _ _ => True) Ls hLsFits hsn0
    (liftSessReE_ret_qFree_sessOK ctx (e := candK4CurE .v0 (.fst (.snd (.snd .v2)))
      (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨ev, _ | ⟨acc, _ | ⟨c0, ρ0⟩⟩⟩
      have h := candK4CurE_pure_ok ctx .v0 (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd .v2))))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.cons ev (.cons acc (.cons c0 ρ0)))
        ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
      exact ⟨h.1, fun _ _ => trivial, h.2⟩)
  have hk4 := liftSessReE_caseOpt_sessOK
    (Q := fun _ (y : Option (candT ℓ Pt).denote) => ∀ b, y = some b → ∀ k d, b = .inr (k, d) → d ≤ Lck)
    (Bbody := 0 + Ls * (2 * w + 2 ^ 34)) hk4Cur
    (liftSessReE_none_sessOK ctx fun _ _ _ h => nomatch h)
    (liftSessReE_findSomeOptB_sessOK ctx (P := fun ρ4 => Pctx (envTl ρ4) ∧ True)
      (XElem := fun _ e => SnapEntryWF e)
      (Qβ := fun _ (b : (candT ℓ Pt).denote) => ∀ k d, b = .inr (k, d) → d ≤ Lck) Ls hLsFits
      (liftSessReE_ret_qFree_sessOK ctx (e := (.fst .v1 : Expr _ (.prod PK BV256 :: Δctx) _)) rfl
        fun ρ4 hp4 _ => by
          dsimp only [Δctx] at ρ4; rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨trivial, hp4.1.2.1, le_rfl⟩)
      ((candK4InnerE_sessOK ctx (Lck := Lck) (Γ := snapT ℓ Pt :: .opt (candT ℓ Pt) :: .prod PK BV256 :: Δctx)
        .v0 (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3)))) (.fst .v2) (.snd .v2)
        (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) rfl rfl rfl rfl rfl rfl rfl
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨trivial, hp'.2⟩)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by
          dsimp only [Δctx] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨trivial, Nat.le_of_eq hp'.1.1.2.2⟩)).conseq (fun _ hp => hp)
        (fun _ _ _ h b hb k d hbk => by subst hbk; exact h k d hb) le_rfl))
  refine (orElseOptE_sessOK ctx (orElseOptE_sessOK ctx (orElseOptE_sessOK ctx hk1 hk3) hk2) hk4).conseq
    (fun _ hp => hp) (fun _ _ _ h k d hy => h (.inr (k, d)) hy k d rfl) ?_
  have hconst : 2 ^ 34 + 2 ^ 34 + (w + 2 ^ 34) + (2 ^ 34 + (2 * w + 2 ^ 34)) ≤ 3 * w + 2 ^ 37 := by
    have : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
    have : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
    linarith
  simp only [Nat.zero_add]
  calc Ls * 2 ^ 34 + Ls * 2 ^ 34 + Ls * (w + 2 ^ 34) + (Ls * 2 ^ 34 + Ls * (2 * w + 2 ^ 34))
      = Ls * (2 ^ 34 + 2 ^ 34 + (w + 2 ^ 34) + (2 ^ 34 + (2 * w + 2 ^ 34))) := by ring
    _ ≤ Ls * (3 * w + 2 ^ 37) := Nat.mul_le_mul_left Ls hconst

private theorem hmacOneE_sessOK (ctx : CCtx) (b : BitVec 8) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (kE : Expr aOps Γ BV256) (hqk : exprNoOp kE = true)
    (hk : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc kE ρ) :
    ctx.OK P (ctx.lE (hmacOneE b kE)) (fun _ _ => True) (w + 2 ^ 20) := by
  dsimp only [hmacOneE, sOpSym]
  refine (liftSessReE_symOp_sessOK ctx (.hmacSha256Op 1) ((1, 256), (1, 10)) (Ba := 250000)
    (liftSessReE_ret_qFree_sessOK ctx (e := .pair kE (sOpPure (.bytesLit 1 [b]) .unit))
      (by dsimp only [sOpPure, sessPureOp, qFree]; rw [qFree_of_exprNoOp _ kE hqk]; rfl)
      fun ρ hp hρ => by
        have hp1 : ((1 : ℕ+) : ℕ) = 1 := rfl
        have hlit := sessPureScalar_ok ctx (.bytesLit 1 [b]) .unit ρ (Ba := 0) ⟨trivial, le_rfl⟩
          (valFitsW_bytes_of_le ctx 1 [b] (by norm_num)) (by scalar_io)
          (by simp only [atomicPureOps, AtomicPureOp.cost, hp1]; norm_num)
        refine ⟨⟨hk ρ hp hρ, hlit.1⟩,
          ⟨sat_bv256 _, ⟨by show ([b].length + 1 - 1) / 1 ≤ 1; norm_num,
            by show (sEnc (.bytes 1) [b]).length ≤ 10; rw [aEnc_bytes_length]; norm_num⟩⟩, ?_⟩
        have hkw := exprWork_of_exprNoOp ctx.WD.f kE hqk ρ; have hlw := hlit.2
        change exprWork ctx.WD.f kE ρ + exprWork ctx.WD.f (sessPureOp (.bytesLit 1 [b]) .unit) ρ ≤
          250000; rw [hkw]; omega)) <~T (by
      have hdom : tyDomBits ((AtomicSymOp.hmacSha256Op 1).dom ℓ Pt) ((1, 256), (1, 10)) = 266 := by
        change 256 + 10 = 266; norm_num
      have hcap : sessOpAnsCap ℓ (.sym (.hmacSha256Op 1)) = 1024 := rfl
      have hb1 : bits 1 = 1 := by decide
      change 250000 + 97 * (24 + 2 * bits 1 + tyDomBits _ _) + 632 * sessOpAnsCap ℓ _ + w + 33630 ≤ _
      rw [hb1, hdom, hcap]; omega)

private theorem candFinishIterC_sessOK (ctx : CCtx) {Kc : ℕ} (hKc : Kc < 2 ^ 64)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (candOptE : Expr aOps Γ (.opt (candT ℓ Pt)))
    {Qc : Env Γ → (candT ℓ Pt).denote → Prop} {Bcand : ℕ}
    (hcand : ctx.OK P (ctx.lE candOptE) (fun ρ y => ∀ c, y = some c → Qc ρ c) Bcand) :
    ctx.OK P (ctx.lC (candFinishIterC (withAtomicSmp I) Kc candOptE))
      (fun _ y => ∀ sd, y = some sd → sd.length = 32)
      (Bcand + (Kc + 1) * (w + 2 ^ 20) + 500000) := by
  have h0 := ctx.fits64 (by norm_num : 0 < 2 ^ 64)
  have h1 := ctx.fits64 (by norm_num : 1 < 2 ^ 64)
  have htoBytes : ∀ {Δ} {PΔ : Env (BV256 :: Δ) → Prop},
      ctx.OK PΔ (ctx.lC (.ret (Γ := BV256 :: Δ) (.some (sOpPure .bv256ToBytes32 .v0))))
        (fun _ y => ∀ sd, y = some sd → sd.length = 32) 250000 := fun {Δ PΔ} =>
    liftSessReC_ret_qFree_sessOK ctx rfl fun ρ' _ _ => by
      rcases ρ' with _ | ⟨kv, ρ0⟩
      have hlen32 : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv).length = 32 := by
        simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]
      have h := sessPureScalar_ok ctx .bv256ToBytes32 .v0 (.cons kv ρ0) (Ba := 0) ⟨trivial, le_rfl⟩
        (valFitsW_bytes_of_le ctx 32 _ (by dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero]; rw [hlen32]; norm_num))
        (by change (BV256 (ℓ := ℓ) (Pt := Pt)).io kv + (B (ℓ := ℓ) (Pt := Pt) 32).io _ ≤ 50
            dsimp only [atomicPureOps, Expr.v0, Expr.eval, Env.get_cons_zero]
            rw [ty_io_bv256, ty_io_bytes, hlen32]; norm_num)
      exact ⟨h.1, fun sd hsd => by
        simp only [sOpPure, eval_sessPureOp, Expr.v0, Expr.eval, atomicSessionOps, atomicFig8Ops,
          ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, Env.get_cons_zero] at hsd
        cases hsd; exact hlen32, h.2⟩
  dsimp only [candFinishIterC]
  refine (liftSessReC_caseOpt_sessOK hcand (Bbody := (Kc + 1) * (w + 2 ^ 20) + 500000)
    (ret_none_sessOK ctx) ?_) <~ (by omega)
  refine (liftSessReC_caseSum_qFree_sessOK (Qa := fun _ (_ : BitVec 256) => True)
    (Qb := fun _ (_ : BitVec 256 × ℕ) => True) (Be := 0) (Bbody := (Kc + 1) * (w + 2 ^ 20) + 500000)
    rfl (liftSessReE_ret_qFree_sessOK ctx (e := (.v0 : Expr _ (candT ℓ Pt :: Γ) (candT ℓ Pt))) rfl
      fun _ _ _ => ⟨trivial, ⟨fun _ _ => trivial, fun _ _ => trivial⟩, le_rfl⟩)
    (htoBytes <~ (by omega)) ?_) <~ (by omega)
  dsimp only [chainSeedIterC]
  refine liftSessReC_bind_sessOK ctx (R := fun _ (_ : BitVec 256) => True)
    (B₁ := (Kc + 1) * (w + 2 ^ 20)) (B₂ := 250000) ?_ htoBytes (by omega)
  refine liftSessReC_bind_sessOK ctx (R := fun _ (_ : BitVec 256 × ℕ) => True)
    (B₁ := Kc * (w + 2 ^ 20)) (B₂ := w + 2 ^ 20)
    (liftSessReC_iter_qFree_sessOK ctx (a := .prod BV256 .nat)
      (Inv := fun _ _ (_ : BitVec 256 × ℕ) => True) (init := .v0) (body := .ret chainCountStepE)
      (Bi := 0) (Bb := w + 2 ^ 20) (ctx.fits64 hKc) rfl (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
      (fun _ _ => by
        let Δstep : List (Ty sSig) := .prod BV256 .nat :: .prod BV256 .nat :: candT ℓ Pt :: Γ
        change ctx.OK _ (ctx.lE (chainCountStepE : Expr _ Δstep _)) _ (w + 2 ^ 20)
        dsimp only [chainCountStepE]
        exact (liftSessReE_ite_sessOK (Bc := 0) (Bbody := w + 2 ^ 20)
          (liftSessReE_ret_qFree_sessOK ctx (e := (.eqN (.snd .v0) (.nat 0) : Expr _ Δstep _)) rfl
            fun _ _ _ => ⟨⟨trivial, h0⟩, trivial, le_rfl⟩)
          (liftSessReE_ret_qFree_sessOK ctx (e := (.v0 : Expr _ Δstep _)) rfl
            fun _ _ _ => ⟨trivial, trivial, Nat.zero_le _⟩)
          ((liftSessReE_pair_sessOK (Ba := w + 2 ^ 20)
            (hmacOneE_sessOK ctx chainKeySeed (.fst .v0 : Expr _ Δstep _) rfl (fun _ _ _ => trivial))
            (Qb := fun _ (_ : ℕ) => True) (Bb := 0)
            (liftSessReE_ret_qFree_sessOK ctx (e := (.sub (.snd .v0) (.nat 1) : Expr _ Δstep _)) rfl
              fun _ _ _ => ⟨⟨trivial, h1⟩, trivial, le_rfl⟩)) <~T (by omega))) <~T (by omega))
      (by omega))
    (hmacOneE_sessOK ctx messageKeySeed (.fst .v0) rfl (fun _ _ _ => trivial))
    (by ring_nf; exact le_rfl)

private theorem knownSeedBAtomicFastC_sessOK (ctx : CCtx) {bW Ls Kc : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hLs : Ls + 1 < 2 ^ 64) (hKc : Kc < 2 ^ 64)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (snapsE : Expr aOps Γ (.list (snapT ℓ Pt)))
    (qBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat) (wE : Expr aOps Γ (B 32)) {Bsn Bq Bt Bw : ℕ}
    (hsn : ctx.OK P (ctx.lE snapsE) (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : ctx.OK P (ctx.lE qBE) (fun _ _ => True) Bq)
    (ht : ctx.OK P (ctx.lE tE) (fun _ _ => True) Bt)
    (hw : ctx.OK P (ctx.lE wE) (fun _ w0 => w0.length ≤ bW) Bw) :
    ctx.OK P (ctx.lC (knownSeedBAtomicFastC (withAtomicSmp I) Ls Kc snapsE qBE tE wE))
      (fun _ y => ∀ sd, y = some sd → sd.length = 32)
      (Bsn + Bq + Bt + Bw + 200 * bW + Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 2 ^ 28) := by
  dsimp only [knownSeedBAtomicFastC]
  exact (candFinishIterC_sessOK ctx hKc _ (Qc := fun _ _ => True)
    ((snapCandFastE_sessOK ctx hbW hLs hKc snapsE qBE tE wE hsn hq ht hw).conseq
      (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) le_rfl)) <~ (by
        have : (2 ^ 27 : ℕ) = 134217728 := by norm_num
        have : (2 ^ 28 : ℕ) = 268435456 := by norm_num
        linarith)

private theorem idKeyAtomLitE_pure_ok (ctx : CCtx) {Γ : List (Ty sSig)} (ik : IdentityKey)
    (ρ : Env Γ) : exprFitsW w sEnc (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K_ml)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) ik) ρ ∧
      exprWork ctx.WD.f (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K_ml)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) ik) ρ ≤ 500000 := by
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  let bs := toU8 ik.publicKey.bytes.toList
  have hbsLen : bs.length = 32 := by rcases ik with ⟨⟨v⟩⟩; simp [bs, toU8]
  have hpbl := sessPureScalar_ok ctx (.pbytesLit 32 bs) .unit ρ (Ba := 0) ⟨trivial, le_rfl⟩
    (by show Fits w (sEnc (.pbytes 32) bs).length; rw [aEnc_pbytes_length, hbsLen]
        exact ctx.fits64 (by norm_num))
    (by simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ops.ioW, PB, Ty.io, atomicSig, AtomicSort.io, hbsLen]; norm_num)
    (by simp only [atomicPureOps, AtomicPureOp.cost, hp32, hbsLen]; norm_num)
  exact sessPureScalar_ok ctx .idKeyOfPbytes (sOpPure (.pbytesLit 32 bs) .unit) ρ (Ba := 250000) hpbl
    (by change Fits w (BitCodec.encode _).length; rw [encode_identityKey_len]; exact ctx.fits64 (by norm_num))
    (by simp only [sOpPure, eval_sessPureOp, Expr.eval, atomicSessionOps, atomicFig8Ops,
          ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
          AtomicPureOp.eval, Ops.ioW, PB, IdKey, Ty.io, atomicSig, AtomicSort.io, hbsLen]; norm_num)

private theorem lPubOpt_pure_ok (ctx : CCtx) {bC : ℕ} (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    {Γ : List (Ty sSig)} (cVE : Expr aOps Γ (wireSaltCtT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (hcV : exprFitsW w sEnc cVE ρ ∧ (cVE.eval ρ).1.1.length ≤ bC ∧ exprWork ctx.WD.f cVE ρ = 0) :
    let e : Expr aOps Γ (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
      eLet cVE (liftFig8Expr (lPubOfExpr ℓ Pt C Dh encPt encT lam .v0))
    exprFitsW w sEnc e ρ ∧
      (∀ lp, e.eval ρ = some lp → lp.2.1.length ≤ bC + 8 ∧ (∀ ad, lp.2.2.2 = some ad → ad.length ≤ bC + 8)) ∧
      exprWork ctx.WD.f e ρ ≤ 300 * bC + 60000000 := by
  intro e
  have hp8 : ((8 : ℕ+) : ℕ) = 8 := rfl
  have hbC0 : Fits w (400 * bC + 2 ^ 31) := lt_of_le_of_lt (by omega) hbC
  let cv0 := cVE.eval ρ; have hserLen : cv0.1.1.length ≤ bC := hcV.2.1
  let ρ2 : Env (wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) :=
    .cons cv0 (.cons cv0 ρ)
  let z8 := List.replicate 8 (0#8); have hz8Len : z8.length = 8 := List.length_replicate
  have hlit8 := sessPureScalar_ok ctx (.bytesLit 8 z8) .unit ρ2 (Ba := 0) ⟨trivial, le_rfl⟩
    (valFitsW_bytes_of_le ctx 8 z8 (by rw [hz8Len]; norm_num))
    (by simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ops.ioW, B, Ty.io, atomicSig, AtomicSort.io, hz8Len]; norm_num)
    (by simp only [atomicPureOps, AtomicPureOp.cost, hp8, hz8Len]; norm_num)
  let appE : Expr aOps (wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) (B 32) :=
    sessPureOp .bytesAppend8 (.pair (.fst (.fst .v0)) (sessPureOp (.bytesLit 8 z8) .unit))
  have happLen : (appE.eval ρ2).length ≤ bC + 8 := by
    dsimp only [appE]
    simp only [eval_sessPureOp, Expr.eval, Expr.v0, atomicSessionOps, atomicFig8Ops,
      ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.eval, ρ2, Env.get]
    rw [List.length_append]; exact Nat.add_le_add hserLen (List.length_take_le 8 z8)
  have happ := sessPureOp_fits_ok ctx .bytesAppend8
    (.pair (.fst (.fst .v0)) (sessPureOp (.bytesLit 8 z8) .unit)) ρ2 (Ba := 250000)
    (Bio := 2 * (bC / 32) + 15) (bio_fits_of_fits400 hbC0 (by omega))
    ⟨⟨trivial, hlit8.1⟩, (Nat.add_le_add (Nat.zero_le 0) hlit8.2).trans (by norm_num)⟩
    (valFitsW_bytes_of_fits hbC0 32 _ happLen)
    (by change (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 8)).io (cv0.1.1, z8) +
          (B (ℓ := ℓ) (Pt := Pt) 32).io (cv0.1.1 ++ z8.take 8) ≤ _
        have : (cv0.1.1 ++ z8.take 8).length ≤ bC + 8 := by
          rw [List.length_append]; exact Nat.add_le_add hserLen (List.length_take_le 8 z8)
        rw [ty_io_prod, ty_io_bytes, ty_io_bytes, ty_io_bytes, hz8Len]; omega)
  have hcostApp : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
  have hsmp := sessPureOp_signalMsgParse_ok ctx (bW := bC + 8) hbC appE ρ2
    (Ba := 100 * bC + 300000) ⟨happ.1, happLen, happ.2.trans (by rw [hcostApp]; omega)⟩
  let smpE := sessPureOp .signalMsgParse appE
  let someBodyE : Expr aOps (signalParsedT (ℓ := ℓ) (Pt := Pt) :: wireSaltCtT (ℓ := ℓ) (Pt := Pt) ::
      wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
    .some (.pair (.snd (.snd (.snd (.fst .v0)))) (.pair (.fst (.snd (.snd .v0)))
      (.pair (.snd .v1) (.snd (.snd (.snd .v0))))))
  have heDef : e = .letE cVE (.letE .v0 (.caseOpt smpE .none someBodyE)) := rfl
  refine ⟨⟨hcV.1, trivial, exprFitsW_caseOpt hsmp.1 (fun _ => trivial)
    (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)⟩, fun lp hlp => ?_, ?_⟩
  · rw [heDef] at hlp
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hlp
    cases hspEq : smpE.eval ρ2 with
    | none => dsimp only [ρ2, cv0] at hspEq; rw [hspEq] at hlp; cases hlp
    | some sp =>
        have hspEq' := hspEq; dsimp only [ρ2, cv0] at hspEq'
        rw [hspEq'] at hlp; dsimp only [someBodyE, Expr.eval, Expr.v0, Expr.v1, Env.get] at hlp
        injection hlp with hlp'; subst hlp'
        obtain ⟨_, hpq, had⟩ := hsmp.2.1 sp hspEq; exact ⟨hpq, had⟩
  · change exprWork ctx.WD.f cVE ρ + (0 + exprWork ctx.WD.f (.caseOpt smpE .none someBodyE) ρ2) ≤ _
    rw [hcV.2.2]
    exact (Nat.zero_add _).le.trans ((Nat.zero_add _).le.trans
      ((exprWork_caseOpt_le (B := 0) (n := .none) hsmp.2.2 (fun _ => le_rfl)
        (fun _ _ => le_rfl)).trans (by omega)))

private theorem kDecryptAtomicPE_sessOK (ctx : CCtx) {bW bC : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    (Ppar : Params Bytes (BitVec 512)) (idA idB : IdentityKey) (B_cap : ℕ) (hBcap : B_cap < 2 ^ 64)
    (haddrAB : ∀ bs, Ppar.addrAB = some bs → bs.length ≤ 36)
    (haddrBA : ∀ bs, Ppar.addrBA = some bs → bs.length ≤ 36) {Γ : List (Ty sSig)}
    {P : Env Γ → Prop} (qBE : Expr aOps Γ .bool) (wE : Expr aOps Γ (B 32))
    (c'E : Expr aOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (seedE : Expr aOps Γ (B 32))
    {Bq Bw Bc' Bsd : ℕ}
    (hq : ctx.OK P (ctx.lE qBE) (fun _ _ => True) Bq)
    (hw : ctx.OK P (ctx.lE wE) (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : ctx.OK P (ctx.lE c'E) (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc')
    (hsd : ctx.OK P (ctx.lE seedE) (fun _ sd => sd.length ≤ 64) Bsd) :
    ctx.OK P (ctx.lE (kDecryptAtomicPE Ppar idA idB B_cap qBE wE c'E seedE))
      (fun _ y => ∀ out, y = some out → out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧
        out.2.2.1.2.1.length ≤ bC + 8 ∧ (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bq + Bw + Bc' + Bsd + 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) := by
  have hBcapFit := ctx.fits64 hBcap
  have hinp := liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hc' hsd))
  dsimp only [kDecryptAtomicPE, eLet]
  refine (liftSessReE_letE_sessOK hinp (Bb := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) ?_) <~ (by omega)
  let t0 := Ty.prod .bool (.prod (B 32) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (B 32)))
  let P1 : Env (t0 :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧ True ∧ (envHd ρ1).2.1.length ≤ bW ∧
    (envHd ρ1).2.2.1.2.2.1.1.length ≤ bC ∧ (envHd ρ1).2.2.2.length ≤ 64
  let lPubOptE : Expr aOps (t0 :: Γ) (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
    eLet (.snd (.snd (.fst (.snd (.snd .v0))))) (liftFig8Expr (lPubOfExpr ℓ Pt C Dh encPt encT lam .v0))
  have hlPub : ctx.OK P1 (ctx.lE lPubOptE)
      (fun _ y => ∀ lp, y = some lp → lp.2.1.length ≤ bC + 8 ∧ (∀ ad, lp.2.2.2 = some ad → ad.length ≤ bC + 8))
      (300 * bC + 60000000) :=
    liftSessReE_ret_qFree_sessOK ctx (e := lPubOptE) rfl fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨inp0, ρ0⟩
      exact lPubOpt_pure_ok ctx hbC (.snd (.snd (.fst (.snd (.snd .v0))))) (.cons inp0 ρ0)
        ⟨trivial, hp1.2.2.2.1, rfl⟩
  have hkDec : ctx.OK P1 (ctx.lE (.caseOpt (sOpPure .signalMsgParse (.fst (.snd .v0))) .none
      (eLet (sOpSym .deriveMsgKeys (.pair (sOpPure .bytesToBv256 (.snd (.snd (.snd .v1))))
          (.pair (sOpPure (.u32Lit 0#32) .unit) (.some (.snd (.snd (.snd (.fst (.snd (.snd .v1))))))))))
        (.ite (.not (sOpSym .signalMsgVerifyMac (.pair (.fst (.snd .v2))
            (.pair (.ite (.fst .v2) (optBytesLitE Ppar.addrAB) (optBytesLitE Ppar.addrBA))
              (.pair (.ite (.fst .v2) (idKeyAtomLitE idA) (idKeyAtomLitE idB))
                (.pair (.ite (.fst .v2) (idKeyAtomLitE idB) (idKeyAtomLitE idA)) (.fst (.snd .v0))))))))
          .none (sOpSym .aes256CbcDec (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd .v1)))))))))
      (fun _ (_ : Option (Plain ℓ)) => True) (2000 * bW + 3 * w + 2 ^ 34 + 2 ^ 27) := by
    refine (liftSessReE_caseOpt_sessOK (Q := fun _ (_ : Option (Plain ℓ)) => True)
      (Qa := fun _ (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) => sp.2.1.length ≤ bW)
      (Be := 200 * bW + 52000000)
      (liftSessReE_ret_qFree_sessOK ctx (e := sOpPure .signalMsgParse (.fst (.snd .v0))) rfl
        fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨inp0, ρ0⟩
          have hs := sessPureOp_signalMsgParse_ok ctx hbW (.fst (.snd .v0)) (.cons inp0 ρ0)
            (Ba := 0) ⟨trivial, hp1.2.2.1, le_rfl⟩
          exact ⟨hs.1, fun sp hsp => (hs.2.1 sp hsp).1, hs.2.2.trans (by omega)⟩)
      (Bbody := 1800 * bW + 3 * w + 2 ^ 34 + 20000000)
      (liftSessReE_none_sessOK ctx fun _ _ => trivial) ?_) <~T (by omega)
    dsimp only [eLet, sOpSym]
    refine (liftSessReE_letE_sessOK (Qe := fun _ (_ : (AtomicSymOp.deriveMsgKeys.cod ℓ Pt).denote) => True)
      (Qb := fun _ (_ : Option (Plain ℓ)) => True) (Be := w + 1500000)
      ((liftSessReE_symOp_sessOK ctx .deriveMsgKeys ((1, 256), ((1, 32), (1, 256))) (Ba := 500000)
        (liftSessReE_ret_qFree_sessOK ctx
          (e := (.pair (sOpPure .bytesToBv256 (.snd (.snd (.snd .v1))))
            (.pair (sOpPure (.u32Lit 0#32) .unit) (.some (.snd (.snd (.snd (.fst (.snd (.snd .v1)))))))) :
            Expr _ (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) (AtomicSymOp.deriveMsgKeys.dom ℓ Pt)))
          rfl fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨sp0, _ | ⟨inp0, ρ0⟩⟩
            have hsdLen : inp0.2.2.2.length ≤ 64 := hp2.1.2.2.2.2
            have hbv := sessPureScalar_ok ctx .bytesToBv256 (.snd (.snd (.snd .v1)))
              (.cons sp0 (.cons inp0 ρ0)) (Ba := 0) ⟨trivial, le_rfl⟩ (valFitsW_bv256 ctx _)
              (by change (B (ℓ := ℓ) (Pt := Pt) 32).io inp0.2.2.2 + (BV256 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
                  rw [ty_io_bytes, ty_io_bv256]; omega)
            have hu32 := sessPureScalar_ok ctx (.u32Lit 0#32) .unit (.cons sp0 (.cons inp0 ρ0))
              (Ba := 0) ⟨trivial, le_rfl⟩ (valFitsW_bv32 ctx _)
            refine ⟨⟨hbv.1, hu32.1, trivial⟩, ⟨sat_bv256 _, sat_u32 _, sat_bv256 _⟩, ?_⟩
            have h1 := hbv.2; have h2 := hu32.2
            change exprWork ctx.WD.f _ _ + (exprWork ctx.WD.f _ _ + 0) ≤ 500000
            dsimp only [sOpPure]; omega)) <~T (by
          have hdom : tyDomBits (AtomicSymOp.deriveMsgKeys.dom ℓ Pt) ((1, 256), ((1, 32), (1, 256))) = 545 := by
            change 256 + (32 + (1 + 256)) = 545; norm_num
          have hcap : sessOpAnsCap ℓ (.sym .deriveMsgKeys) = 1024 := rfl; dsimp only; rw [hdom, hcap]; omega))
      (Bb := 1800 * bW + 2 * w + 2 ^ 34 + 18000000) ?_) <~T (by omega)
    let Γ3 : List (Ty sSig) := AtomicSymOp.deriveMsgKeys.cod ℓ Pt :: signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ
    let vmArg : Expr aOps Γ3 (AtomicSymOp.signalMsgVerifyMac.dom ℓ Pt) :=
      .pair (.fst (.snd .v2)) (.pair (.ite (.fst .v2) (optBytesLitE Ppar.addrAB) (optBytesLitE Ppar.addrBA))
        (.pair (.ite (.fst .v2) (idKeyAtomLitE idA) (idKeyAtomLitE idB))
          (.pair (.ite (.fst .v2) (idKeyAtomLitE idB) (idKeyAtomLitE idA)) (.fst (.snd .v0)))))
    have hoptSat : ∀ (o : Option Bytes), (∀ bs, o = some bs → bs.length ≤ 36) → ∀ ρ3 : Env Γ3,
        let oE : Expr aOps Γ3 (.opt (B 32)) := optBytesLitE o
        exprFitsW w sEnc oE ρ3 ∧ SatE (.opt (B 32)) (2, 330) (oE.eval ρ3) ∧
          exprWork ctx.WD.f oE ρ3 ≤ 250000 := fun o ho ρ3 => by
      have h := optBytesLitE_le36_ok ctx o ho ρ3; refine ⟨h.1, ?_, h.2.2⟩
      cases ho' : (optBytesLitE (Γ := Γ3) o).eval ρ3 with
      | none => exact trivial
      | some bs =>
          have hbs := h.2.1 bs ho'
          exact ⟨by show (bs.length + 32 - 1) / 32 ≤ 2; omega,
            by show (sEnc (.bytes 32) bs).length ≤ 330; rw [aEnc_bytes_length]; omega⟩
    have hvmArg : ctx.OK (fun x : Env Γ3 => (P1 (envTl (envTl x)) ∧ (envHd (envTl x)).2.1.length ≤ bW) ∧ True)
        (ctx.lE vmArg)
        (fun _ va => SatE (AtomicSymOp.signalMsgVerifyMac.dom ℓ Pt)
          ((bW / 32 + 1, 9 * bW + 1), ((2, 330), ((2, 256), ((2, 256), (1, 256))))) va) 1500000 :=
      liftSessReE_ret_qFree_sessOK ctx (e := vmArg)
        (by dsimp only [vmArg]; cases Ppar.addrAB <;> cases Ppar.addrBA <;> rfl) fun ρ3 hp3 _ => by
        have hab := hoptSat _ haddrAB ρ3; have hba := hoptSat _ haddrBA ρ3
        have hidA := idKeyAtomLitE_pure_ok ctx idA ρ3; have hidB := idKeyAtomLitE_pure_ok ctx idB ρ3
        refine ⟨⟨trivial, exprFitsW_ite trivial (fun _ => hab.1) (fun _ => hba.1),
            exprFitsW_ite trivial (fun _ => hidA.1) (fun _ => hidB.1),
            exprFitsW_ite trivial (fun _ => hidB.1) (fun _ => hidA.1), trivial⟩, ?_,
          (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (exprWork_ite_le (B := 250000) (c := .fst .v2)
            (Nat.zero_le 0) hab.2.2 hba.2.2) (Nat.add_le_add (exprWork_ite_le (B := 500000) (c := .fst .v2)
            (Nat.zero_le 0) hidA.2 hidB.2) (Nat.add_le_add (exprWork_ite_le (B := 500000) (c := .fst .v2)
            (Nat.zero_le 0) hidB.2 hidA.2) (Nat.zero_le 0))))).trans (by norm_num)⟩
        dsimp only [Γ3] at ρ3; rcases ρ3 with _ | ⟨dm0, _ | ⟨sp0, _ | ⟨inp0, ρ0⟩⟩⟩
        have hw0Len : inp0.2.1.length ≤ bW := hp3.1.1.2.2.1
        exact ⟨⟨by show (inp0.2.1.length + 32 - 1) / 32 ≤ bW / 32 + 1; omega,
            by show (sEnc (.bytes 32) inp0.2.1).length ≤ 9 * bW + 1; rw [aEnc_bytes_length]; omega⟩,
          expr_ite_eval_cases (t := .opt (B (ℓ := ℓ) (Pt := Pt) 32)) (.fst .v2) _ _
            (.cons dm0 (.cons sp0 (.cons inp0 ρ0))) (SatE (.opt (B 32)) (2, 330))
            (fun _ => hab.2.1) (fun _ => hba.2.1),
          sat_idKey _, sat_idKey _, sat_bv256 _⟩
    refine (liftSessReE_ite_sessOK (Bc := 900 * bW + w + 3000000) (Bbody := 900 * bW + w + 2 ^ 34 + 15000000)
      (liftSessReE_not_sessOK ((liftSessReE_symOp_sessOK ctx .signalMsgVerifyMac
        ((bW / 32 + 1, 9 * bW + 1), ((2, 330), ((2, 256), ((2, 256), (1, 256))))) (Ba := 1500000) hvmArg) <~T (by
          have hdom : tyDomBits (AtomicSymOp.signalMsgVerifyMac.dom ℓ Pt)
            ((bW / 32 + 1, 9 * bW + 1), ((2, 330), ((2, 256), ((2, 256), (1, 256))))) =
            (9 * bW + 1) + (331 + (256 + (256 + 256))) := rfl
          have hcap : sessOpAnsCap ℓ (.sym .signalMsgVerifyMac) = 1024 := rfl
          dsimp only; rw [hdom, hcap]; omega)))
      (liftSessReE_none_sessOK ctx fun _ _ => trivial)
      ((liftSessReE_symOp_sessOK ctx .aes256CbcDec ((1, 256), ((1, 128), (bW / 32 + 1, 9 * bW + 1))) (Ba := 0)
        (liftSessReE_ret_qFree_sessOK ctx (e := .pair (.fst .v0) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd .v1))))
          rfl fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨sp0, _ | ⟨_, _⟩⟩⟩; have hctLen : sp0.2.1.length ≤ bW := hp3.1.2
            exact ⟨⟨trivial, trivial, trivial⟩,
              ⟨sat_bv256 _, ⟨le_rfl, by change (BitCodec.encode _).length ≤ 128; rw [encode_bv_length]⟩,
                ⟨by show (sp0.2.1.length + 32 - 1) / 32 ≤ bW / 32 + 1; omega,
                 by show (sEnc (.bytes 32) sp0.2.1).length ≤ 9 * bW + 1; rw [aEnc_bytes_length]; omega⟩⟩, le_rfl⟩)) <~T
        (by have hdom : tyDomBits (AtomicSymOp.aes256CbcDec.dom ℓ Pt)
              ((1, 256), ((1, 128), (bW / 32 + 1, 9 * bW + 1))) = 256 + (128 + (9 * bW + 1)) := rfl
            have hcap : sessOpAnsCap ℓ (.sym .aes256CbcDec) = 18 * ℓ + 2 ^ 14 := rfl
            have hcapBnd : 632 * (18 * ℓ + 2 ^ 14) ≤ 11400000000 :=
              (Nat.mul_le_mul_left 632 (Nat.add_le_add_right
                (Nat.mul_le_mul_left 18 (Nat.le_of_lt ctx.hℓ)) (2 ^ 14))).trans (by norm_num)
            dsimp only; rw [hdom, hcap]
            have : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
            linarith))) <~T
      (by have : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
          linarith)
  refine (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hlPub hkDec) (Bb := 0) ?_) <~ (by
    have : (2 ^ 27 : ℕ) = 134217728 := by norm_num
    have : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
    have : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
    linarith)
  let finE : Expr aOps (.prod (.opt lpubT) (.opt PlainT) :: t0 :: Γ) (.opt (kDecOutT ℓ Pt)) :=
    .caseOpt (.fst .v0) .none (.caseOpt (.snd .v1) .none (.some (.pair
      (minN (.fst (.fst (.fst (.snd (.snd .v3))))) (.nat B_cap))
      (.pair (minN (.fst (.snd (.fst (.snd (.snd .v3))))) (.nat B_cap)) (.pair .v1 .v0)))))
  exact liftSessReE_ret_qFree_sessOK ctx (e := finE) rfl fun ρ2 hp2 _ =>
    ⟨exprFitsW_caseOpt trivial (fun _ => trivial) fun _ _ =>
        exprFitsW_caseOpt trivial (fun _ => trivial) fun _ _ =>
          ⟨⟨⟨trivial, hBcapFit⟩, exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ => trivial)⟩,
           ⟨⟨trivial, hBcapFit⟩, exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ => trivial)⟩,
           trivial, trivial⟩,
     fun out hout => by
       rcases ρ2 with _ | ⟨⟨_ | lp, _ | pt⟩, _ | ⟨⟨_, _, _, _⟩, _⟩⟩
       · cases hout
       · cases hout
       · cases hout
       · have hlpOk := hp2.2.1 lp rfl
         simp only [finE, Expr.v0, Expr.v1, Expr.v3, Expr.eval, Env.get, minN_eval] at hout
         cases hout; exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, hlpOk.1, hlpOk.2⟩,
     Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f finE rfl ρ2)⟩

private theorem knownSeedDecryptAtomicFastC_impl (ctx : CCtx) {bW bC Ls Kc B_cap : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hKc : Kc < 2 ^ 64) (hBcap : B_cap < 2 ^ 64) (idA idB : IdentityKey)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (snapsE : Expr aOps Γ (.list (snapT ℓ Pt)))
    (qBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat) (wE : Expr aOps Γ (B 32))
    (c'E : Expr aOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {Bsn Bq Bt Bw Bc' : ℕ}
    (hsn : ctx.OK P (ctx.lE snapsE) (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : ctx.OK P (ctx.lE qBE) (fun _ _ => True) Bq)
    (ht : ctx.OK P (ctx.lE tE) (fun _ _ => True) Bt)
    (hw : ctx.OK P (ctx.lE wE) (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : ctx.OK P (ctx.lE c'E) (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc') :
    ctx.OK P (ctx.lC (knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (withAtomicSmp I)
        snapsE qBE tE wE c'E))
      (fun _ y => ∀ decOpt out, y = some decOpt → decOpt = some out →
        out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧ out.2.2.1.2.1.length ≤ bC + 8 ∧
          (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bsn + Bq + Bt + Bw + Bc' + 2200 * bW + 300 * bC +
        Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37) := by
  have hinp := liftSessReE_pair_sessOK hsn (liftSessReE_pair_sessOK hq
    (liftSessReE_pair_sessOK ht (liftSessReE_pair_sessOK hw hc')))
  dsimp only [knownSeedDecryptAtomicFastC]
  refine liftSessReC_bind_sessOK ctx hinp ?_
    (B₂ := 2200 * bW + 300 * bC + Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37)
    (by linarith)
  refine liftSessReC_bind_sessOK ctx
    (knownSeedBAtomicFastC_sessOK ctx hbW hLs hKc
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
      (Bsn := 0) (Bq := 0) (Bt := 0) (Bw := 0)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨_, _⟩; exact ⟨trivial, hp1.2.1, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨_, _⟩; exact ⟨trivial, hp1.2.2.2.2.1, le_rfl⟩))
    (B₂ := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) ?_
    (by have : (2 ^ 28 : ℕ) = 268435456 := by norm_num
        have : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
        have : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
        linarith)
  change ctx.OK _ (ctx.lE (.caseOpt .v0 .none (.some (kDecryptAtomicE idA idB B_cap
    (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2)))) .v0)))) _ _
  exact (liftSessReE_caseOpt_sessOK (Qa := fun _ (sd : Bytes) => sd.length ≤ 64) (Be := 0)
    (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨_, _⟩
      exact ⟨trivial, fun sd hsd => by have := hp2.2 sd hsd; omega, le_rfl⟩)
    (Bbody := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35)
    (liftSessReE_none_sessOK ctx fun _ _ _ _ h => nomatch h)
    ((liftSessReE_some_sessOK (kDecryptAtomicPE_sessOK ctx hbW hbC (paramsV1 C K_ml idA idB)
      idA idB B_cap hBcap (serializedPartyAddresses_len_le_36 .A .B)
      (serializedPartyAddresses_len_le_36 .B .A) (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2))))
      (.snd (.snd (.snd (.snd .v2)))) .v0 (Bq := 0) (Bw := 0) (Bc' := 0) (Bsd := 0)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 _ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨trivial, trivial, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 hp3 _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨trivial, hp3.1.1.2.2.2.2.1, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 hp3 _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨trivial, hp3.1.1.2.2.2.2.2, le_rfl⟩)
      (liftSessReE_ret_qFree_sessOK ctx rfl fun ρ3 hp3 _ => by
        rcases ρ3 with _ | ⟨_, _⟩; exact ⟨trivial, hp3.2, le_rfl⟩))).conseq
      (fun _ hp => hp) (fun _ _ _ hy decOpt out hsome hdec => by
        obtain ⟨_, rfl, hqx⟩ := hy; cases hsome; exact hqx out hdec) (by omega))) <~ (by linarith)

end CryptoSOKImpl

/-! ## §4. Public Exported `SessOK` Wrappers & Frame-Derived Discharges -/

/-- `SimFig8WireSnap.mkPubAtomicC` is definitionally identical (`rfl`) to `mkPubRawAtomicC`. -/
theorem wireSnapMkPubAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (inpE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    {Be : ℕ} (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) inpE)
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
          (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        out.2.2.1.length ≤ 96 ∧ (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 4 * w + 2 ^ 39 + 2 ^ 20) :=
  mkPubRawAtomicC_sessOK ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩ inpE he

/-- Polymorphic `SessOK` for `mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE`. -/
theorem mkPubAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (sBaseE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (simBaseT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .bool)
    (rqE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ BV512)
    (pnE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ U32) {Bs Bq Br Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) sBaseE)
      (fun _ sb => sb.2.1.1.length ≤ 3600000 ∧ sb.2.1.2.length ≤ 3600000) Bs)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
    (hr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) rqE) (fun _ _ => True) Br)
    (hp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) pnE) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        out.2.2.1.length ≤ 96 ∧ (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Bs + Bq + Br + Bp + 4 * w + 2 ^ 39 + 2 ^ 21) :=
  mkPubAtomicC_impl ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩ idA idB sBaseE qBE rqE pnE hs hq hr hp

/-- Environment-parametric `SessOK` for `parseRecvAtomicC (withAtomicSmp I) idA idB Bc qBE pqE wE`
tracking `Pw ρ w0`. -/
theorem parseRecvAtomicC_pw_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {Pw : Env Γ → Bytes → Prop}
    (qBE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .bool)
    (pqE wE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (B 32))
    {Bq Bpq Bw : ℕ}
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
    (hpq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) pqE)
      (fun _ pq => pq.length ≤ 3600000) Bpq)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) wE)
      (fun ρ w0 => w0.length ≤ bW ∧ Pw ρ w0) Bw) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (parseRecvAtomicC (withAtomicSmp I) idA idB Bc qBE pqE wE))
      (fun ρ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.1 ≤ Bc ∧
        Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) out.2.2.2.1 ∧ out.2.2.2.2.1 ≤ 2 ^ 32 ∧
        (∃ w0, Pw ρ w0 ∧ out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (Bq + Bpq + Bw + 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) :=
  (parseRecvRawAtomicC_pw_impl ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩ hbW idA idB Bc hBc
    (.pair qBE (.pair pqE wE))
    ((liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hpq hw)).conseq
      (fun _ hp => hp) (fun _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl)) <~ (by omega)

/-- Polymorphic `SessOK` for
`knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (withAtomicSmp I) snapsE qBE tE wE c'E`. -/
theorem knownSeedDecryptAtomicFastC_sessOK {ℓ w bW bC Ls Kc B_cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hKc : Kc < 2 ^ 64) (hBcap : B_cap < 2 ^ 64)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (snapsE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .bool)
    (tE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .nat)
    (wE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (B 32))
    (c'E : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {Bsn Bq Bt Bw Bc' : ℕ}
    (hsn : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) snapsE)
      (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
    (ht : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) tE) (fun _ _ => True) Bt)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) wE)
      (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc') :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (withAtomicSmp I) snapsE qBE tE wE c'E))
      (fun _ y => ∀ decOpt out, y = some decOpt → decOpt = some out →
        out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧ out.2.2.1.2.1.length ≤ bC + 8 ∧
          (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bsn + Bq + Bt + Bw + Bc' + 2200 * bW + 300 * bC +
        Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37) :=
  knownSeedDecryptAtomicFastC_impl ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩
    hbW hbC hLs hKc hBcap idA idB snapsE qBE tE wE c'E hsn hq ht hw hc'

section RegimeBDischargeAndWitness

open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E (ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj outerPrimCap)

/-- Frame-bound discharge for `pq.length ≤ 3600000`. -/
theorem pq_len_le_3600000_of_sat_pqShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6)
    (pq : Bytes) (hpq : Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) :
    pq.length ≤ 3600000 := by
  have hbits : (aEnc ℓ Pt (.bytes 32) pq).length ≤ outerPrimCap ℓ := hpq.2
  rw [aEnc_bytes_length] at hbits; dsimp only [outerPrimCap] at hbits
  have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
  omega

/-- Frame-bound discharge for `Fits w (400 * bW + 2 ^ 31)` and `Fits w (400 * (bC + 8) + 2 ^ 31)`. -/
theorem fits_wire_of_ramWidthOK {ℓ w n qep q : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (400 * (L_inj ℓ n + 8) + 2 ^ 31) ∧ Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31) := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hRatch : 921600000 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN; rw [show maxForwardJumps = 25000 from rfl]
    have hqSq : 9 ≤ (q + 2 + 1) ^ 2 := by
      have hq3 : 3 ≤ q + 2 + 1 := by omega
      simpa [Nat.pow_two] using Nat.mul_le_mul hq3 hq3
    exact (by norm_num : 921600000 ≤ (4096 * 9) * 25000).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hqSq) (Nat.le_add_right _ _))
  have hIo : 3072 * (n + 1) ≤ ramQueryIOK * ((q + 2 + 1) * (n + 1)) := by
    dsimp only [ramQueryIOK]
    exact (by omega : 3072 * (n + 1) ≤ 1024 * (3 * (n + 1))).trans
      (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_right (n + 1) (by omega)))
  have hTimeGe : 65536 * 921600000 + 3072 * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramTime0
    have hCostGe : ratchetCostBudgetN (q + 2) (qep + 1) ≤ ratchetCostBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.spkHopBudgetN q qep ℓ +
        CryptoVerification.E2E.spkLeakRedUBudgetN q :=
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 65536 (hRatch.trans hCostGe)) hIo).trans
      (Nat.le_add_right _ _)
  have hBaseLe : 2 * sessionRAMTimeMax ℓ qep q n + n + 1 ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hConstLe : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 2 * (65536 * 921600000) := by
    dsimp only [L_honest]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt hℓ)) (2 ^ 22)) 8))
      (2 ^ 31)).trans (by norm_num)
  have hSlopeLe : 400 * (n / 9) ≤ 2 * (3072 * (n + 1)) + n + 1 := by
    have := Nat.div_le_self n 9; omega
  have hInjLe : 400 * (L_inj ℓ n + 8) + 2 ^ 31 ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 := by
    rw [show 400 * (L_inj ℓ n + 8) + 2 ^ 31 = 400 * (n / 9) + (400 * (L_honest ℓ + 8) + 2 ^ 31) by
      dsimp only [L_inj]; ring]
    calc 400 * (n / 9) + (400 * (L_honest ℓ + 8) + 2 ^ 31)
        ≤ (2 * (3072 * (n + 1)) + n + 1) + 2 * (65536 * 921600000) := Nat.add_le_add hSlopeLe hConstLe
      _ = 2 * (65536 * 921600000 + 3072 * (n + 1)) + n + 1 := by ring
      _ ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hTimeGe) n) 1
  have hHonLe : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 400 * (L_inj ℓ n + 8) + 2 ^ 31 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.add_le_add_right
      (Nat.le_add_left (L_honest ℓ) (n / 9)) 8)) (2 ^ 31)
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  exact ⟨lt_of_le_of_lt (hInjLe.trans hBaseLe) hp, lt_of_le_of_lt (hHonLe.trans (hInjLe.trans hBaseLe)) hp⟩

end RegimeBDischargeAndWitness

end Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
