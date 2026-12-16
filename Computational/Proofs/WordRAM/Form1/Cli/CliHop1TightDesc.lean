/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`cliHop1Transducer`, `CliHop1PhaseResidual` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
-- proof-setup: allow-public-import (`cliHop1QueryCodecSpecTotal` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlineScalarOps
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-! # Sharp Raw Description-Bit Bounds for Hop-1 CLI Adapter (`CliHop1TightDesc`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc

open OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow natToBits)
open _root_.MainSecurity.BitCodec (encode)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery bhCtlUnStart e2eBhAdapterCodec e2eBhAdapterIface
  wireWhisper)
open CryptoVerification.E2E.RAM (BhCliG BhG)
open CryptoVerification.E2E.Costed (e2eAdapterIface e2eAdapterOps e2eSig keyIndQT keyIndRT sidT)
open _root_.ReductionDsl (AtomicPureOp B Comp CostedReduction E2EAdapterTag E2ESessionTag Expr FinT
  Iface Ops PB PU32 PlainT Sig Ty atomicAdapterOps atomicCurveCheckOps atomicPureOps atomicSig bits
  bundleT dhSecretsT drKeyT hdrT recvResultT)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterCodecHom adapterIfaceHom adapterOpsHom
  mapComp mapCostedReduction mapTy ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterStateTy cliAdapterTrArm cliAliceUpdateStateExpr cliBobUpdateStateExpr
  cliToModelAdapterProg drvMirrorTy opkOkPredExpr sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (capOkBytesExpr cliQuery initRegIdExpr
  isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC
  astExprM)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (astCompM_compLitWSpec
  astCompM_compNodesSpec astCompM_compOpWSpec astCompM_compUnInl astCompM_congr_noSamples_ops
  astCompM_inlR astCompM_liftC_of_untabled_noSamples astCompM_mapComp castCompCtx_eq_self
  compLitWSpec compNodesSpec compOpWSpec compOps_mono noSamples_compUnInl noSamples_inlR
  noSamples_liftC_of_untabled noSamples_reSampC pullSpecInlOp pullSpecInlR pullSpecWithOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExtWOp compOpW compileComp_genW_op
  exprOpW genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compBlobEq? compLitAllTbl
  compLitK compMFTbl compMFTbl0 compMFTbl0_bnd compMFTblX compPreKeyTbl compSz compSz_wrapPreKey_ge
  compSz_wrapWhisper_ge)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampW anyMLen
  concreteExtCodeC concreteExtCodeC_extWC findMLen)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (capK)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl
  atomicCheckShortCtTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  genW_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl atomicFinValTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl
  atomicFixedLitTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (atomicParsePreKeyTbl
  atomicParsePreKeyTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (atomicPartneredInnerTbl
  atomicPartneredInnerTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl
  atomicSplitWhisperTbl_bnd22)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd orElse_some)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl atomicWordTbl_genW
  atomicWordTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarEqTbl
  atomicScalarEq? atomicScalarTbl atomicScalarTbl_genW atomicScalarTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl
  atomicWrapPreKeyTbl_bnd genW_wrapPreKey preKeyCap wrapPreKeyOp)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl
  atomicWrapWhisperTbl_bnd genW_wrap_small wrapOp wrapWhisperWireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navSteps)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (bits_capK_le_w)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (atomicPureBlobEq?)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (NoSamples adapterCompileIfaceR
  cliAdapterHop1PureSat e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1ExtraTbl
  noSamples_cliAdapterHop1Atomic pureAdapterRedOf redOps_isInl_cliAdapterHop1Atomic
  withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodeTotal_queryW cliHop1QueryCodecSpecTotal ctlClampDesLen rrClampDesLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliSessIdxSer)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_opk_on M_send_on M_spk_on
  cliAdapterHop1Prog cliAdapterHop1Handle cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch
  guardPromoteHop1Expr stepBaseMirrorHop1Expr)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS aFrameK compIdxFlatArm
  keyIndChalSer keyIndRespChain keyIndRespDesLen keyIndRespLay ndesStaticLen ndes_len_eq_static
  ntagStaticLen optBaseTailDesLen ptWidth sLayK sLayKDesLen sidChalSer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (atomicLitTbl_opSize_bounds
  compMFTbl_bnd_29322)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl
  compFullEMF compFullTbl compOpSizeCap compUnInl)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.Code (cpFrameLen)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserOpt nserPrefixed nserProd nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer)

local notation "AtS" ℓ:max => atomicSig ℓ X25519Pt
local notation "AtO" ℓ:max => atomicPureOps ℓ X25519Pt
local notation "E2EO" ℓ:max => e2eAdapterOps ℓ x25519DecT x25519EncT
local notation "E2EI" S:max ℓ:max => e2eAdapterIface S ℓ BHDRCtlQuery.startDR
local notation "AIf" S:max ℓ:max w:max h:max => adapterCompileIfaceR S ℓ w h
local notation "AIfW" S:max ℓ:max w:max hw:max => adapterCompileIfaceR S ℓ w (hwPos hw)
local notation "HProg" S:max ℓ:max b:max q:max => cliAdapterHop1Prog S ℓ b q x25519DecT x25519EncT

/-! ## §1. Tight Per-Op Length & Wide-Bit Bounds on `hop1EMF ℓ w` -/

section TightOpBounds

/-- Tight per-op instruction-length overhead on `hop1EMF ℓ w`. -/
@[expose] def hop1OpLen : AtomicPureOp → ℕ
  | .encodeSessionRecord => 4171
  | .wrapPreKeyWire => 1060
  | .parsePreKeyWire => 539
  | .partneredInnerBytes => 505
  | .wrapWhisperWire => 85
  | .splitWhisperWire => 83
  | .finVal _ => 59
  | .u32Lit _ => 30
  | .bytesLen _ => 13
  | .u32OfNat | .pu32OfNat => 16
  | .checkShortCiphertext => 37
  | .finEq _ | .pbytesEq _ _ | .pu32Eq | .pu32ToNat => 48
  | o => 8196 + o.opSize

/-- Tight per-op wide-bit charge at `N = 2 ^ 193` on `hop1EMF ℓ w`. -/
@[expose] def hop1OpW : AtomicPureOp → ℕ
  | .encodeSessionRecord => 0
  | .wrapPreKeyWire => 386
  | .parsePreKeyWire => 1000
  | .partneredInnerBytes => 1000
  | .wrapWhisperWire => 386
  | .splitWhisperWire => 22
  | .finVal _ => 0
  | .u32Lit _ => 1540
  | .bytesLen _ | .checkShortCiphertext => 0
  | .u32OfNat | .pu32OfNat | .finEq _ | .pbytesEq _ _ | .pu32Eq | .pu32ToNat => 16
  | o => 29322 + 54 * o.opSize

private theorem hop1FullTbl_cases (ℓ w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (AtO ℓ) o)
    (h : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io) :
    (compMFTbl ℓ X25519Pt w o = some io ∨
      atomicLitTbl ℓ X25519Pt w compOpSizeCap o = some io) ∨
    hop1ExtraTbl ℓ X25519Pt w o = some io :=
  (orElse_some h).elim (fun hb => Or.inl (orElse_some hb)) Or.inr

private theorem hop1FullTbl_eq_compMFTbl (ℓ w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (AtO ℓ) o)
    (h : compMFTbl ℓ X25519Pt w o = some io) :
    compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := by
  simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h]

local macro "mftbl0_none" h:ident : tactic =>
  `(tactic| (revert $h; simp [compMFTbl0, InlineTbl.orElse, compBlobEqTbl, blobEqTbl, compBlobEq?,
    atomicPureBlobEq?, atomicL1bTbl, atomicWordTbl, atomicScalarTbl, atomicScalarEqTbl,
    atomicScalarEq?, atomicScalarWordTbl]))

private theorem hop1FullTbl_sub_len_and_genW (ℓ w N : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN511 : 511 ≤ N) (hwN : w ≤ N) (h9ell : 9 * ℓ + 2 ≤ N) (o : AtomicPureOp) :
    (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o) ∧
    (∀ ga la ra La, GenW N ga la ra La →
      GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1OpW o + La)) := by
  have hN15 : 15 ≤ N := by omega
  have hMF := compMFTbl_bnd_29322 ℓ X25519Pt w hw hw192 hN511 hwN h9ell
  have hLoopW := loopBase_extWOp (AtO ℓ) (N := N) hN15 hop1OpW
  let Goal := (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o) ∧
    (∀ ga la ra La, GenW N ga la ra La →
      GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1OpW o + La))
  have ofFull : ∀ {io : InlineOp (AtO ℓ) o},
      compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io →
      (∀ la, io.len la ≤ la + hop1OpLen o) →
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N (io.code ga la) (io.len la) (io.req ra) (hop1OpW o + La)) → Goal := by
    intro io hFull hL hG
    dsimp only [Goal, hop1EMF, compFullEMF, inlineE, withInlineE]
    rw [hFull]; exact ⟨hL, hG⟩
  have hMFTbl0 : ∀ {o' : AtomicPureOp} (io : InlineOp (AtO ℓ) o'),
      compMFTbl0 ℓ X25519Pt w o' = some io →
      compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o' = some io := fun io h =>
    hop1FullTbl_eq_compMFTbl ℓ w _ io (by simp only [compMFTbl, InlineTbl.orElse, h])
  have hOrL : ∀ {t₁ t₂ : InlineTbl (AtO ℓ)} {o' : AtomicPureOp}
      {io : InlineOp (AtO ℓ) o'},
      t₁ o' = some io → (t₁.orElse t₂) o' = some io := fun h => by simp only [InlineTbl.orElse, h]
  have hOrR : ∀ {t₁ t₂ : InlineTbl (AtO ℓ)} {o' : AtomicPureOp}
      {io : InlineOp (AtO ℓ) o'},
      t₁ o' = none → t₂ o' = some io → (t₁.orElse t₂) o' = some io :=
    fun h1 h2 => by simp only [InlineTbl.orElse, h1, h2]
  have hMFTblX : ∀ {io : InlineOp (AtO ℓ) o},
      compMFTbl0 ℓ X25519Pt w o = none → compLitAllTbl ℓ X25519Pt w o = none →
      compMFTblX ℓ X25519Pt w o = some io →
      compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := fun h0 h1 hX =>
    hop1FullTbl_eq_compMFTbl ℓ w _ _ (by simp only [compMFTbl, InlineTbl.orElse, h0, h1, hX])
  have hR5 : ∀ {t₁ t₂ t₃ t₄ t₅ t₆ : InlineTbl (AtO ℓ)} {io : InlineOp (AtO ℓ) o},
      t₁ o = none → t₂ o = none → t₃ o = none → t₄ o = none → t₅ o = none → t₆ o = some io →
      (t₁.orElse (t₂.orElse (t₃.orElse (t₄.orElse (t₅.orElse t₆))))) o = some io :=
    fun h1 h2 h3 h4 h5 h6 => hOrR h1 (hOrR h2 (hOrR h3 (hOrR h4 (hOrR h5 h6))))
  have hBnd : ∀ {t : InlineTbl (AtO ℓ)} {io X R cL} {W : AtomicPureOp → ℕ},
      t o = some io → compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io →
      TblBnd t X R cL N W → cL ≤ hop1OpLen o → W o ≤ hop1OpW o → Goal :=
    fun hS hF hb hL hW => ofFull hF (fun la => (hb.len_le _ _ hS la).trans (by omega))
      (fun ga la ra La hA => genW_mono_L (hb.genW _ _ hS ga la ra La hA) (by omega))
  have hFallback : (4221 ≤ hop1OpLen o ∧ 14 + o.opSize ≤ hop1OpLen o) →
      (29322 ≤ hop1OpW o ∧ 10 + 54 * o.opSize ≤ hop1OpW o) → o ≠ .encodeSessionRecord →
      Goal := by
    intro hL hW hNotEnc
    dsimp only [Goal, hop1EMF, compFullEMF, inlineE, withInlineE]
    cases h : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o with
    | none => exact ⟨fun la => Nat.le_add_right la _, fun ga la ra La hA => hLoopW.op o ga la ra La hA⟩
    | some io =>
      rcases hop1FullTbl_cases ℓ w o io h with (hm | hl) | he
      · exact ⟨fun la => le_trans (hMF.len_le o io hm la) (by omega),
          fun ga la ra La hA => genW_mono_L (hMF.genW o io hm ga la ra La hA) (by omega)⟩
      · have hb := (atomicLitTbl_opSize_bounds ℓ X25519Pt w compOpSizeCap hw hN15 o io hl).2
        have hsz : (AtO ℓ).opSize o = o.opSize := rfl
        exact ⟨fun la => le_trans (hb.1 la) (by omega),
          fun ga la ra La hA => genW_mono_L (hb.2 ga la ra La hA) (by omega)⟩
      · simp only [hop1ExtraTbl, hNotEnc, ↓reduceDIte] at he; cases he
  cases o with
  | encodeSessionRecord =>
    have h1 : compMFTbl ℓ X25519Pt w .encodeSessionRecord = none := rfl
    have h2 : atomicLitTbl ℓ X25519Pt w compOpSizeCap .encodeSessionRecord = none := rfl
    refine ofFull (io := encodeSessionRecordOp ℓ X25519Pt w)
      (by simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h1, h2, hop1ExtraTbl, ↓reduceDIte])
      (fun _ => le_rfl)
      (fun ga la ra La hA => genW_mono_L (genW_encodeSessionRecord (N := N) (w := w)
        hN15 hwN ga la ra La hA) (by dsimp only [hop1OpW]; omega))
  | wrapPreKeyWire =>
    cases hSub : atomicWrapPreKeyTbl ℓ X25519Pt w .wrapPreKeyWire with
    | none => simp [atomicWrapPreKeyTbl] at hSub
    | some io =>
      have hEqIo : io = wrapPreKeyOp ℓ X25519Pt w := by simp [atomicWrapPreKeyTbl] at hSub; exact hSub.symm
      subst hEqIo
      have hb := atomicWrapPreKeyTbl_bnd ℓ X25519Pt w hw hN15 hwN (compSz ℓ X25519Pt w) (compSz_wrapPreKey_ge ℓ X25519Pt w)
      have hbk : bits (capK w (preKeyCap ℓ)) ≤ 192 := (bits_capK_le_w (by omega)).trans hw192
      exact ofFull (hMFTblX rfl rfl (hOrL (hR5 rfl rfl rfl rfl rfl (hR5 rfl rfl rfl rfl rfl (hOrL hSub)))))
        (fun la => hb.len_le _ _ hSub la)
        (fun ga la ra La hA => genW_mono_L (genW_wrapPreKey (N := N) hw hN15 hwN ga la ra La hA) (by dsimp only [hop1OpW]; omega))
  | parsePreKeyWire =>
    cases hSub : atomicParsePreKeyTbl ℓ X25519Pt w .parsePreKeyWire with
    | none => simp [atomicParsePreKeyTbl] at hSub
    | some io =>
      exact hBnd hSub (hMFTblX rfl rfl (hOrL (hR5 rfl rfl rfl rfl rfl (hR5 rfl rfl rfl rfl rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrL hSub))))))))
        (atomicParsePreKeyTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)) le_rfl (by dsimp [hop1OpW]; omega)
  | partneredInnerBytes =>
    cases hSub : atomicPartneredInnerTbl ℓ X25519Pt w .partneredInnerBytes with
    | none => simp [atomicPartneredInnerTbl] at hSub
    | some io =>
      exact hBnd hSub (hMFTblX rfl rfl (hOrL (hR5 rfl rfl rfl rfl rfl (hR5 rfl rfl rfl rfl rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrL hSub)))))))))
        (atomicPartneredInnerTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)) le_rfl (by dsimp [hop1OpW]; omega)
  | wrapWhisperWire =>
    cases hSub : atomicWrapWhisperTbl ℓ X25519Pt w .wrapWhisperWire with
    | none => simp [atomicWrapWhisperTbl] at hSub
    | some io =>
      have hEqIo : io = wrapOp w (wrapWhisperWireSpec ℓ X25519Pt) := by simp [atomicWrapWhisperTbl] at hSub; exact hSub.symm
      subst hEqIo
      have hb := atomicWrapWhisperTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (compSz_wrapWhisper_ge ℓ X25519Pt w)
      have hbk : bits (capK w (wrapWhisperWireSpec ℓ X25519Pt).k) ≤ 192 := (bits_capK_le_w (by omega)).trans hw192
      exact ofFull (hMFTblX rfl rfl (hOrL (hR5 rfl rfl rfl rfl rfl (hOrR rfl (hOrR rfl (hOrL hSub))))))
        (fun la => hb.len_le _ _ hSub la)
        (fun ga la ra La hA => genW_mono_L (genW_wrap_small (N := N) hN15 hwN (by show 1 + 2 * wireWhisper.toNat ≤ 15; decide) ga la ra La hA)
          (by dsimp only [wrapWhisperWireSpec, hop1OpW] at hbk ⊢; omega))
  | splitWhisperWire =>
    cases hSub : atomicSplitWhisperTbl ℓ X25519Pt w .splitWhisperWire with
    | none => simp [atomicSplitWhisperTbl] at hSub
    | some io =>
      exact hBnd hSub (hMFTblX rfl rfl (hOrL (hR5 rfl rfl rfl rfl rfl (hOrL hSub))))
        (atomicSplitWhisperTbl_bnd22 ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)) le_rfl (by dsimp [hop1OpW]; omega)
  | finVal n =>
    cases hSub : atomicFinValTbl ℓ X25519Pt w (.finVal n) with
    | none => simp [atomicFinValTbl] at hSub
    | some io =>
      have h0 : compMFTbl0 ℓ X25519Pt w (.finVal n) = none := rfl
      have h1 : compLitAllTbl ℓ X25519Pt w (.finVal n) = none := rfl
      exact hBnd hSub (hop1FullTbl_eq_compMFTbl ℓ w _ _
          (by simp only [compMFTbl, compMFTblX, InlineTbl.orElse, h0, h1, hSub]))
        (atomicFinValTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ _ => le_rfl))
        le_rfl (by dsimp [hop1OpW]; omega)
  | u32Lit v =>
    cases hSub : atomicFixedLitTbl ℓ X25519Pt w (.u32Lit v) with
    | none =>
      simp [atomicFixedLitTbl] at hSub
      have hpow : 32 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw)
      omega
    | some io =>
      have h0 : compMFTbl0 ℓ X25519Pt w (.u32Lit v) = none := rfl
      have h1 : atomicLitTbl ℓ X25519Pt w compLitK (.u32Lit v) = none := rfl
      exact hBnd hSub (hop1FullTbl_eq_compMFTbl ℓ w _ _
          (by simp only [compMFTbl, compLitAllTbl, InlineTbl.orElse, h0, h1, hSub]))
        (atomicFixedLitTbl_bnd ℓ X25519Pt w hw hN15 (compSz ℓ X25519Pt w))
        le_rfl (by dsimp [hop1OpW]; omega)
  | bytesLen m =>
    cases hSub : atomicWordTbl ℓ X25519Pt w (.bytesLen m) with
    | none => simp [atomicWordTbl] at hSub
    | some io =>
      have h0 : compBlobEqTbl ℓ X25519Pt w (.bytesLen m) = none := rfl
      exact ofFull (hMFTbl0 io (by simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, hSub]))
        (fun la => atomicWordTbl_len_le ℓ X25519Pt w _ _ hSub la)
        (fun ga la ra La hA => genW_mono_L (atomicWordTbl_genW ℓ X25519Pt w hN15 _ _ hSub ga la ra La hA)
          (by dsimp only [hop1OpW]; omega))
  | u32OfNat | pu32OfNat =>
    have hSc : ∀ {o' : AtomicPureOp} {io : InlineOp (AtO ℓ) o'},
        compBlobEqTbl ℓ X25519Pt w o' = none → atomicWordTbl ℓ X25519Pt w o' = none →
        atomicScalarTbl ℓ X25519Pt o' = some io → (∀ la, io.len la ≤ la + hop1OpLen o') →
        16 ≤ hop1OpW o' →
        (∀ la, (hop1EMF ℓ w).opLen o' la ≤ la + hop1OpLen o') ∧
        (∀ ga la ra La, GenW N ga la ra La →
          GenW N ((hop1EMF ℓ w).op o' ga la) ((hop1EMF ℓ w).opLen o' la)
            ((hop1EMF ℓ w).opReq o' ra) (hop1OpW o' + La)) := by
      intro o' io h0 h1 hSub hL hW
      have hFull := hMFTbl0 io (by simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, h1, hSub])
      dsimp only [hop1EMF, compFullEMF, inlineE, withInlineE]; rw [hFull]
      exact ⟨hL, fun ga la ra La hA => genW_mono_L (atomicScalarTbl_genW ℓ X25519Pt hN15 _ _ hSub ga la ra La hA) (by omega)⟩
    first
    | (cases hSub : atomicScalarTbl ℓ X25519Pt .u32OfNat with
       | none => simp [atomicScalarTbl] at hSub
       | some io => exact hSc rfl rfl hSub (fun la => atomicScalarTbl_len_le ℓ X25519Pt _ _ hSub la) (by decide))
    | (cases hSub : atomicScalarTbl ℓ X25519Pt .pu32OfNat with
       | none => simp [atomicScalarTbl] at hSub
       | some io => exact hSc rfl rfl hSub (fun la => atomicScalarTbl_len_le ℓ X25519Pt _ _ hSub la) (by decide))
  | checkShortCiphertext =>
    cases hSub : atomicCheckShortCtTbl ℓ X25519Pt .checkShortCiphertext with
    | none => simp [atomicCheckShortCtTbl] at hSub
    | some io =>
      have h0 : compBlobEqTbl ℓ X25519Pt w .checkShortCiphertext = none := rfl
      have h1 : atomicL1bTbl ℓ X25519Pt w .checkShortCiphertext = none := rfl
      have h2 : atomicScalarWordTbl ℓ X25519Pt w .checkShortCiphertext = none := rfl
      exact hBnd hSub (hMFTbl0 io (by simp only [compMFTbl0, InlineTbl.orElse, h0, h1, h2, hSub]))
        (atomicCheckShortCtTbl_bnd ℓ X25519Pt hN15 (compSz ℓ X25519Pt w))
        le_rfl (by dsimp [hop1OpW]; omega)
  | finEq m =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w (.finEq m) with
    | none => mftbl0_none hT0
    | some io => exact hBnd hT0 (hMFTbl0 io hT0) (compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN) le_rfl le_rfl
  | pbytesEq m₁ m₂ =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w (.pbytesEq m₁ m₂) with
    | none => mftbl0_none hT0
    | some io => exact hBnd hT0 (hMFTbl0 io hT0) (compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN) le_rfl le_rfl
  | pu32Eq =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w .pu32Eq with
    | none => mftbl0_none hT0
    | some io => exact hBnd hT0 (hMFTbl0 io hT0) (compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN) le_rfl le_rfl
  | pu32ToNat =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w .pu32ToNat with
    | none => mftbl0_none hT0
    | some io => exact hBnd hT0 (hMFTbl0 io hT0) (compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN) le_rfl le_rfl
  | _ =>
    exact hFallback ⟨by dsimp [hop1OpLen]; omega, by dsimp [hop1OpLen]; omega⟩
      ⟨by dsimp [hop1OpW]; omega, by dsimp [hop1OpW]; omega⟩ (by intro h; cases h)

theorem hop1EMF_opLen_le (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (h9ell : 9 * ℓ + 2 ≤ 2 ^ 193) (o : AtomicPureOp) (la : ℕ) :
    (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o :=
  (hop1FullTbl_sub_len_and_genW ℓ w (2 ^ 193) hw hw192 (by norm_num) (hw192.trans (by norm_num))
    h9ell o).1 la

theorem hop1EMF_extWOp_N (ℓ w N : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN511 : 511 ≤ N) (hwN : w ≤ N) (h9ell : 9 * ℓ + 2 ≤ N) :
    ExtWOp N hop1OpW (hop1EMF ℓ w) :=
  let hLoopW := loopBase_extWOp (AtO ℓ) (N := N) (by omega) hop1OpW
  ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o ga la ra La hA =>
    (hop1FullTbl_sub_len_and_genW ℓ w N hw hw192 hN511 hwN h9ell o).2 ga la ra La hA⟩

theorem hop1EMF_extWOp_27 (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    ExtWOp (2 ^ 27) hop1OpW (hop1EMF ℓ w) :=
  hop1EMF_extWOp_N ℓ w (2 ^ 27) hw hw192 (by norm_num) (hw192.trans (by norm_num)) (by omega)

theorem cliHop1QueryCodeTotal_queryW_27 (S : Setup) {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) :
    QueryW (2 ^ 27) (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc :=
  cliHop1QueryCodeTotal_queryW (hwFour hwWin) (by norm_num) (by have := hwWin.2; omega)
    (by omega) (by omega)

end TightOpBounds

/-! ## §2. Exact Per-Tag Query Lengths & `QueryW (2 ^ 27)` on `cliHop1QueryCodeTotal` -/

section TightQueryBounds

/-- Exact `lQ g + 6` per active `E2EAdapterTag` for `cliHop1QueryCodeTotal`. -/
@[expose] def hop1E2ETagLen : E2EAdapterTag → ℕ
  | .ki => 10800 | .ctl => 862 | .tr => 393 | .ch => 433 | .dl => 594 | .ij => 582 | .cr => 196

/-- Exact `lQ g + 6` per tag on `adapterCompileIfaceR` (`0` on inactive tags). -/
@[expose] def hop1TagLen {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (AIf S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr g0)) => hop1E2ETagLen g0
  | _ => 0

private theorem regQ_ge13_tight : 13 ≤ regQ.val := by decide

private theorem flatMap_pair_len_tight :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [flatMap_pair_len_tight bs]; omega

private theorem encode_nat_len_eq (n : ℕ) :
    (encode n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_len_tight]; rfl

private theorem enc_len_lit (k m : ℕ) (h : 2 * (natToBits k).length + 2 = m) :
    (encode k).length = m := (encode_nat_len_eq k).trans h

private theorem sidChalSer_ctl_len_eq (S : Setup) (ℓ w : ℕ) :
    (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13_tight [true, false, true] []).len = 738 := by
  have h0 := enc_len_lit 0 2 (by simp [natToBits]); have h1 := enc_len_lit 1 4 (by simp [natToBits])
  have h2 := enc_len_lit 2 6 (by simp [natToBits]); have h3 := enc_len_lit 3 6 (by simp [natToBits])
  dsimp only [sidChalSer, nserBranch, compIdxFlatArm, nserPrefixed, FinT, flatSer, nserProd, nserBase]
  simp only [navCode, navSteps, List.nil_append, List.cons_append, List.length_cons, h0, h1, h2, h3]
  decide

private theorem keyIndChalSer_tff_len_eq (S : Setup) (ℓ w : ℕ) :
    (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13_tight [true, false, false]).len = 7455 := by
  have h0 := enc_len_lit 0 2 (by simp [natToBits]); have h1 := enc_len_lit 1 4 (by simp [natToBits])
  have h2 := enc_len_lit 2 6 (by simp [natToBits]); have h3 := enc_len_lit 3 6 (by simp [natToBits])
  have h4 := enc_len_lit 4 8 (by simp [natToBits]); have h5 := enc_len_lit 5 8 (by simp [natToBits])
  have h6 := enc_len_lit 6 8 (by simp [natToBits]); have h7 := enc_len_lit 7 8 (by simp [natToBits])
  have h8 := enc_len_lit 8 10 (by simp [natToBits]); have h9 := enc_len_lit 9 10 (by simp [natToBits])
  have h10 := enc_len_lit 10 10 (by simp [natToBits]); have h11 := enc_len_lit 11 10 (by simp [natToBits])
  have h12 := enc_len_lit 12 10 (by simp [natToBits]); have h13 := enc_len_lit 13 10 (by simp [natToBits])
  dsimp only [keyIndChalSer, nserBranch, sidChalSer, compIdxFlatArm, nserPrefixed, FinT, bundleT,
    hdrT, PB, PU32, flatSer, nserProd, nserOpt, nserBase, nserUnit]
  simp only [navCode, navSteps, List.nil_append, List.cons_append, List.length_append,
    List.length_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  decide

private theorem keyIndRespDesLen_eq (ℓ w : ℕ) (hw4 : 4 ≤ w) :
    keyIndRespDesLen ℓ w X25519Pt hw4 = 3309 := by
  unfold keyIndRespDesLen; rw [ndes_len_eq_static]
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, ndesStaticLen, ntagStaticLen, cpFrameLen]

private theorem sLayKDesLen_eq (ℓ w : ℕ) (hw0 : 0 < w) :
    sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl) = 84 ∧
    sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) = 112 ∧
    sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) = 247 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold sLayKDesLen; rw [ndes_len_eq_static]
     dsimp only [recvResultT, PlainT, B, sLayK, aFrameK, Option.getD, ndesStaticLen, ntagStaticLen,
       cpFrameLen])

private theorem cliSessIdxSer_len_eq (ℓ w : ℕ) (gS : E2ESessionTag) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS).len =
      match gS with
      | .tr => 245 | .ch => 285 | .dl => 163 | .ij => 151 | .cr => 105 := by
  cases gS <;> rfl

theorem cliHop1QueryCodeTotal_lQ_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ)
    (g : (AIf S ℓ w hw0).Tag) (hg : hop1ActiveTag g) :
    (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).lQ g + 6 = hop1TagLen g := by
  obtain ⟨hDNat, hDB32, hDRR⟩ := sLayKDesLen_eq ℓ w hw0
  rcases g with (⟨_, _⟩ | (s | g0)) | _
  · exact hg.elim
  · exact nomatch s
  · cases g0 with
    | ki =>
      have hS := keyIndChalSer_tff_len_eq S ℓ w; have hD := keyIndRespDesLen_eq ℓ w hw4
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI, hop1TagLen, hop1E2ETagLen] at hS hD ⊢; omega
    | ctl =>
      have hS := sidChalSer_ctl_len_eq S ℓ w
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI, ctlClampDesLen, hop1TagLen,
        hop1E2ETagLen] at hS hDNat ⊢; omega
    | tr =>
      have hS := cliSessIdxSer_len_eq ℓ w .tr
      simp only [cliHop1QueryCodeTotal, hop1TagLen, hop1E2ETagLen] at hS hDB32 ⊢; omega
    | ch =>
      have hS := cliSessIdxSer_len_eq ℓ w .ch
      simp only [cliHop1QueryCodeTotal, hop1TagLen, hop1E2ETagLen] at hS hDB32 ⊢; omega
    | dl =>
      have hS := cliSessIdxSer_len_eq ℓ w .dl
      simp only [cliHop1QueryCodeTotal, rrClampDesLen, hop1TagLen, hop1E2ETagLen] at hS hDRR ⊢; omega
    | ij =>
      have hS := cliSessIdxSer_len_eq ℓ w .ij
      simp only [cliHop1QueryCodeTotal, rrClampDesLen, hop1TagLen, hop1E2ETagLen] at hS hDRR ⊢; omega
    | cr =>
      have hS := cliSessIdxSer_len_eq ℓ w .cr
      simp only [cliHop1QueryCodeTotal, optBaseTailDesLen, hop1TagLen, hop1E2ETagLen] at hS ⊢; omega
  · exact hg.elim

end TightQueryBounds

/-! ## §3. Tight `compLen`, Sample-Free `GenW`, & Exact AST Metric Transport -/

section TightCompLenAndGenW

/-- Static `w`-independent expression instruction-count upper bound parameterized by `opL`. -/
@[expose] def tightExprLen {S : Sig} {O : Ops S} (opL : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => tightExprLen opL a + tightExprLen opL b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => tightExprLen opL a + 8
  | _, _, .lt a b => tightExprLen opL a + tightExprLen opL b + 11
  | _, _, .eqN a b => tightExprLen opL a + tightExprLen opL b + 15
  | _, _, .ite c a b => tightExprLen opL c + 4 + (tightExprLen opL b + 2 + tightExprLen opL a)
  | _, _, .pair a b => tightExprLen opL a + tightExprLen opL b + 18
  | _, _, .fst a | _, _, .snd a => tightExprLen opL a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => tightExprLen opL a + 16
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + 4 + (tightExprLen opL n + 2 + (9 + tightExprLen opL s + 6))
  | _, _, .caseSum e l r =>
      tightExprLen opL e + 7 + ((9 + tightExprLen opL l + 6) + 2 + (9 + tightExprLen opL r + 6))
  | _, _, .letE x b => tightExprLen opL x + tightExprLen opL b + 6
  | _, _, .op o a => tightExprLen opL a + opL o
  | _, _, .nil => 11
  | _, _, .cons x l => tightExprLen opL x + tightExprLen opL l + 28
  | _, _, .len l => tightExprLen opL l + 5
  | _, _, .take n l => tightExprLen opL n + tightExprLen opL l + 19
  | _, _, .appendL _ a b => tightExprLen opL a + tightExprLen opL b + 37
  | _, _, .findB _ l q => tightExprLen opL l + tightExprLen opL q + 49
  | _, _, .anyB _ l q | _, _, .mapB _ l q => tightExprLen opL l + tightExprLen opL q + 52
  | _, _, .foldrB _ l z f => tightExprLen opL l + tightExprLen opL z + tightExprLen opL f + 38
  | _, _, .tconst a => tightExprLen opL a + 13
  | _, _, .tget m i => tightExprLen opL m + tightExprLen opL i + 26
  | _, _, .tset m i a => tightExprLen opL m + tightExprLen opL i + tightExprLen opL a + 52

/-- Static `w`-independent computation instruction-count upper bound parameterized by `(opL, tagL)`
for sample-free computations. -/
@[expose] def tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => tightExprLen opL e
  | _, _, .bind c k => tightCompLen opL tagL c + tightCompLen opL tagL k + 6
  | _, _, .ite b c d =>
      tightExprLen opL b + tightCompLen opL tagL c + tightCompLen opL tagL d + 6
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + tightCompLen opL tagL n + tightCompLen opL tagL s + 21
  | _, _, .caseSum e l r =>
      tightExprLen opL e + tightCompLen opL tagL l + tightCompLen opL tagL r + 39
  | _, _, .sample _ e => tightExprLen opL e
  | _, _, .query g e => tightExprLen opL e + tagL g
  | _, _, .iter _ e b => tightExprLen opL e + tightCompLen opL tagL b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      tightExprLen opL e + tightCompLen opL tagL b + 52
  | _, _, .consumeFirstM _ l p mk =>
      tightExprLen opL l + tightCompLen opL tagL p + tightExprLen opL mk + 104
  | _, _, .foldM _ l z f =>
      tightExprLen opL l + tightExprLen opL z + tightCompLen opL tagL f + 47

theorem exprLen_hop1EMF_le {ℓ w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (h9ell : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ∀ {Γ : List (Ty (AtS ℓ))} {t : Ty (AtS ℓ)}
      (e : Expr (AtO ℓ) Γ t),
      exprLen (hop1EMF ℓ w) e ≤ tightExprLen hop1OpLen e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a ih =>
    have := hop1EMF_opLen_le ℓ w hw hw192 h9ell o (exprLen (hop1EMF ℓ w) a)
    dsimp only [exprLen, tightExprLen]; omega
  | findB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]; change exprLen _ _ + exprLen _ _ + 49 ≤ _; omega
  | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]; change exprLen _ _ + exprLen _ _ + 52 ≤ _; omega
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    dsimp only [tightExprLen]; change exprLen _ _ + exprLen _ _ + exprLen _ _ + 38 ≤ _; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
    dsimp only [exprLen, tightExprLen]; omega

theorem compLen_hop1_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (sc : SampCode (AIfW S ℓ w hwWin)) :
    let qc := cliHop1QueryCodeTotal S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := AtO ℓ) sc qc
    ∀ {Γ : List (Ty (AtS ℓ))} {t : Ty (AtS ℓ)}
      (cm : Comp (AtO ℓ) (AIfW S ℓ w hwWin) Γ t),
      NoSamples cm → QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm →
      compLen E EC cm ≤ tightCompLen hop1OpLen hop1TagLen cm := by
  intro qc E EC
  have hE : ∀ {Γ' t'} (e : Expr (AtO ℓ) Γ' t'),
      exprLen E e ≤ tightExprLen hop1OpLen e :=
    fun e => exprLen_hop1EMF_le hwWin.1 hwWin.2 (by omega) e
  intro Γ t cm hNs hQ
  induction cm with
  | ret e => exact hE e
  | sample _ _ => exact nomatch hNs
  | query g e =>
    have he := hE e
    have hq : qc.lQ g + 6 = hop1TagLen g :=
      cliHop1QueryCodeTotal_lQ_eq S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26) g hQ
    change exprLen E e + qc.lQ g + 6 ≤ tightExprLen hop1OpLen e + hop1TagLen g; omega
  | bind c k ihc ihk =>
    have := ihc hNs.1 hQ.1; have := ihk hNs.2 hQ.2
    change compLen E EC c + compLen E EC k + 6 ≤ _; dsimp [tightCompLen]; omega
  | ite b c d ihc ihd =>
    have := hE b; have := ihc hNs.1 hQ.1; have := ihd hNs.2 hQ.2
    change exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c) ≤ _; dsimp [tightCompLen]; omega
  | caseOpt e n s ihn ihs =>
    have := hE e; have := ihn hNs.1 hQ.1; have := ihs hNs.2 hQ.2
    change exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6)) ≤ _
    dsimp [tightCompLen]; omega
  | caseSum e l r ihl ihr =>
    have := hE e; have := ihl hNs.1 hQ.1; have := ihr hNs.2 hQ.2
    change exprLen E e + 7 + (9 + compLen E EC l + 6 + 2 + (9 + compLen E EC r + 6)) ≤ _
    dsimp [tightCompLen]; omega
  | iter _ e b ih =>
    have := hE e; have := ih hNs hQ
    change exprLen E e + compLen E EC b + 28 ≤ _; dsimp [tightCompLen]; omega
  | findM K e b ih =>
    have := hE e; have := ih hNs hQ
    show findMLen K (exprLen E e) (compLen E EC b) ≤ _; unfold findMLen tightCompLen; omega
  | anyM K e b ih =>
    have := hE e; have := ih hNs hQ
    show anyMLen K (exprLen E e) (compLen E EC b) ≤ _; unfold anyMLen tightCompLen; omega
  | mapM _ e b ih =>
    have := hE e; have := ih hNs hQ
    change exprLen E e + compLen E EC b + 52 ≤ _; dsimp [tightCompLen]; omega
  | consumeFirstM K l p mk ih =>
    have := hE l; have := hE mk; have := ih hNs hQ
    have := consumeFirstMLen_le (C := 104) (by decide) K (exprLen E l) (compLen E EC p) (exprLen E mk)
    change consumeFirstMLen K (exprLen E l) (compLen E EC p) (exprLen E mk) ≤
      tightExprLen hop1OpLen l + tightCompLen hop1OpLen hop1TagLen p + tightExprLen hop1OpLen mk + 104
    omega
  | foldM _ l z f ih =>
    have := hE l; have := hE z; have := ih hNs hQ
    change exprLen E l + exprLen E z + compLen E EC f + 47 ≤ _; dsimp [tightCompLen]; omega

private def dummySampCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    SampCode I where
  gS _ _ dst _ := storeSlot regX regD dst
  lS _ := 3; rS _ := 1; XS _ _ := 0

private theorem dummySampCode_W {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {N : ℕ} (hN : 15 ≤ N) : SampW N (dummySampCode I) where
  primW _ _ _ _ _ hd _ := ⟨rfl, sp_storeSlot_regX (by have := hN; omega)⟩

private theorem compileComp_congr_samp_noSamples {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} (w : ℕ) (E : ExtCode O)
    (sc₁ sc₂ : SampCode I) (qc : QueryCode I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), NoSamples cm →
      compileComp w E (concreteExtCodeC sc₁ qc) cm = compileComp w E (concreteExtCodeC sc₂ qc) cm ∧
      compLen E (concreteExtCodeC sc₁ qc) cm = compLen E (concreteExtCodeC sc₂ qc) cm ∧
      compReq E (concreteExtCodeC sc₁ qc) cm = compReq E (concreteExtCodeC sc₂ qc) cm
  | _, _, .ret _, _ | _, _, .query _ _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, .sample _ _, h => nomatch h
  | _, _, .bind c k, h => by
    obtain ⟨h1c, h2c, h3c⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc c h.1
    obtain ⟨h1k, h2k, h3k⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc k h.2
    simp only [compLen] at h2c h2k ⊢
    exact ⟨by simp only [compileComp, h1c, h2c, h1k, h2k], by simp only [compileComp.compLen, h2c, h2k],
      by simp only [compReq, h3c, h3k]⟩
  | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
    obtain ⟨h1c, h2c, h3c⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc c h.1
    obtain ⟨h1k, h2k, h3k⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc k h.2
    simp only [compLen] at h2c h2k ⊢
    exact ⟨by simp only [compileComp, h1c, h2c, h1k, h2k]; rfl, by simp only [compileComp.compLen, h2c, h2k]; rfl,
      by simp only [compReq, h3c, h3k]; rfl⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
    obtain ⟨h1b, h2b, h3b⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc b h
    simp only [compLen] at h2b ⊢
    exact ⟨by simp only [compileComp, h1b, h2b]; rfl, by simp only [compileComp.compLen, h2b]; rfl,
      by simp only [compReq, h3b]; rfl⟩

/-- Sample-free `compileComp_genW_op` at arbitrary `N ≥ 15` without requiring `SampW N sc`. -/
theorem compileComp_genW_op_noSamples {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hQ : QueryW N qc)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hNs : NoSamples cm) :
    GenW N (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm)
      (compReq E (concreteExtCodeC sc qc) cm)
      (compLitW cm + compOpW opW cm) := by
  obtain ⟨h1, h2, h3⟩ := compileComp_congr_samp_noSamples w E sc (dummySampCode I) qc cm hNs
  rw [h1, h2, h3]
  exact compileComp_genW_op E (concreteExtCodeC (dummySampCode I) qc) hN hw hE
    (concreteExtCodeC_extWC (dummySampCode I) qc hN (dummySampCode_W I hN) hQ) cm

private def tightCompLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cOp := opL
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cNone := 4; cNil := 11; cMulK := fun _ => 8; cDivK := fun _ => 8; cModK := fun _ => 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10; cPair := 18; cCons := 28; cTake := 19
  cTget := 26; cLetE := 6; cAppendL := fun _ => 37; cFindB := fun _ => 49; cAnyB := fun _ => 52
  cMapB := fun _ => 52; cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := fun _ => 38
  cRet := 0; cBind := 6; cCIte := 6; cCCaseOpt := 21; cCCaseSum := 39
  cSample := fun _ => 0; cQuery := tagL
  cIter := fun _ => 28; cFindM := fun _ => 52; cAnyM := fun _ => 52; cMapM := fun _ => 52
  cConsumeFirstM := fun _ => 104; cFoldM := fun _ => 47

private theorem astExprM_tightCompLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (tightCompLenSpec I opL tagL) e = tightExprLen opL e := by
  intro Γ t e
  induction e <;> simp only [astExprM, tightExprLen, *] <;> simp only [tightCompLenSpec] <;> first | rfl | omega

private theorem astCompM_tightCompLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (tightCompLenSpec I opL tagL) c = tightCompLen opL tagL c := by
  intro Γ t c
  induction c <;>
    simp only [astCompM, tightCompLen, astExprM_tightCompLenSpec, *] <;> simp only [tightCompLenSpec] <;> first | rfl | omega

private theorem purePhase_noSamples_and_astCompM (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (AtS ℓ))} {t : Ty (AtS ℓ)}
    (c_at : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t)
    (hNs : NoSamples c_at) (hOp : CompOps IsInlOp c_at)
    (hUn : CompOps IsInlOp (Comp.inlR
      (withOpQ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
        (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)))
      (adapterRest ℓ X25519Pt (BhG S ℓ))
      (liftC (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
        (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0))
        (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c_at)))) :
    let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
    let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
    let c_pure := compUnInl _ hUn
    NoSamples c_pure ∧
    ∀ (sp : AstCostSpec (AtS ℓ) (AtO ℓ) (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ I_r))
      (sp0 : AstCostSpec (AtS ℓ) (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) (e2eBhAdapterIface S ℓ X25519Pt)),
      (sp0 = { pullSpecWithOpQ I_r Emb Tbl (noStbl I_r)
        (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
          (pullSpecInlOp sp)) with cOp := sp0.cOp, cSample := sp0.cSample, cQuery := sp0.cQuery }) →
      (∀ o₁, sp0.cOp (.inl o₁) = sp.cOp o₁) →
      (∀ g, sp0.cQuery g = sp.cQuery (.inl (.inr (.inr g)))) →
      astCompM sp c_pure = astCompM sp0 c_at := by
  intro I_r Emb Tbl c_pure
  have hReOp := (compOps_reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) IsInlOp c_at).2 hOp
  have hReOpNone : CompOps (fun o => Tbl o = none) _ :=
    compOps_mono (fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]) _ hReOp
  have ns1 := noSamples_reSampC (atomicSampFn ℓ X25519Pt w hw0) c_at hNs
  have ns2 := noSamples_liftC_of_untabled I_r Emb Tbl (noStbl I_r) _ ns1 hReOpNone
  refine ⟨noSamples_compUnInl _ hUn (noSamples_inlR _ _ _ ns2), fun sp sp0 hRest hOpEq hQEq => ?_⟩
  let sp' := pullSpecInlOp (O₂ := atomicCurveCheckOps ℓ MP₀.sp.decT MP₀.sp.encT) sp
  let sp'' := pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ)) sp'
  exact (astCompM_compUnInl sp _ hUn).trans ((astCompM_inlR _ _ sp' _).trans
    ((astCompM_liftC_of_untabled_noSamples I_r Emb Tbl (noStbl I_r) sp'' _ ns1 hReOpNone).trans
      ((astCompM_congr_noSamples_ops (P := IsInlOp) (sp₁ := pullSpecWithOpQ I_r Emb Tbl (noStbl I_r) sp'')
        (sp₂ := sp0.reSamp (atomicSampFn ℓ X25519Pt w hw0)) (by rw [hRest]; rfl)
        (fun o ho => by rcases o with o₁ | _ <;> [exact (hOpEq o₁).symm; exact nomatch ho])
        (fun g => (hQEq g).symm) _ ns1 hReOp).trans (astCompM_reSampC sp0 _ c_at))))

private theorem pureAdapterRedOf_tight_eq (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (tagL' : (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → ℕ)
    (hTag : ∀ g, tagL' (.inl (.inr (.inr g))) = hop1E2ETagLen g)
    (nsI : NoSamples R_orig.init) (nsH : NoSamples R_orig.handle) (nsF : NoSamples R_orig.finish)
    (opI : CompOps IsInlOp R_orig.init) (opH : CompOps IsInlOp R_orig.handle) (opF : CompOps IsInlOp R_orig.finish) :
    let P_pure := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    let opL0 := Sum.elim hop1OpLen (fun _ => 0); let opW0 := Sum.elim hop1OpW (fun _ => 0)
    (NoSamples P_pure.init ∧ NoSamples P_pure.handle ∧ NoSamples P_pure.finish) ∧
    (tightCompLen hop1OpLen tagL' P_pure.init = tightCompLen opL0 hop1E2ETagLen R_orig.init ∧
     tightCompLen hop1OpLen tagL' P_pure.handle = tightCompLen opL0 hop1E2ETagLen R_orig.handle ∧
     tightCompLen hop1OpLen tagL' P_pure.finish = tightCompLen opL0 hop1E2ETagLen R_orig.finish) ∧
    (compOpW hop1OpW P_pure.init = compOpW opW0 R_orig.init ∧
     compOpW hop1OpW P_pure.handle = compOpW opW0 R_orig.handle ∧
     compOpW hop1OpW P_pure.finish = compOpW opW0 R_orig.finish) ∧
    (compLitW P_pure.init = compLitW R_orig.init ∧ compLitW P_pure.handle = compLitW R_orig.handle ∧
     compLitW P_pure.finish = compLitW R_orig.finish) ∧
    (compNodes P_pure.init = compNodes R_orig.init ∧ compNodes P_pure.handle = compNodes R_orig.handle ∧
     compNodes P_pure.finish = compNodes R_orig.finish) := by
  intro P_pure opL0 opW0
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0; let I_end := adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ I_r
  let I_orig := e2eBhAdapterIface S ℓ X25519Pt
  have hPhase : ∀ {Γ t} (c_at : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) I_orig Γ t)
      (hNs : NoSamples c_at) (hOp : CompOps IsInlOp c_at)
      (hUn : CompOps IsInlOp (Comp.inlR
        (withOpQ I_r (modelE ℓ X25519Pt (BhG S ℓ)) (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r (modelE ℓ X25519Pt (BhG S ℓ)) (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl I_r)
          (reSampC (I := I_orig) (atomicSampFn ℓ X25519Pt w hw0) c_at)))),
      let c_pure := compUnInl (O₁ := AtO ℓ) _ hUn
      NoSamples c_pure ∧ tightCompLen hop1OpLen tagL' c_pure = tightCompLen opL0 hop1E2ETagLen c_at ∧
      compOpW hop1OpW c_pure = compOpW opW0 c_at ∧
      compLitW c_pure = compLitW c_at ∧ compNodes c_pure = compNodes c_at := by
    intro _ _ c_at hNs hOp hUn c_pure
    obtain ⟨ns, hM⟩ := purePhase_noSamples_and_astCompM S ℓ MP₀ w hw0 c_at hNs hOp hUn
    exact ⟨ns,
      (astCompM_tightCompLenSpec I_end _ _ c_pure).symm.trans
        ((hM (tightCompLenSpec I_end hop1OpLen tagL') (tightCompLenSpec I_orig opL0 hop1E2ETagLen)
          rfl (fun _ => rfl) fun g => (hTag g).symm).trans (astCompM_tightCompLenSpec I_orig _ _ c_at)),
      (astCompM_compOpWSpec I_end _ c_pure).symm.trans
        ((hM _ (compOpWSpec I_orig opW0) rfl (fun _ => rfl) fun _ => rfl).trans (astCompM_compOpWSpec I_orig _ c_at)),
      (astCompM_compLitWSpec I_end c_pure).symm.trans
        ((hM _ (compLitWSpec I_orig) rfl (fun _ => rfl) fun _ => rfl).trans (astCompM_compLitWSpec I_orig c_at)),
      (astCompM_compNodesSpec I_end c_pure).symm.trans
        ((hM _ (compNodesSpec I_orig) rfl (fun _ => rfl) fun _ => rfl).trans (astCompM_compNodesSpec I_orig c_at))⟩
  obtain ⟨nsI', lI', wI', lwI', ndI'⟩ := hPhase R_orig.init nsI opI _
  obtain ⟨nsH', lH', wH', lwH', ndH'⟩ := hPhase R_orig.handle nsH opH _
  obtain ⟨nsF', lF', wF', lwF', ndF'⟩ := hPhase R_orig.finish nsF opF _
  exact ⟨⟨nsI', nsH', nsF'⟩, ⟨lI', lH', lF'⟩, ⟨wI', wH', wF'⟩, ⟨lwI', lwH', lwF'⟩, ⟨ndI', ndH', ndF'⟩⟩

/-- Direct pattern-matching `opLen` on `e2eAdapterOps`. -/
@[expose] def e2eOpL (ℓ : ℕ) : (E2EO ℓ).Op → ℕ
  | .inl o => hop1OpLen (ιPureOp o) | .inr _ => 0

/-- Direct pattern-matching `opW` on `e2eAdapterOps`. -/
@[expose] def e2eOpW (ℓ : ℕ) : (E2EO ℓ).Op → ℕ
  | .inl o => hop1OpW (ιPureOp o) | .inr _ => 0

/-- `hop1E2ETagLen` pulled back along `(adapterIfaceHom S ℓ X25519Pt).fTag`. -/
abbrev e2eTagL (S : Setup) (ℓ : ℕ) : CryptoVerification.E2E.Costed.E2EAdapterTag → ℕ :=
  hop1E2ETagLen ∘ (adapterIfaceHom S ℓ X25519Pt).fTag

private theorem mapComp_e2e_tight_eq (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (E2EO ℓ) (E2EI S ℓ) Γ t) :
    let mc := mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c
    tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen mc = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) c ∧
    compOpW (Sum.elim hop1OpW (fun _ => 0)) mc = compOpW (e2eOpW ℓ) c ∧
    compLitW mc = compLitW c ∧ compNodes mc = compNodes c := by
  let H := adapterOpsHom ℓ x25519DecT x25519EncT; let HI := adapterIfaceHom S ℓ X25519Pt
  let I₁ := E2EI S ℓ; let I₂ := e2eBhAdapterIface S ℓ X25519Pt
  have hOpL : (fun o => Sum.elim hop1OpLen (fun _ => 0) (H.fOp o)) = e2eOpL ℓ := by funext o; cases o <;> rfl
  have hOpW : (fun o => Sum.elim hop1OpW (fun _ => 0) (H.fOp o)) = e2eOpW ℓ := by funext o; cases o <;> rfl
  exact ⟨(astCompM_tightCompLenSpec I₂ _ _ _).symm.trans ((astCompM_mapComp H HI _ c).trans
      ((congrArg (fun f => astCompM { tightCompLenSpec I₁ (e2eOpL ℓ) (e2eTagL S ℓ) with cOp := f } c) hOpL).trans
        (astCompM_tightCompLenSpec I₁ _ _ c))),
    (astCompM_compOpWSpec I₂ _ _).symm.trans ((astCompM_mapComp H HI _ c).trans
      ((congrArg (fun f => astCompM { compOpWSpec I₁ (e2eOpW ℓ) with cOp := f } c) hOpW).trans
        (astCompM_compOpWSpec I₁ _ c))),
    (astCompM_compLitWSpec I₂ _).symm.trans ((astCompM_mapComp H HI _ c).trans (astCompM_compLitWSpec I₁ c)),
    (astCompM_compNodesSpec I₂ _).symm.trans ((astCompM_mapComp H HI _ c).trans (astCompM_compNodesSpec I₁ c))⟩

/-- Exact transport of `NoSamples`, `tightCompLen`, `compOpW`, `compLitW`, and `compNodes` from
`cliAdapterHop1Prog` to `cliAdapterHop1PureSat`. -/
theorem cliAdapterHop1PureSat_tight_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let R_prog := HProg S ℓ b qStart
    (NoSamples P_sat.init ∧ NoSamples P_sat.handle ∧ NoSamples P_sat.finish) ∧
    (tightCompLen hop1OpLen hop1TagLen P_sat.init = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.init ∧
     tightCompLen hop1OpLen hop1TagLen P_sat.handle = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.handle ∧
     tightCompLen hop1OpLen hop1TagLen P_sat.finish = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.finish) ∧
    (compOpW hop1OpW P_sat.init = compOpW (e2eOpW ℓ) R_prog.init ∧
     compOpW hop1OpW P_sat.handle = compOpW (e2eOpW ℓ) R_prog.handle ∧
     compOpW hop1OpW P_sat.finish = compOpW (e2eOpW ℓ) R_prog.finish) ∧
    (compLitW P_sat.init = compLitW R_prog.init ∧
     compLitW P_sat.handle = compLitW R_prog.handle ∧
     compLitW P_sat.finish = compLitW R_prog.finish) ∧
    (compNodes P_sat.init = compNodes R_prog.init ∧
     compNodes P_sat.handle = compNodes R_prog.handle ∧
     compNodes P_sat.finish = compNodes R_prog.finish) := by
  intro P_sat R_prog
  let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) R_prog
  obtain ⟨nsI, nsH, nsF⟩ := noSamples_cliAdapterHop1Atomic S ℓ b qStart
  obtain ⟨opI, opH, opF⟩ := redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart
  obtain ⟨ns', ⟨lI', lH', lF'⟩, ⟨wI', wH', wF'⟩, ⟨lwI', lwH', lwF'⟩, ⟨ndI', ndH', ndF'⟩⟩ :=
    pureAdapterRedOf_tight_eq S ℓ (adapterBaseMP ℓ) w hw0 R_at hop1TagLen (fun _ => rfl)
      nsI nsH nsF opI opH opF
  have hAtH : R_at.handle = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.handle := by
    dsimp only [R_at, mapCostedReduction]; exact castCompCtx_eq_self _ _ _
  obtain ⟨mlI, mwI, mlwI, mndI⟩ := mapComp_e2e_tight_eq S ℓ R_prog.init
  obtain ⟨mlH, mwH, mlwH, mndH⟩ := mapComp_e2e_tight_eq S ℓ R_prog.handle
  obtain ⟨mlF, mwF, mlwF, mndF⟩ := mapComp_e2e_tight_eq S ℓ R_prog.finish
  exact ⟨ns',
    ⟨lI'.trans mlI, lH'.trans ((congrArg _ hAtH).trans mlH), lF'.trans mlF⟩,
    ⟨wI'.trans mwI, wH'.trans ((congrArg _ hAtH).trans mwH), wF'.trans mwF⟩,
    ⟨lwI'.trans mlwI, lwH'.trans ((congrArg _ hAtH).trans mlwH), lwF'.trans mlwF⟩,
    ⟨ndI'.trans mndI, ndH'.trans ((congrArg _ hAtH).trans mndH), ndF'.trans mndF⟩⟩

end TightCompLenAndGenW

/-! ## §4. Concrete `cliAdapterHop1Prog` Static Evaluation & `R.descBits ≤ 2 ^ 26` Closure -/

section ConcreteEvalAndDescBits

private theorem e2eTagL_bounds (S : Setup) (ℓ : ℕ) :
    e2eTagL S ℓ .ki = 10800 ∧ e2eTagL S ℓ .ctl = 862 ∧ e2eTagL S ℓ .tr = 393 ∧
    e2eTagL S ℓ .ch = 433 ∧ e2eTagL S ℓ .dl ≤ 594 ∧ e2eTagL S ℓ .ij ≤ 594 ∧
    e2eTagL S ℓ .cr = 196 := by
  have hEq : ∀ (g : (E2EI S ℓ).Tag) (v : ℕ),
      (∀ t, (e2eBhAdapterIface S ℓ X25519Pt).cod t = mapTy ιSort ((E2EI S ℓ).cod g) →
        (e2eBhAdapterIface S ℓ X25519Pt).dom t = mapTy ιSort ((E2EI S ℓ).dom g) → hop1E2ETagLen t = v) →
      e2eTagL S ℓ g = v := fun g _ h => h _ ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g).symm
        ((adapterIfaceHom S ℓ X25519Pt).qDom_eq g).symm
  have hLe : ∀ (g : (E2EI S ℓ).Tag) (v : ℕ),
      (∀ t, (e2eBhAdapterIface S ℓ X25519Pt).cod t = mapTy ιSort ((E2EI S ℓ).cod g) →
        (e2eBhAdapterIface S ℓ X25519Pt).dom t = mapTy ιSort ((E2EI S ℓ).dom g) → hop1E2ETagLen t ≤ v) →
      e2eTagL S ℓ g ≤ v := fun g _ h => h _ ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g).symm
        ((adapterIfaceHom S ℓ X25519Pt).qDom_eq g).symm
  refine ⟨hEq .ki 10800 ?_, hEq .ctl 862 ?_, hEq .tr 393 ?_, hEq .ch 433 ?_,
    hLe .dl 594 ?_, hLe .ij 594 ?_, hEq .cr 196 ?_⟩
  all_goals rintro (_ | _ | _ | _ | _ | _ | _) hc hd <;> first | decide | simp [mapTy, ιSort] at hc hd

private theorem hop1_sidEqExpr_tight (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (E2EO ℓ) Γ (sidT S)) :
    tightExprLen (e2eOpL ℓ) (sidEqExpr s₁ s₂) ≤
      tightExprLen (e2eOpL ℓ) s₁ + tightExprLen (e2eOpL ℓ) s₂ + 2000 ∧
    exprOpW (e2eOpW ℓ) (sidEqExpr s₁ s₂) ≤
      exprOpW (e2eOpW ℓ) s₁ + exprOpW (e2eOpW ℓ) s₂ + 200 ∧
    exprLitW (sidEqExpr s₁ s₂) ≤ exprLitW s₁ + exprLitW s₂ := by
  simp only [sidEqExpr, adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eOpL, e2eOpW,
    ιPureOp, hop1OpLen, hop1OpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  exact ⟨by omega, by omega, by omega⟩

private theorem hop1_initRegIdExpr_tight (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (E2EO ℓ) Γ (sidT S)) :
    tightExprLen (e2eOpL ℓ) (initRegIdExpr s) ≤ tightExprLen (e2eOpL ℓ) s + 300 ∧
    exprOpW (e2eOpW ℓ) (initRegIdExpr s) ≤ exprOpW (e2eOpW ℓ) s + 1600 ∧
    exprLitW (initRegIdExpr s) = exprLitW s := by
  simp only [initRegIdExpr, adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eOpL, e2eOpW,
    ιPureOp, hop1OpLen, hop1OpW, Expr.v0]
  exact ⟨by omega, by omega, by omega⟩

private theorem hop1_stepBaseMirror_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (E2EO ℓ) Γ (drvMirrorTy S ℓ))
    (kq : Expr (E2EO ℓ) Γ (keyIndQT S))
    (kr : Expr (E2EO ℓ) Γ keyIndRT) :
    tightExprLen (e2eOpL ℓ) (stepBaseMirrorHop1Expr S b drv kq kr) ≤
      tightExprLen (e2eOpL ℓ) drv + tightExprLen (e2eOpL ℓ) kq +
        tightExprLen (e2eOpL ℓ) kr + 3700 ∧
    exprOpW (e2eOpW ℓ) (stepBaseMirrorHop1Expr S b drv kq kr) =
      exprOpW (e2eOpW ℓ) drv + exprOpW (e2eOpW ℓ) kq + exprOpW (e2eOpW ℓ) kr ∧
    exprLitW (stepBaseMirrorHop1Expr S b drv kq kr) ≤
      exprLitW drv + exprLitW kq + exprLitW kr +
        2 * bits (M_id_on S b) + 2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) +
        4 * bits (M_send_on S b) + 20 := by
  simp only [stepBaseMirrorHop1Expr, tightExprLen, exprOpW, exprLitW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  exact ⟨by omega, by omega, by omega⟩

private theorem hop1_guardPromote_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (E2EO ℓ) Γ₀ (drvMirrorTy S ℓ))
    (sid : Expr (E2EO ℓ) Γ₀ (sidT S)) :
    tightExprLen (e2eOpL ℓ) (guardPromoteHop1Expr S b drv sid) ≤
      tightExprLen (e2eOpL ℓ) drv + tightExprLen (e2eOpL ℓ) sid + 5500 ∧
    exprOpW (e2eOpW ℓ) (guardPromoteHop1Expr S b drv sid) ≤
      exprOpW (e2eOpW ℓ) drv + exprOpW (e2eOpW ℓ) sid + 3700 ∧
    exprLitW (guardPromoteHop1Expr S b drv sid) ≤
      exprLitW drv + exprLitW sid +
        2 * bits (M_id_on S b) + 2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) +
        2 * bits (M_send_on S b) + 20 := by
  have hS0 := hop1_sidEqExpr_tight S ℓ (Γ := .prod (sidT S)
    (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
    .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀) (.fst .v0) (.snd .v1)
  have hR0 := hop1_initRegIdExpr_tight S ℓ (Γ := .prod
    (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 1568)) ::
    .prod (sidT S)
      (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
    .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀) (.snd .v2)
  simp only [guardPromoteHop1Expr, opkOkPredExpr, adapterPureOp, tightExprLen, exprOpW, exprLitW,
    e2eOpL, e2eOpW, ιPureOp, hop1OpLen, hop1OpW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hS0 hR0 ⊢
  exact ⟨by omega, by omega, by omega⟩

local macro "hop1_arm_bounds" : tactic =>
  `(tactic| (
    simp only [cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      adapterNoneSmRespExpr, adapterPureOp, tightCompLen, tightExprLen, compOpW, exprOpW,
      compLitW, exprLitW, e2eOpL, e2eOpW, ιPureOp, hop1OpLen, hop1OpW,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega⟩))

/-- Concrete tight static bounds on `cliAdapterHop1Prog.{init, handle, finish}` under
`SetupFits32 S` and `qStart < 2 ^ 192`. -/
theorem cliAdapterHop1Prog_tight_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    let R_prog := HProg S ℓ b qStart
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.init ≤ 300 ∧
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.handle ≤ 76000 ∧
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.finish ≤ 50 ∧
    compOpW (e2eOpW ℓ) R_prog.init + compOpW (e2eOpW ℓ) R_prog.handle +
      compOpW (e2eOpW ℓ) R_prog.finish ≤ 26000 ∧
    compLitW R_prog.init + compLitW R_prog.handle + compLitW R_prog.finish ≤ 5000 := by
  intro R_prog
  obtain ⟨htKi, htCtl, htTr, htCh, htDl, htIj, htCr⟩ := e2eTagL_bounds S ℓ
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hbitsPow : ∀ k, bits (2 ^ k) = k + 1 := fun k => by
    rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hbitsMin : ∀ {a x k : ℕ}, x ≤ 2 ^ k → bits (min a x) ≤ k + 1 := fun hx =>
    (bits_mono ((Nat.min_le_right _ _).trans hx)).trans (by rw [hbitsPow])
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 := le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 := le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hbId : bits (M_id_on S b) ≤ 33 := hbitsMin hId
  have hbSpk : bits (M_spk_on S b) ≤ 65 := hbitsMin hSpkTot
  have hbOpk : bits (M_opk_on S b) ≤ 97 := hbitsMin hOpkTot
  have hbSend : bits (M_send_on S b) ≤ 66 := hbitsMin hSendTot
  have hbq : bits qStart ≤ 192 := by
    by_cases h0 : qStart = 0
    · subst h0; decide
    · unfold bits; have := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hq192; omega
  have hb0 : bits 0 = 1 := by decide
  have hbCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes; rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, hbitsPow]
  let Arm := fun {Γ t} (c : Comp (E2EO ℓ) (E2EI S ℓ) Γ t) lM wM litM =>
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) c ≤ lM ∧ compOpW (e2eOpW ℓ) c ≤ wM ∧ compLitW c ≤ litM
  have hKiCtl : Arm (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) 33500 4200 1600 := by
    have hm := hop1_stepBaseMirror_tight S ℓ b
      (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd .v3)) .v1 .v0
    have hg := hop1_guardPromote_tight S ℓ b
      (Γ₀ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd .v4)) .v2
    simp only [Arm, cliAdapterKiOrCtlArmHop1, isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, tightCompLen, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, htKi, htCtl,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hm hg ⊢
    exact ⟨by omega, by omega, by omega⟩
  have hTr : Arm (cliAdapterTrArm S ℓ x25519DecT x25519EncT) 2860 1158 100 := by
    simp only [Arm, cliAdapterTrArm]; hop1_arm_bounds
  have hCh : Arm (cliAdapterChArm S ℓ x25519DecT x25519EncT) 2960 1158 100 := by
    simp only [Arm, cliAdapterChArm]; hop1_arm_bounds
  have hDl : Arm (cliAdapterDlArm S ℓ x25519DecT x25519EncT) 9500 7500 400 := by
    simp only [Arm, cliAdapterDlArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr,
      isEmptyBytesExpr]; hop1_arm_bounds
  have hIj : Arm (cliAdapterIjArm S ℓ x25519DecT x25519EncT) 19500 8500 1200 := by
    simp only [Arm, cliAdapterIjArm, cliAliceUpdateStateExpr, isEmptyBytesExpr,
      capOkBytesExpr]; hop1_arm_bounds
  have hCr : Arm (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
      x25519DecT x25519EncT (drvMirrorTy S ℓ)) 5500 0 0 := by
    simp only [Arm, adapterCrArm]; hop1_arm_bounds
  have hSm : Arm (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT) 41500 19500 2000 := by
    dsimp only [Arm, cliAdapterSmDispatch, tightCompLen, tightExprLen, compOpW, exprOpW,
      compLitW, exprLitW, Expr.v0]
    exact ⟨by omega, by omega, by omega⟩
  dsimp only [R_prog, cliAdapterHop1Prog, cliToModelAdapterProg, cliAdapterHop1Handle,
    adapterNoneSmRespExpr, tightCompLen, tightExprLen, compOpW, exprOpW, compLitW, exprLitW,
    Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end ConcreteEvalAndDescBits

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
