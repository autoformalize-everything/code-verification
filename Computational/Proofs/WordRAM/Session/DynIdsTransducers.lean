/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public dynamic transducer parameters
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynamic reductions (dynSpkLeakRedTier1, dynEpoch0Red, dynFsPubRed, dynFig8*, dynChallSimDF, dynB*) appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynamic FS/Fig8/OuterDF reductions (dynFsPrgRedZero..dynSimDeliverForge) appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8FB, fig8HB, fig8Dst, fig8XI, fig8XF, and fig8PrimCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import prependConstIds and prependConstIds2 appear in public wrapper definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaPrngAnsCap, and *_opCap QueryCodes/AnsPreds appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import SpqrStateSplitInline, mkSpkSessBaseParamsSpqr, mkSpkSessCoinParamsSpqr, and sessBasePtPrf_spqr_redGenOK1 appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsPubPadA, fsSlotPadA, fsSaltPadA, fsWirePadA, and fsCoinPadA appear in public RedGenOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerPrimCap, outerFB, outerHB, outerDFTD, outerDFTS, outerDFXS, and outerSess* appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import fig8StepTD and fig8StepTS appear in public Fig8 dynamic transducer definitions
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase

/-!
# `(idA, idB)`-Independent Dynamic Transducers & `prependConstIds` Wrappers (`DynIdsTransducers`)

**Not trusted.** Bridges all **34 / 34** dynamic-`(idA, idB)` reductions of `DynIdsCompile` and
`DynIdsFsSim` to `(idA, idB)`-independent Word-RAM transducers (`OracleRAMTransducer`,
`TwoStageRAMTransducer`) and `prependConstIds` / `prependConstIds2` family wrappers:
1. Bundle wrappers & exact `toMaps` equalities (§1).
2. `SpqrStateSplitInline` instantiation + `Spk` Tier-1 / `OuterCoin` `RedOps` & bundle (§2).
3. `Fs` 9-reduction dynamic compilation & `RedGenOK1 35` proofs (§3).
4. `Fig8` (10) + `OuterDF` (9) dynamic `CodecCode`s, `RedGenOK1 35` proofs, `dynSessionRAMReds`,
   and `dynSessionRAMFamily` (§4).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG FsPubG FsRAMReds PrngG PtPrfG
  SaltPrfG SessG SessPrimArgs SessionRAMFamily SessionRAMReds SlotG SpkRAMReds WireG fsQ gameOf
  runAdv runAdv2 runCoin runCoin2 sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMMacros RAMProgram RAMWidthOK
  RAMWordWindow)
open ReductionDsl (AtomicPureOp BV256 Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig ckaTargetIface e2eSessionCodec
  extractPtPrfBaseIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface
  fsaeadPubCodec prngTargetIface slotOtccaCodec)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicOps (lPubOfExpr opPure opSym)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB compSz)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_OK atomicSignalMsgParseTbl_covers_signalMsgParse)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps redOps_inlRed
  redOps_liftRed redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK regX)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc tyFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCka_redOps dynBCkaU
  dynBCkaU_redOps dynBPrng dynBPrng_redOps dynBPrngU dynBPrngU_redOps dynChallSimDF
  dynChallSimDF_redOps dynEpoch0Red dynFig8ChallSim dynFig8ChallSim_redOps dynFig8PrivRedB
  dynFig8PrivRedB_redOps dynFig8RedCKAAuth dynFig8RedCKAAuth_redOps dynFig8RedCKAPriv
  dynFig8RedCKAPriv_redOps dynFig8RedCKAPrivU dynFig8RedCKAPrivU_redOps dynFig8RedFSPriv
  dynFig8RedFSPriv_redOps dynFig8RedFSPrivCoin dynFig8RedFSPrivCoin_redOps dynFig8RedPRNGAuth
  dynFig8RedPRNGAuth_redOps dynFig8RedPRNGPriv dynFig8RedPRNGPriv_redOps dynFsPubRed
  dynFsPubRed_redOps dynHop2PrfRedKTier1 dynHop2PrgRedKTier1 dynSpkLeakRedTier1 dynUniformStartRed
  redOps_dynPatchInitOnlyRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFs_redOps dynBFsU dynBFsU_redOps
  dynFig8RedFSAuth dynFig8RedFSAuth_redOps dynFsLSaltRed dynFsLWireRed dynFsLWireRedR_ops0
  dynFsLWireRedR_safeAt dynFsMultiRed dynFsMultiRedAuth dynFsPrgRedAuth dynFsPrgRedZero
  dynFsSlotSaltRed dynFsSlotSaltRedR_ops dynFsSlotWireRed dynSimDeliverForge dynSimFig8)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Dst fig8FB fig8HB
  fig8PrimCap fig8QC fig8XF fig8XI fig8XS fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8Compile (OuterDFCompiled SessRedParams
  compileFig8Adv compileSessAdv fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmCodecCode fig8SmDFQDesCode
  fig8SmDFQDesCode_length fig8SmDFQDesLen fig8SmQDesCode fig8SmQDesCode_length fig8SmQDesLen
  fig8SmSer fig8SmSerLen)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmDFWireBij fig8SmWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPubTD fsPubTS fsPubXMax fsRatchet2StageRC fsaeadPubQC saltPrfQC slotOtccaQC
  wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt
  asmCompileComp_okOn_at compileExpr_sumInl_okOn fsAdvSampCode fsAdvSampCode_ok35 fsCoinSampCode
  fsEMF fsEMF0 fsOpB fsOpB0 fsPreOpB fsPureMFTbl_extOKOn fsPureOpB redOps_compilePureRed
  redOps_reSampR sumInl_gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCompileCodeR fsLiftCoin2R fsSampFn
  fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR slotOtccaTargetIfaceR
  slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsPubPadA fsSlotPadA fsWirePadA
  fsaeadPubQC_ok padDomCodec padPairCodec slotOtccaQC_ok wireOtccaQC_okAt)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsSlotAnsCap fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (sessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat
  fits_fig8DFAnsCap fits_fsAnsCap fits_fsCapNat fits_outerPrimCap outerDFTD outerDFTS outerDFXF
  outerDFXI outerDFXS outerDst outerFB outerHB outerSessTD outerSessTS outerSessXF outerSessXI
  outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCode_opCap
  f8SessQueryCodeAll_opCap f8SessQueryCode_opCap fig8ChalAnsA_opCap fig8RedGenOK1_cka_opCap
  fig8RedGenOK1_df_opCap fig8RedGenOK1_f8_opCap fig8RedGenOK1_fs_opCap fig8RedGenOK1_prng_opCap
  fits_ckaPrngAnsCap fits_sessOpAnsCap fsChalAnsA_opCap fsSessQueryCode_opCap prngChalAnsA_opCap
  prngSessQueryCode_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.PrependConstIds (dynIdsBitLen encode_idKeyPair_length
  encode_pair_length prependConstIds prependConstIds2 runAdv2_prependConstIds2_eq
  runAdv_prependConstIds_eq runCoin2_prependConstIds2_eq runCoin_prependConstIds_eq)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  compilePureRestAdv compileSessBaseAdv compileSessCoinBase extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (
  v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
  v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit
  v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit
  v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SpqrStateSplitInline
  mkSpkSessBaseParamsSpqr mkSpkSessCoinParamsSpqr)

namespace Computational.Proofs.WordRAM.Session.DynIdsTransducers

/-! ## §1. Bundle-Level `prependConstIds` / `prependConstIds2` Wrappers & Exact `toMaps` Equalities -/

section BundleWrappers

private theorem encode_unit_le_4096 : (BitCodec.encode ()).length ≤ 4096 := by
  rw [encode_unit_length]; decide

private theorem encode_bv256_le_4096 (s : BitVec 256) : (BitCodec.encode s).length ≤ 4096 := by
  rw [encode_bitVec_length]; decide

private theorem encode_bv256Pair_le_4096 (rc : BitVec 256 × BitVec 256) :
    (BitCodec.encode rc).length ≤ 4096 := by
  rw [encode_pair_length, encode_bitVec_length, encode_bitVec_length]; decide

private theorem encode_bv256Triple_le_4096 (x : BitVec 256 × (BitVec 256 × BitVec 256)) :
    (BitCodec.encode x).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_bitVec_length, encode_bitVec_length,
    encode_bitVec_length]
  decide

/-- Wrap an `(idA, idB)`-independent `SpkRAMReds` bundle with `prependConstIds` on the 3
`(idA, idB)`-dependent fields (`spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`). -/
@[expose] def wrapSpkRAMReds (w : ℕ) (idA idB : IdentityKey) (D : SpkRAMReds) : SpkRAMReds where
  spkLeakRed := prependConstIds w (BitCodec.encode (idA, idB)) D.spkLeakRed
  spkLeakRedU := D.spkLeakRedU
  hop2PrgRedK j := prependConstIds w (BitCodec.encode (idA, idB)) (D.hop2PrgRedK j)
  hop2PrfRedK j := prependConstIds w (BitCodec.encode (idA, idB)) (D.hop2PrfRedK j)

/-- Wrap an `(idA, idB)`-independent `Fig8RAMReds` bundle across all 10 fields. -/
@[expose] def wrapFig8RAMReds (w : ℕ) (idA idB : IdentityKey) (D : Fig8RAMReds) : Fig8RAMReds where
  challSim := prependConstIds w (BitCodec.encode (idA, idB)) D.challSim
  privRedB i := prependConstIds w (BitCodec.encode (idA, idB)) (D.privRedB i)
  redCKAAuth tL := prependConstIds w (BitCodec.encode (idA, idB)) (D.redCKAAuth tL)
  redPRNGAuth tL t := prependConstIds w (BitCodec.encode (idA, idB)) (D.redPRNGAuth tL t)
  redFSAuth stage la j tL t :=
    prependConstIds w (BitCodec.encode (idA, idB)) (D.redFSAuth stage la j tL t)
  redCKAPriv tL i := prependConstIds w (BitCodec.encode (idA, idB)) (D.redCKAPriv tL i)
  redCKAPrivU tL i := prependConstIds w (BitCodec.encode (idA, idB)) (D.redCKAPrivU tL i)
  redPRNGPriv tL i := prependConstIds w (BitCodec.encode (idA, idB)) (D.redPRNGPriv tL i)
  redFSPriv i := prependConstIds w (BitCodec.encode (idA, idB)) (D.redFSPriv i)
  redFSPrivCoin i := prependConstIds w (BitCodec.encode (idA, idB)) (D.redFSPrivCoin i)

/-- Wrap an `(idA, idB)`-independent `FsRAMReds` bundle (5 1-stage + 4 2-stage fields). -/
@[expose] def wrapFsRAMReds (w : ℕ) (idA idB : IdentityKey) (F : FsRAMReds) : FsRAMReds where
  pubRed := prependConstIds w (BitCodec.encode (idA, idB)) F.pubRed
  prgRedZero m := prependConstIds2 w (BitCodec.encode (idA, idB)) (F.prgRedZero m)
  multiRed la := prependConstIds2 w (BitCodec.encode (idA, idB)) (F.multiRed la)
  slotSaltRed m := prependConstIds w (BitCodec.encode (idA, idB)) (F.slotSaltRed m)
  lSaltRed := prependConstIds w (BitCodec.encode (idA, idB)) F.lSaltRed
  slotWireRed m := prependConstIds w (BitCodec.encode (idA, idB)) (F.slotWireRed m)
  lWireRed := prependConstIds w (BitCodec.encode (idA, idB)) F.lWireRed
  prgRedAuth m := prependConstIds2 w (BitCodec.encode (idA, idB)) (F.prgRedAuth m)
  multiRedAuth la := prependConstIds2 w (BitCodec.encode (idA, idB)) (F.multiRedAuth la)

/-- Full 34-field `SessionRAMReds` wrapper producing `SessionRAMFamily` members from a single
`(idA, idB)`-independent dynamic `SessionRAMReds` bundle. -/
@[expose] def wrapSessionRAMReds (w : ℕ) (idA idB : IdentityKey) (R : SessionRAMReds) :
    SessionRAMReds where
  spk := wrapSpkRAMReds w idA idB R.spk
  fig8 := wrapFig8RAMReds w idA idB R.fig8
  fs := wrapFsRAMReds w idA idB R.fs
  simFig8 := prependConstIds w (BitCodec.encode (idA, idB)) R.simFig8
  simDeliverForge := prependConstIds w (BitCodec.encode (idA, idB)) R.simDeliverForge
  epoch0Red := prependConstIds w (BitCodec.encode (idA, idB)) R.epoch0Red
  uniformStartRed := prependConstIds w (BitCodec.encode (idA, idB)) R.uniformStartRed
  challSimDF := prependConstIds w (BitCodec.encode (idA, idB)) R.challSimDF
  B_cka tL t := prependConstIds w (BitCodec.encode (idA, idB)) (R.B_cka tL t)
  B_prng tL t := prependConstIds w (BitCodec.encode (idA, idB)) (R.B_prng tL t)
  B_fs stage la j tL t :=
    prependConstIds w (BitCodec.encode (idA, idB)) (R.B_fs stage la j tL t)
  B_cka_u tL par := prependConstIds w (BitCodec.encode (idA, idB)) (R.B_cka_u tL par)
  B_prng_u tL par t := prependConstIds w (BitCodec.encode (idA, idB)) (R.B_prng_u tL par t)
  B_fs_u stage la j tL par t :=
    prependConstIds w (BitCodec.encode (idA, idB)) (R.B_fs_u stage la j tL par t)

section BundleToMaps

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {w : ℕ} (hw : 64 ≤ w)
include hw

/-- Exact `=` on all 4 fields of `(wrapSpkRAMReds w idA idB D).toMaps`. -/
theorem wrapSpkRAMReds_toMaps_eq (q qep : ℕ) (idA idB : IdentityKey) (D : SpkRAMReds)
    (hr1 : 6 ≤ D.spkLeakRed.r) (hr2 : ∀ j, 6 ≤ (D.hop2PrgRedK j).r)
    (hr3 : ∀ j, 6 ≤ (D.hop2PrfRedK j).r) :
    let M := (wrapSpkRAMReds w idA idB D).toMaps P w q qep
    (∀ s A,
      M.spkLeakRed s A =
        runAdv P (PtPrfG Pt) (gameOf (SessG ℓ))
          ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () w q (q + 1)
          (spkHopBudgetN q qep ℓ) D.spkLeakRed (fun _ => A) ((idA, idB), s)) ∧
    (∀ F,
      M.spkLeakRedU F =
        runAdv P (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w (q + 1) (q + 1)
          (spkLeakRedUBudgetN q) D.spkLeakRedU F ()) ∧
    (∀ j s A rc,
      M.hop2PrgRedK j s A rc =
        runCoin P (gameOf (SessG ℓ))
          ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)) () w q
          (spkHopBudgetN q qep ℓ) (D.hop2PrgRedK j) (fun _ => A) ((idA, idB), (s, rc))) ∧
    (∀ j s A,
      M.hop2PrfRedK j s A =
        runAdv P (PtPrfG Pt) (gameOf (SessG ℓ))
          ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () w q q
          (spkHopBudgetN q qep ℓ) (D.hop2PrfRedK j) (fun _ => A) ((idA, idB), s)) :=
  ⟨fun s A => runAdv_prependConstIds_eq P (PtPrfG Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) (0 : BitVec 256) () hw q (q + 1)
      (spkHopBudgetN q qep ℓ) D.spkLeakRed hr1 idA idB (fun _ => A) s (encode_bv256_le_4096 s),
   fun _ => rfl,
   fun j s A rc => runCoin_prependConstIds_eq P (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)) ((0 : BitVec 256), rc) () hw q
      (spkHopBudgetN q qep ℓ) (D.hop2PrgRedK j) (hr2 j) idA idB (fun _ => A) (s, rc)
      (encode_bv256Triple_le_4096 (s, rc)),
   fun j s A => runAdv_prependConstIds_eq P (PtPrfG Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) (0 : BitVec 256) () hw q q
      (spkHopBudgetN q qep ℓ) (D.hop2PrfRedK j) (hr3 j) idA idB (fun _ => A) s
      (encode_bv256_le_4096 s)⟩

/-- Exact `=` on all 9 fields of `(wrapFsRAMReds w idA idB F).toMaps`. -/
theorem wrapFsRAMReds_toMaps_eq (qR qep : ℕ) (idA idB : IdentityKey) (F : FsRAMReds)
    (h1 : 6 ≤ F.pubRed.r) (h2 : ∀ m, 6 ≤ (F.prgRedZero m).r)
    (h3 : ∀ la, 6 ≤ (F.multiRed la).r) (h4 : ∀ m, 6 ≤ (F.slotSaltRed m).r)
    (h5 : 6 ≤ F.lSaltRed.r) (h6 : ∀ m, 6 ≤ (F.slotWireRed m).r)
    (h7 : 6 ≤ F.lWireRed.r) (h8 : ∀ m, 6 ≤ (F.prgRedAuth m).r)
    (h9 : ∀ la, 6 ≤ (F.multiRedAuth la).r) :
    let M := (wrapFsRAMReds w idA idB F).toMaps P w qR qep
    let cA := ratchetFsAdapterBudgetN qR qep
    let cH := fsRatchetCostBudgetN qR qep
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    (∀ A, M.pubRed A =
      runAdv P (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) dU () w qR qR cA F.pubRed
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A rc, M.prgRedZero m A rc =
      runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w qR cH
        (F.prgRedZero m) (fun _ => A) ((idA, idB), rc)) ∧
    (∀ la A, M.multiRed la A =
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRed la)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A, M.slotSaltRed m A =
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA (F.slotSaltRed m)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ A, M.lSaltRed A =
      runAdv P SaltPrfG (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lSaltRed
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A, M.slotWireRed m A =
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA (F.slotWireRed m)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ A, M.lWireRed A =
      runAdv P (WireG ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lWireRed
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A rc, M.prgRedAuth m A rc =
      runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w qR cH
        (F.prgRedAuth m) (fun _ => A) ((idA, idB), rc)) ∧
    (∀ la A, M.multiRedAuth la A =
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRedAuth la)
        (fun _ => A) ((idA, idB), ())) :=
  ⟨fun A => runAdv_prependConstIds_eq P (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) _ () () hw qR qR _
      F.pubRed h1 idA idB (fun _ => A) () encode_unit_le_4096,
   fun m A rc => runCoin2_prependConstIds2_eq P (gameOf (FsPubG Pt ℓ)) _ rc () hw qR _
      (F.prgRedZero m) (h2 m) idA idB (fun _ => A) rc (encode_bv256Pair_le_4096 rc),
   fun la A => runAdv2_prependConstIds2_eq P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) _ () () hw qR qR _
      (F.multiRed la) (h3 la) idA idB (fun _ => A) () encode_unit_le_4096,
   fun m A => runAdv_prependConstIds_eq P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) _ () () hw qR qR _
      (F.slotSaltRed m) (h4 m) idA idB (fun _ => A) () encode_unit_le_4096,
   fun A => runAdv_prependConstIds_eq P SaltPrfG (gameOf (SlotG Pt ℓ)) _ () () hw qR qR _
      F.lSaltRed h5 idA idB (fun _ => A) () encode_unit_le_4096,
   fun m A => runAdv_prependConstIds_eq P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) _ () () hw qR qR _
      (F.slotWireRed m) (h6 m) idA idB (fun _ => A) () encode_unit_le_4096,
   fun A => runAdv_prependConstIds_eq P (WireG ℓ) (gameOf (SlotG Pt ℓ)) _ () () hw qR qR _
      F.lWireRed h7 idA idB (fun _ => A) () encode_unit_le_4096,
   fun m A rc => runCoin2_prependConstIds2_eq P (gameOf (FsPubG Pt ℓ)) _ rc () hw qR _
      (F.prgRedAuth m) (h8 m) idA idB (fun _ => A) rc (encode_bv256Pair_le_4096 rc),
   fun la A => runAdv2_prependConstIds2_eq P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) _ () () hw qR qR _
      (F.multiRedAuth la) (h9 la) idA idB (fun _ => A) () encode_unit_le_4096⟩

/-- Exact `=` on all 10 fields of `(wrapFig8RAMReds w idA idB D).toMaps`. -/
theorem wrapFig8RAMReds_toMaps_eq (q qep : ℕ) (idA idB : IdentityKey) (D : Fig8RAMReds)
    (h1 : 6 ≤ D.challSim.r) (h2 : ∀ i, 6 ≤ (D.privRedB i).r)
    (h3 : ∀ tL, 6 ≤ (D.redCKAAuth tL).r) (h4 : ∀ tL t, 6 ≤ (D.redPRNGAuth tL t).r)
    (h5 : ∀ stage la j tL t, 6 ≤ (D.redFSAuth stage la j tL t).r)
    (h6 : ∀ tL i, 6 ≤ (D.redCKAPriv tL i).r) (h7 : ∀ tL i, 6 ≤ (D.redCKAPrivU tL i).r)
    (h8 : ∀ tL i, 6 ≤ (D.redPRNGPriv tL i).r) (h9 : ∀ i, 6 ≤ (D.redFSPriv i).r)
    (h10 : ∀ i, 6 ≤ (D.redFSPrivCoin i).r) :
    let M := (wrapFig8RAMReds w idA idB D).toMaps P w q qep
    let c := ratchetCostBudgetN q qep
    let g := gameOf (Fig8G Pt ℓ)
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    (∀ A, M.challSim A =
      runAdv P (Fig8G Pt ℓ) g dU () w q q c D.challSim (fun _ => A) ((idA, idB), ())) ∧
    (∀ i A, M.privRedB i A =
      runAdv P (Fig8G Pt ℓ) g dU () w q q c (D.privRedB i) (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL A, M.redCKAAuth tL A =
      runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAAuth tL)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL t A, M.redPRNGAuth tL t A =
      runAdv P (PrngG Pt) g dU () w q (min (2 + 2 * q) (q + 3)) c (D.redPRNGAuth tL t)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ stage la j tL t A, M.redFSAuth stage la j tL t A =
      runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c (D.redFSAuth stage la j tL t)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL i A, M.redCKAPriv tL i A =
      runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAPriv tL i)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL i A, M.redCKAPrivU tL i A =
      runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAPrivU tL i)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL i A, M.redPRNGPriv tL i A =
      runAdv P (PrngG Pt) g dU () w q (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) c
        (D.redPRNGPriv tL i) (fun _ => A) ((idA, idB), ())) ∧
    (∀ i A, M.redFSPriv i A =
      runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c (D.redFSPriv i)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ i A, M.redFSPrivCoin i A =
      runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c (D.redFSPrivCoin i)
        (fun _ => A) ((idA, idB), ())) :=
  ⟨fun A => runAdv_prependConstIds_eq P (Fig8G Pt ℓ) _ _ () () hw q q _ D.challSim h1 idA idB
      (fun _ => A) () encode_unit_le_4096,
   fun i A => runAdv_prependConstIds_eq P (Fig8G Pt ℓ) _ _ () () hw q q _ (D.privRedB i) (h2 i)
      idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL A => runAdv_prependConstIds_eq P (CkaG Pt) _ _ () () hw q _ _ (D.redCKAAuth tL) (h3 tL)
      idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL t A => runAdv_prependConstIds_eq P (PrngG Pt) _ _ () () hw q _ _ (D.redPRNGAuth tL t)
      (h4 tL t) idA idB (fun _ => A) () encode_unit_le_4096,
   fun stage la j tL t A => runAdv_prependConstIds_eq P (FsG Pt ℓ) _ _ () () hw q _ _
      (D.redFSAuth stage la j tL t) (h5 stage la j tL t) idA idB (fun _ => A) ()
      encode_unit_le_4096,
   fun tL i A => runAdv_prependConstIds_eq P (CkaG Pt) _ _ () () hw q _ _ (D.redCKAPriv tL i)
      (h6 tL i) idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL i A => runAdv_prependConstIds_eq P (CkaG Pt) _ _ () () hw q _ _ (D.redCKAPrivU tL i)
      (h7 tL i) idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL i A => runAdv_prependConstIds_eq P (PrngG Pt) _ _ () () hw q _ _ (D.redPRNGPriv tL i)
      (h8 tL i) idA idB (fun _ => A) () encode_unit_le_4096,
   fun i A => runAdv_prependConstIds_eq P (FsG Pt ℓ) _ _ () () hw q _ _ (D.redFSPriv i) (h9 i)
      idA idB (fun _ => A) () encode_unit_le_4096,
   fun i A => runAdv_prependConstIds_eq P (FsG Pt ℓ) _ _ () () hw q _ _ (D.redFSPrivCoin i)
      (h10 i) idA idB (fun _ => A) () encode_unit_le_4096⟩

/-- Exact `=` on all outer fields (plus sub-bundle projections) of
`(wrapSessionRAMReds w idA idB R).toMaps`. -/
theorem wrapSessionRAMReds_toMaps_eq (q qep : ℕ) (idA idB : IdentityKey) (R : SessionRAMReds)
    (hSimF8 : 6 ≤ R.simFig8.r) (hSimDF : 6 ≤ R.simDeliverForge.r)
    (hEp0 : 6 ≤ R.epoch0Red.r) (hUnif : 6 ≤ R.uniformStartRed.r)
    (hChallDF : 6 ≤ R.challSimDF.r)
    (hBCka : ∀ tL t, 6 ≤ (R.B_cka tL t).r)
    (hBPrng : ∀ tL t, 6 ≤ (R.B_prng tL t).r)
    (hBFs : ∀ stage la j tL t, 6 ≤ (R.B_fs stage la j tL t).r)
    (hBCkaU : ∀ tL par, 6 ≤ (R.B_cka_u tL par).r)
    (hBPrngU : ∀ tL par t, 6 ≤ (R.B_prng_u tL par t).r)
    (hBFsU : ∀ stage la j tL par t, 6 ≤ (R.B_fs_u stage la j tL par t).r) :
    let M := (wrapSessionRAMReds w idA idB R).toMaps P w q qep
    let c := ratchetCostBudgetN q (qep + 1)
    let gS := gameOf (SessG ℓ)
    let gDF := gameOf (Fig8DFG Pt ℓ)
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    (M.spk = (wrapSpkRAMReds w idA idB R.spk).toMaps P w q qep ∧
     M.fs = (wrapFsRAMReds w idA idB R.fs).toMaps P w (fsQ q) (qep + 1) ∧
     M.fig8 = (wrapFig8RAMReds w idA idB R.fig8).toMaps P w q (qep + 1)) ∧
    (∀ A, M.simFig8 A =
      runAdv P (Fig8G Pt ℓ) gS dU () w q q c R.simFig8 (fun _ => A) ((idA, idB), ())) ∧
    (∀ A, M.simDeliverForge A =
      runAdv P (Fig8DFG Pt ℓ) gS dU () w q q c R.simDeliverForge (fun _ => A) ((idA, idB), ())) ∧
    (∀ A rc, M.epoch0Red A rc =
      runCoin P gS ((defaultIdKey, defaultIdKey), rc) () w q c R.epoch0Red
        (fun _ => A) ((idA, idB), rc)) ∧
    (∀ A rc, M.uniformStartRed A rc =
      runCoin P gS ((defaultIdKey, defaultIdKey), rc) () w q c R.uniformStartRed
        (fun _ => A) ((idA, idB), rc)) ∧
    (∀ A, M.challSimDF A =
      runAdv P (Fig8DFG Pt ℓ) gDF dU () w q q c R.challSimDF (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL t A, M.B_cka tL t A =
      runAdv P (CkaG Pt) gDF dU () w q (2 + 2 * q) c (R.B_cka tL t)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL t A, M.B_prng tL t A =
      runAdv P (PrngG Pt) gDF dU () w q (min (2 + 2 * q) (q + 3)) c (R.B_prng tL t)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ stage la j tL t A, M.B_fs stage la j tL t A =
      runAdv P (FsG Pt ℓ) gDF dU () w q (min (2 * q) (q + 2)) c (R.B_fs stage la j tL t)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL par A, M.B_cka_u tL par A =
      runAdv P (CkaG Pt) gDF dU () w q (2 + 2 * q) c (R.B_cka_u tL par)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ tL par t A, M.B_prng_u tL par t A =
      runAdv P (PrngG Pt) gDF dU () w q (min (2 + 2 * q) (q + 3)) c (R.B_prng_u tL par t)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ stage la j tL par t A, M.B_fs_u stage la j tL par t A =
      runAdv P (FsG Pt ℓ) gDF dU () w q (min (2 * q) (q + 2)) c (R.B_fs_u stage la j tL par t)
        (fun _ => A) ((idA, idB), ())) :=
  ⟨⟨rfl, rfl, rfl⟩,
   fun A => runAdv_prependConstIds_eq P (Fig8G Pt ℓ) _ _ () () hw q q _ R.simFig8 hSimF8
     idA idB (fun _ => A) () encode_unit_le_4096,
   fun A => runAdv_prependConstIds_eq P (Fig8DFG Pt ℓ) _ _ () () hw q q _ R.simDeliverForge
     hSimDF idA idB (fun _ => A) () encode_unit_le_4096,
   fun A rc => runCoin_prependConstIds_eq P _ ((defaultIdKey, defaultIdKey), rc) rc () hw q _
     R.epoch0Red hEp0 idA idB (fun _ => A) rc (encode_bv256Pair_le_4096 rc),
   fun A rc => runCoin_prependConstIds_eq P _ ((defaultIdKey, defaultIdKey), rc) rc () hw q _
     R.uniformStartRed hUnif idA idB (fun _ => A) rc (encode_bv256Pair_le_4096 rc),
   fun A => runAdv_prependConstIds_eq P (Fig8DFG Pt ℓ) _ _ () () hw q q _ R.challSimDF hChallDF
     idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL t A => runAdv_prependConstIds_eq P (CkaG Pt) _ _ () () hw q _ _ (R.B_cka tL t)
     (hBCka tL t) idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL t A => runAdv_prependConstIds_eq P (PrngG Pt) _ _ () () hw q _ _ (R.B_prng tL t)
     (hBPrng tL t) idA idB (fun _ => A) () encode_unit_le_4096,
   fun stage la j tL t A => runAdv_prependConstIds_eq P (FsG Pt ℓ) _ _ () () hw q _ _
     (R.B_fs stage la j tL t) (hBFs stage la j tL t) idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL par A => runAdv_prependConstIds_eq P (CkaG Pt) _ _ () () hw q _ _ (R.B_cka_u tL par)
     (hBCkaU tL par) idA idB (fun _ => A) () encode_unit_le_4096,
   fun tL par t A => runAdv_prependConstIds_eq P (PrngG Pt) _ _ () () hw q _ _ (R.B_prng_u tL par t)
     (hBPrngU tL par t) idA idB (fun _ => A) () encode_unit_le_4096,
   fun stage la j tL par t A => runAdv_prependConstIds_eq P (FsG Pt ℓ) _ _ () () hw q _ _
     (R.B_fs_u stage la j tL par t) (hBFsU stage la j tL par t) idA idB (fun _ => A) ()
     encode_unit_le_4096⟩

end BundleToMaps

end BundleWrappers

/-! ## §2. `SpqrStateSplitInline` Instantiation + Group 2 (`Spk` Tier-1 + `OuterCoin`, `6 / 6`) -/

section Group2SpkOuterCoin

/-- Unconditional macro-free `SpqrStateSplitInline` witness across `64 ≤ w` from
`InlineSpqrStateSplit.atomicSpqrStateSplitTbl`. -/
@[expose] def spqrStateSplitInlineInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw64 : 64 ≤ w) :
    SpqrStateSplitInline ℓ Pt w where
  tbl := atomicSpqrStateSplitTbl ℓ Pt w
  ok := atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64
  covers := atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w
  bnd := (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (Nat.le_refl w) (compSz ℓ Pt w)
    (fun _ => le_rfl)).mono
    (fun _ _ => Nat.add_le_add
      (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384))
      (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384)))
    (by decide : 7 ≤ 32) (by decide : 4221 ≤ 32768) (fun _ => Nat.zero_le _)

private theorem pureOpLiftSession_ops_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (p : AtomicPureOp) (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fun o => sessOkOpB o = true)
      ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

section Group2RedOps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- Unconditional `RedOps sessOkOpB` on `dynEpoch0Red`. -/
theorem dynEpoch0Red_redOps_spqrSplit :
    RedOps (fun o => sessOkOpB o = true)
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_sessOkOpB C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

/-- Unconditional `RedOps sessOkOpB` on `dynUniformStartRed`. -/
theorem dynUniformStartRed_redOps_spqrSplit :
    RedOps (fun o => sessOkOpB o = true)
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_sessOkOpB C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

/-- Unconditional `RedOps sessOkOpB` on `dynSpkLeakRedTier1`. -/
theorem dynSpkLeakRedTier1_redOps_spqrSplit :
    RedOps (fun o => sessOkOpB o = true)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_sessOkOpB C K Dh encPt encT decT lam)
    (v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

/-- Unconditional `RedOps sessOkOpB` on `dynHop2PrgRedKTier1` (`k < spkSwapHybridCount`). -/
theorem dynHop2PrgRedKTier1_redOps_spqrSplit {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => sessOkOpB o = true)
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k) := by
  have h0 := v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt) C K
    defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  dsimp only [Computational.Proofs.WordRAM.Session.ChainLink.v1SpkHaltedTier1] at h0
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk] at h0
  exact redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_sessOkOpB C K Dh encPt encT decT lam) h0

/-- Unconditional `RedOps sessOkOpB` on `dynHop2PrfRedKTier1` (`k < spkSwapHybridCount`). -/
theorem dynHop2PrfRedKTier1_redOps_spqrSplit {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => sessOkOpB o = true)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k) := by
  have h0 := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt) C K
    defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  dsimp only [Computational.Proofs.WordRAM.Session.ChainLink.v1SpkHaltedTier1] at h0
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk] at h0
  exact redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_sessOkOpB C K Dh encPt encT decT lam) h0

end Group2RedOps

/-- `(idA, idB)`-independent compiled `SpkRAMReds` bundle (`r = numRegs = 16`). -/
@[expose] def dynSpkCompiledReds (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt))
    (n qep q : ℕ) : SpkRAMReds where
  spkLeakRed :=
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
        (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  spkLeakRedU :=
    compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
  hop2PrgRedK j :=
    compileSessCoinBase w (hop2PrgParams j)
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
  hop2PrfRedK j :=
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w (hop2PrfParams j)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

end Group2SpkOuterCoin

/-! ## §3. FS Slice (`9 / 9` Dynamic Reductions: `dynFsPubRed` + `DynIdsFsSim`'s 8 Reductions) -/

section GroupFs

open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI flatNSer fsPubQL_adm fsPubRTSer
  nwTSerCode nwTSerCode_length ofNSerI phaseDesAssoc6Code phaseDesAssoc6Code_length
  phaseDesAssoc6Len phaseDesCode phaseDesCode_length phaseDesLen slotQ_adm slotRTSer)

private theorem tblPostOps_fsTblAdv_local {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P (fsTblAdv ℓ Pt C encT W) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem fsPreOpB_to_liftAdv_local {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB C encT o) :
    (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem exprOps_lPubOf_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSaltCtT)
    (hc : ExprOps (fsPreOpB C encT) cV) :
    ExprOps (fsPreOpB C encT) (lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [lPubOfExpr, opPure, opSym, ExprOps]
  refine ⟨hc, ?_⟩
  repeat' first | refine ⟨?_, ?_⟩ | rfl | trivial

/-- Lifted re-sampled `RedOps fsOpB` for `dynFsPubRed`. -/
theorem dynFsPubRedR_ops {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) :
    RedOps fsOpB
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw) (dynFsPubRed (Pt := Pt) ℓ C encT))) := by
  have hPre : RedOps (fsPreOpB C encT) (dynFsPubRed (Pt := Pt) ℓ C encT) := by
    refine dynFsPubRed_redOps ℓ C encT ?_
    split_ifs
    · exact redOps_compilePureRed _ _ _ rfl rfl (fun _ => exprOps_lPubOf_local C encT _ trivial)
        (fun s => nomatch s) (fun g => by cases g <;> trivial)
    · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
  have h1 := redOps_reSampR (fsSampFn ℓ Pt w hw) _ hPre
  have h2 : RedOps (fun o => (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ) o).isSome = true ∨ fsOpB o)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsPubRed (Pt := Pt) ℓ C encT)) :=
    ⟨CompOps.mono (fsPreOpB_to_liftAdv_local (FsPubG Pt ℓ)) _ h1.1,
     CompOps.mono (fsPreOpB_to_liftAdv_local (FsPubG Pt ℓ)) _ h1.2.1,
     CompOps.mono (fsPreOpB_to_liftAdv_local (FsPubG Pt ℓ)) _ h1.2.2⟩
  exact redOps_inlRed _ _ _ (redOps_liftRed (tblPostOps_fsTblAdv_local (FsPubG Pt ℓ)) _ h2)

/-- Dynamic 1-stage `CodecCode` dispatching `.unit`, `.bool`, and `dynInTy .unit` to
`phaseDesCode`, and `Cd.Q` to `qDes`. -/
@[expose] def dynOneStageGameCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w)
    (qDes : Nat → List (MainSecurity.RAMInstr numRegs)) (qDesLen : Nat)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des
    | .unit => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
    | .bool => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
    | .prod (.prod (.base .idKey) (.base .idKey)) .unit =>
        phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    | _ => qDes
  desLen
    | .unit => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
    | .bool => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
    | .prod (.prod (.base .idKey) (.base .idKey)) .unit =>
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    | _ => qDesLen
  ser
    | .unit =>
        nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])) regX
    | .bool =>
        nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])) regX
    | _ => match rSer with | .inl S => nwTSerCode S regX | .inr S => nwTSerCode S regX
  serLen
    | .unit => 5 + (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) []).len + 5
    | .bool => 5 + (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) []).len + 5
    | _ => match rSer with | .inl S => 5 + S.len + 5 | .inr S => 5 + S.len + 5
  tD := tD
  tS := tS
  des_length t o := by
    split
    · exact phaseDesCode_length w hw .unit trivial o
    · exact phaseDesCode_length w hw .bool trivial o
    · exact phaseDesCode_length w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o
    · exact hqD o
  ser_length
    | .unit, o =>
        nwTSerCode_length
          (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])) regX o
    | .bool, o =>
        nwTSerCode_length
          (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])) regX o
    | .base _, o | .nat, o | .prod _ _, o | .sum _ _, o | .opt _, o | .list _, o | .tbl _, o => by
        rcases rSer with S | S <;> exact nwTSerCode_length S regX o

/-- Dynamic 1-stage `CodecCode` for `dynFsPubRed` (`FsG Pt ℓ`, `fsaeadPubCodec`). -/
@[expose] def dynFsPubCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hnt := adm_noTbl _ (fsPubQL_adm (ℓ := ℓ) (Pt := Pt))
  dynOneStageGameCodecCode w hw
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (.inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []))
    (fsPubTD ℓ n) (fsPubTS ℓ n q)

/-- Dynamic 1-stage `CodecCode` for `dynFsSlotSaltRed`, `dynFsLSaltRed`, `dynFsSlotWireRed`, and
`dynFsLWireRed` (`SlotG Pt ℓ`, `slotOtccaCodec`). -/
@[expose] def dynFsSlotCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hnt := adm_noTbl _ (slotQ_adm (ℓ := ℓ) (Pt := Pt))
  dynOneStageGameCodecCode w hw
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (.inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w))
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)

/-- `(idA, idB)`-independent `FsCompileCodeR` bundle across all 9 dynamic FS reductions at
`B = 35` and `RAMMacros.none`. -/
@[expose] def dynFsCompileCodeInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    FsCompileCodeR ℓ Pt C encT w hw :=
  let qR := fsQ q
  let sf := fsSampFn ℓ Pt w hw
  let E_full := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let E_wire := fsEMF0 ℓ Pt C encT w
  let EC_pub := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw)
    (fsaeadPubQC ℓ Pt C encT w hw n q) concreteCompMapCfmCode
  let EC_slot := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw)
    (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_salt := asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw)
    (saltPrfQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_wire := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw)
    (wireOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_coin := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw)
    (fsCoinQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let FB := fsFB ℓ n
  let HB := fsHB ℓ n
  let ccPub := dynFsPubCC ℓ Pt w hw n q
  let ccSlot := dynFsSlotCC ℓ Pt w hw n q
  let xPub := fsPubXMax ℓ n q
  let xOth := fsOtherXMax ℓ n q
  { pubRed :=
      let RL := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)
        (reSampR sf (dynFsPubRed (Pt := Pt) ℓ C encT))
      { B := 35, E := E_full, EC := EC_pub
        rc := nativeRC E_full EC_pub RL ccPub FB HB fsDst xPub xPub xPub }
    prgRedZero := fun m =>
      let RL := fsLiftCoin2R ℓ Pt C encT w hw
        (reSampR2 sf (dynFsPrgRedZero (Pt := Pt) ℓ C encT qR m))
      { B := 35, E := E_full, EC := EC_coin
        rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256))
          ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw n q E_full EC_coin RL }
    multiRed := fun la =>
      let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR2 sf (dynFsMultiRed (Pt := Pt) ℓ C encT qR la))
      { B := 35, E := E_full, EC := EC_slot
        rc := fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
          w hw n q E_full EC_slot RL }
    slotSaltRed := fun m =>
      let RL := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR sf (dynFsSlotSaltRed (Pt := Pt) ℓ C encT qR m))
      { B := 35, E := E_full, EC := EC_slot
        rc := nativeRC E_full EC_slot RL ccSlot FB HB fsDst xOth xOth xOth }
    lSaltRed :=
      let RL := fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)
        (reSampR sf (dynFsLSaltRed (Pt := Pt) ℓ C encT))
      { B := 35, E := E_full, EC := EC_salt
        rc := nativeRC E_full EC_salt RL ccSlot FB HB fsDst xOth xOth xOth }
    slotWireRed := fun m =>
      let RL := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR sf (dynFsSlotWireRed (Pt := Pt) ℓ C encT qR m))
      { B := 35, E := E_full, EC := EC_slot
        rc := nativeRC E_full EC_slot RL ccSlot FB HB fsDst xOth xOth xOth }
    lWireRed :=
      let RL := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR sf (dynFsLWireRed (Pt := Pt) ℓ C encT qR))
      { B := 35, E := E_wire, EC := EC_wire
        rc := nativeRC E_wire EC_wire RL ccSlot FB HB fsDst xOth xOth xOth }
    prgRedAuth := fun m =>
      let RL := fsLiftCoin2R ℓ Pt C encT w hw
        (reSampR2 sf (dynFsPrgRedAuth (Pt := Pt) ℓ C encT qR m))
      { B := 35, E := E_full, EC := EC_coin
        rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256))
          ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw n q E_full EC_coin RL }
    multiRedAuth := fun la =>
      let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR2 sf (dynFsMultiRedAuth (Pt := Pt) ℓ C encT qR la))
      { B := 35, E := E_full, EC := EC_slot
        rc := fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
          w hw n q E_full EC_slot RL } }

/-- `(idA, idB)`-independent compiled `FsRAMReds` bundle (`r = numRegs = 16` on all 9 fields). -/
@[expose] def dynFsCompiledReds (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) : FsRAMReds :=
  let cd := dynFsCompileCodeInst ℓ Pt C encT w hw n q
  let qR := fsQ q
  let sf := fsSampFn ℓ Pt w hw
  { pubRed := cd.pubRed.compile ℓ Pt C encT w (reSampR sf (dynFsPubRed (Pt := Pt) ℓ C encT))
    prgRedZero m :=
      (cd.prgRedZero m).compile ℓ Pt C encT (reSampR2 sf (dynFsPrgRedZero (Pt := Pt) ℓ C encT qR m))
    multiRed la :=
      (cd.multiRed la).compile ℓ Pt C encT w (reSampR2 sf (dynFsMultiRed (Pt := Pt) ℓ C encT qR la))
    slotSaltRed m := (cd.slotSaltRed m).compile ℓ Pt C encT w
      (reSampR sf (dynFsSlotSaltRed (Pt := Pt) ℓ C encT qR m))
    lSaltRed := cd.lSaltRed.compile ℓ Pt C encT w (reSampR sf (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    slotWireRed m := (cd.slotWireRed m).compile ℓ Pt C encT w
      (reSampR sf (dynFsSlotWireRed (Pt := Pt) ℓ C encT qR m))
    lWireRed := cd.lWireRed.compile ℓ Pt C encT w
      (reSampR sf (dynFsLWireRed (Pt := Pt) ℓ C encT qR))
    prgRedAuth m :=
      (cd.prgRedAuth m).compile ℓ Pt C encT (reSampR2 sf (dynFsPrgRedAuth (Pt := Pt) ℓ C encT qR m))
    multiRedAuth la := (cd.multiRedAuth la).compile ℓ Pt C encT w
      (reSampR2 sf (dynFsMultiRedAuth (Pt := Pt) ℓ C encT qR la)) }

/-- Exact `=` on all 9 fields of `(wrapFsRAMReds w idA idB (dynFsCompiledReds …)).toMaps`. -/
theorem wrap_dynFsCompiledReds_toMaps_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw : 64 ≤ w) (n q qR qep : ℕ) (idA idB : IdentityKey) :
    let hw0 : 0 < w := by omega
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let M := (wrapFsRAMReds w idA idB F).toMaps P w qR qep
    let cA := ratchetFsAdapterBudgetN qR qep
    let cH := fsRatchetCostBudgetN qR qep
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    (∀ A, M.pubRed A =
      runAdv P (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) dU () w qR qR cA F.pubRed
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A rc, M.prgRedZero m A rc =
      runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w qR cH
        (F.prgRedZero m) (fun _ => A) ((idA, idB), rc)) ∧
    (∀ la A, M.multiRed la A =
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRed la)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A, M.slotSaltRed m A =
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA (F.slotSaltRed m)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ A, M.lSaltRed A =
      runAdv P SaltPrfG (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lSaltRed
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A, M.slotWireRed m A =
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA (F.slotWireRed m)
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ A, M.lWireRed A =
      runAdv P (WireG ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lWireRed
        (fun _ => A) ((idA, idB), ())) ∧
    (∀ m A rc, M.prgRedAuth m A rc =
      runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w qR cH
        (F.prgRedAuth m) (fun _ => A) ((idA, idB), rc)) ∧
    (∀ la A, M.multiRedAuth la A =
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRedAuth la)
        (fun _ => A) ((idA, idB), ())) :=
  let h6 : 6 ≤ numRegs := by decide
  wrapFsRAMReds_toMaps_eq _ hw qR qep idA idB _ h6 (fun _ => h6) (fun _ => h6)
    (fun _ => h6) h6 (fun _ => h6) h6 (fun _ => h6) (fun _ => h6)

private theorem fsPure_extOK35_local (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 64 ≤ w) :
    ExtOKOn (fun o => fsPureOpB o = true) w RAMMacros.none (aEnc ℓ Pt) 35
      (inlineE ((Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w).orElse
        (atomicSignalMsgParseTbl ℓ Pt w))) := by
  rw [← sEnc_eq_aEnc]
  exact fsPureMFTbl_extOKOn ℓ Pt w 35 hw (by omega) RAMMacros.none
    (atomicSignalMsgParseTbl ℓ Pt w)
    (atomicSignalMsgParseTbl_OK ℓ Pt w 35 hw)
    (atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w)

private theorem redQueriesIn_liftRestRed_isLeft_local {S : Sig} {O : Ops S}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ}
    {I : Iface S T} (Emb : TEmbed T T')
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T')
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T')
    (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S T')
    {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    RedQueriesIn
      (fun (g : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I Emb tbl stbl) Rt).Tag) =>
        g.isLeft = true)
      (liftRestRed I Emb tbl stbl Rt R) :=
  redQueriesIn_inlRed _ Rt _
    ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩

private theorem bindQueryVar0_and_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} {U₀ : I.Tag → Prop} {U : (g : I.Tag) → (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} :
    BindQueryVar0 A U c k → QueriesIn U₀ k → BindQueryVar0 A (fun g x => U₀ g ∧ U g x) c k
  | .mk g c hc_Q, hQk => .mk g c fun ρ x hx => ⟨hQk, hc_Q ρ x hx⟩

private theorem compSafeAt_and_queriesIn_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} {U₀ : I.Tag → Prop} {U : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompSafeAt A U c → QueriesIn U₀ c → CompSafeAt A (fun g x => U₀ g ∧ U g x) c
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hS, hQ => fun ρ => ⟨hQ, hS ρ⟩
  | _, _, .bind c k, hS, hQ => by
      rcases hS with ⟨hSc, hSk | hBQ⟩
      · exact ⟨compSafeAt_and_queriesIn_local c hSc hQ.1,
          Or.inl (compSafeAt_and_queriesIn_local k hSk hQ.2)⟩
      · exact ⟨compSafeAt_and_queriesIn_local c hSc hQ.1,
          Or.inr (bindQueryVar0_and_local hBQ hQ.2)⟩
  | _, _, .ite _ c d, hS, hQ | _, _, .caseOpt _ c d, hS, hQ | _, _, .caseSum _ c d, hS, hQ =>
      ⟨compSafeAt_and_queriesIn_local c hS.1 hQ.1, compSafeAt_and_queriesIn_local d hS.2 hQ.2⟩
  | _, _, .iter _ _ b, hS, hQ | _, _, .findM _ _ b, hS, hQ | _, _, .anyM _ _ b, hS, hQ
  | _, _, .mapM _ _ b, hS, hQ | _, _, .consumeFirstM _ _ b _, hS, hQ
  | _, _, .foldM _ _ _ b, hS, hQ => compSafeAt_and_queriesIn_local b hS hQ

/-- **1 / 9 FS `RedGenOK1 35`**: `dynFsPubRed` at session width (`RAMMacros.none`). -/
theorem dynPubRed_gen_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q)
      (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.E
      (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))) := by
  intro hw0 _ _
  have hw := hWin.1
  exact sumInl_gen_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35_local ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (FsPubG Pt ℓ) hw _ rfl)
    (fsaeadPubQC_ok C encT hw0 hw hWin.2 hPtL (ptBitsOf_spec hPtF).2
      (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsPubAnsCap hWin hℓ hq32))
    (concreteCompMapCfmCode_ok (by omega)) (dynFsPubRedR_ops C encT hw0)
    (redQueriesIn_liftRestRed_isLeft_local _ _ _ _ _) (by omega) (by have := hWin.2; omega)

/-- **2 / 9 FS `RedGenOK1 35`**: `dynFsSlotSaltRed` at session width (`RAMMacros.none`). -/
theorem dynSlotSaltRed_gen_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro hw0 _ _
  have hw := hWin.1
  exact sumInl_gen_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35_local ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hWin.2 hPtL (ptBitsOf_spec hPtF).2
      (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega)) (dynFsSlotSaltRedR_ops ℓ C encT hw0 (fsQ q) m)
    (redQueriesIn_liftRestRed_isLeft_local _ _ _ _ _) (by omega) (by have := hWin.2; omega)

/-- **5 / 9 FS `RedGenOK1 35`**: `dynFsLWireRed` at session width (`RAMMacros.none`, `fsEMF0`). -/
theorem dynLWireRed_gen_session {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n)
      (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed.E
      (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed.EC
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))) := by
  intro hw0 _ _
  have hw := hWin.1
  have hw192 := hWin.2
  have hO := dynFsLWireRedR_ops0 (Pt := Pt) ℓ C encT hw0 (fsQ q)
  obtain ⟨hS_i, hS_h, hS_f⟩ :=
    dynFsLWireRedR_safeAt (Pt := Pt) ℓ C encT hw0 (fsQ q) (fsWirePadA ℓ Pt C encT w hw0 n)
  have hQ := redQueriesIn_liftRestRed_isLeft_local
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0)) (padRestL ℓ Pt (WireG ℓ) fsCov)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  have hExpr : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), ExprOps fsOpB0 e →
        Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
          (Computational.Proofs.WordRAM.Compile.ExprCompile.compileExpr w (fsEMF0 ℓ Pt C encT w) e)
          (Computational.Proofs.WordRAM.Compile.ExprCompile.exprLen (fsEMF0 ℓ Pt C encT w) e)
          (Computational.Proofs.WordRAM.Compile.ExprCompile.exprReq (fsEMF0 ℓ Pt C encT w) e)
          (Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra (fsEMF0 ℓ Pt C encT w) e)
          e := fun e he => by
    rw [← sEnc_eq_aEnc]
    exact compileExpr_sumInl_okOn (O₂ := _) (M := RAMMacros.none) (enc := sEnc)
      (compEMF ℓ Pt w) (compEMF_extOKOn_opB ℓ Pt w 35 hw (by omega) RAMMacros.none)
      (by omega) (by omega) e he
  have hqc := wireOtccaQC_okAt C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2
    (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsWireAnsCap hWin hℓ hW)
  have hmc := concreteCompMapCfmCode_ok (O := atomicFsOps ℓ Pt C encT)
    (w := w) (M := RAMMacros.none) (enc := aEnc ℓ Pt) (A := fsWirePadA ℓ Pt C encT w hw0 n)
    (B := 35) (by omega)
  exact
    { init := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr
        (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw _ rfl)
        hqc hmc (by omega) (compSafeAt_and_queriesIn_local _ hS_i hQ.init) hX hO.1
      handle := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr
        (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw _ rfl)
        hqc hmc (by omega) (compSafeAt_and_queriesIn_local _ hS_h hQ.handle) hX hO.2.1
      finish := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr
        (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw _ rfl)
        hqc hmc (by omega) (compSafeAt_and_queriesIn_local _ hS_f hQ.finish) hX hO.2.2 }

end GroupFs

/-! ## §4. Full `Fig8` (`10 / 10`) + `OuterDF` (`9 / 9`) Dynamic Slice & `34 / 34` `dynSessionRAMReds` -/

section Group3Fig8OuterDF

open Computational.Proofs.WordRAM.Session.Fig8Compile (liftSessBaseRed reSampEC sessBaseIface
  sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (phaseDesCode phaseDesCode_desOK
  phaseDesCode_length phaseDesLen)

abbrev dynFig8FB := fig8FB
abbrev dynFig8HB := fig8HB
abbrev dynFig8Dst := fig8Dst
abbrev dynFig8XI := fig8XI
abbrev dynFig8XS := fig8XS
abbrev dynFig8XF := fig8XF

/-- `Fits w (fig8PrimCap ℓ)` (`18 * ℓ + 2 ^ 23`) across `RAMWordWindow w` and `ℓ < 10 ^ 6`. -/
theorem fits_fig8PrimCap {ℓ w : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    Fits w (fig8PrimCap ℓ) :=
  fits_outerPrimCap hWin hℓ

/-- Boolean recognizer for `dynInTy .unit = .prod (.prod (.base .idKey) (.base .idKey)) .unit`. -/
@[expose] def isDynInUnitTy {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .prod (.prod (.base .idKey) (.base .idKey)) .unit => true
  | _ => false

/-- Dynamic `CodecCode` for `(e2eSessionCodec ℓ Pt)` (`SessG ℓ`) at `nativeRC`. -/
@[expose] def dynSessPhaseCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (FB tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des t o :=
    if isDynInUnitTy t then
      phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o
    else (sessPhaseCodecCode ℓ Pt w hw FB tD tS).des t o
  ser := (sessPhaseCodecCode ℓ Pt w hw FB tD tS).ser
  desLen t :=
    if isDynInUnitTy t then
      phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    else (sessPhaseCodecCode ℓ Pt w hw FB tD tS).desLen t
  serLen := (sessPhaseCodecCode ℓ Pt w hw FB tD tS).serLen
  tD := tD
  tS := tS
  des_length t o := by
    split_ifs
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩ o
    · exact (sessPhaseCodecCode ℓ Pt w hw FB tD tS).des_length t o
  ser_length t o := (sessPhaseCodecCode ℓ Pt w hw FB tD tS).ser_length t o

/-- Dynamic `CodecCode` for `(fig8SmCodec ℓ Pt)` (`Fig8G Pt ℓ`). -/
@[expose] def dynFig8SmCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des
    | .unit => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
    | .bool => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
    | .prod (.prod (.base .idKey) (.base .idKey)) .unit =>
        phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    | _ => fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw
  ser := fig8SmSer (ℓ := ℓ) (Pt := Pt) w
  desLen
    | .unit => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
    | .bool => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
    | .prod (.prod (.base .idKey) (.base .idKey)) .unit =>
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    | _ => fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw
  serLen := fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w
  tD := tD
  tS := tS
  des_length t o := by
    split
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .unit trivial o
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩ o
    · exact fig8SmQDesCode_length (ℓ := ℓ) (Pt := Pt) w hw o
  ser_length t o := (fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).ser_length t o

/-- Dynamic `CodecCode` for `(fig8SmCodecDF ℓ Pt)` (`Fig8DFG Pt ℓ`). -/
@[expose] def dynFig8SmDFCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des
    | .unit => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
    | .bool => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
    | .prod (.prod (.base .idKey) (.base .idKey)) .unit =>
        phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    | _ => fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw
  ser := fig8SmSer (ℓ := ℓ) (Pt := Pt) w
  desLen
    | .unit => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
    | .bool => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
    | .prod (.prod (.base .idKey) (.base .idKey)) .unit =>
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    | _ => fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw
  serLen := fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w
  tD := tD
  tS := tS
  des_length t o := by
    split
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .unit trivial o
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o
    · exact phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩ o
    · exact fig8SmDFQDesCode_length (ℓ := ℓ) (Pt := Pt) w hw o
  ser_length t o := (fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).ser_length t o

/-- Closed `Phase.DesOK` for `dynInTy .unit` (`w + 2 ^ 19 ≤ T`). -/
theorem phaseDesCode_dynInUnit_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (hT : w + 2 ^ 19 ≤ T)
    (hc : BlockAt p o
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) hb T
      (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOK (spec := spec) hw hPt (dynInTy .unit) rfl M p o hb T _
    (fun bs ⟨(idA, idB), u⟩ hbs => by
      cases u; subst hbs
      have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; rfl
      have hidFit (k : IdentityKey) : Fits w (aEnc ℓ Pt .idKey k).length := by
        have hp := encode_idKeyPair_length (k, k)
        rw [encode_pair_length] at hp; unfold dynIdsBitLen at hp
        have hk256 : (aEnc ℓ Pt .idKey k).length = 256 := by
          change (BitCodec.encode k).length = 256; omega
        rw [hk256]
        exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ((idA, idB), ())).symm,
        ⟨⟨hidFit idA, hidFit idB⟩, trivial⟩, ?_⟩
      rw [hlen]
      have hk : Computational.Proofs.WordRAM.Native.DesCost.layK
          (Computational.Proofs.WordRAM.Native.SessLayPt.sLayPt ℓ Pt (dynInTy .unit)
            ⟨⟨trivial, trivial⟩, trivial⟩) ≤ 800 := by
        dsimp only [dynInTy, Computational.Proofs.WordRAM.Session.DynIdBase.IdsT,
          ReductionDsl.IdKey, Computational.Proofs.WordRAM.Native.SessLayPt.sLayPt,
          Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt, Option.getD,
          Computational.Proofs.WordRAM.Native.DesCost.layK,
          Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
        decide
      dsimp only [Computational.Proofs.WordRAM.Native.DesCost.ndesTD]
      have hmul : (Computational.Proofs.WordRAM.Native.DesCost.layK
          (Computational.Proofs.WordRAM.Native.SessLayPt.sLayPt ℓ Pt (dynInTy .unit)
            ⟨⟨trivial, trivial⟩, trivial⟩) + 1) * (512 + 1) ≤ 801 * 513 :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (by omega) hc

/-! ### Closed Session-Width `RedGenOK1 35` Across All `10 / 10` `Fig8` + `9 / 9` `OuterDF` Dynamic Reductions -/

/-- Shared transparent `RedGenOK1 35` proposition for dynamic `Fig8` / `OuterDF` reductions. -/
abbrev DynSessRedGenOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW ιG : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] {G : OracleSpec ιG}
    (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (wb : WireBij W I)
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) : Prop :=
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 wb
  @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
    _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
    (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (reSampEC f (sessBaseExtCodeC w hw0 qc))
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R)))

section GenF8DF

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [instInh : Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include instInh hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam

/-- **1 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8ChallSim`. -/
theorem dynFig8ChallSim_gen_session :
    DynSessRedGenOK (Fig8G Pt ℓ) hWin C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (f8SessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n)
        fig8CapNat)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  fig8RedGenOK1_f8_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fig8AnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8ChallSim_redOps ℓ C K Dh encPt encT decT lam qep q)

/-- **2 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8PrivRedB`. -/
theorem dynFig8PrivRedB_gen_session (i : ℕ) :
    DynSessRedGenOK (Fig8G Pt ℓ) hWin C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (f8SessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n)
        fig8CapNat)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  fig8RedGenOK1_f8_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fig8AnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8PrivRedB_redOps ℓ C K Dh encPt encT decT lam qep q i)

/-- **3 / 9 `OuterDF` `RedGenOK1 35`**: `dynChallSimDF`. -/
theorem dynChallSimDF_gen_session :
    DynSessRedGenOK (Fig8DFG Pt ℓ) hWin C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
        fig8CapNat)
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  fig8RedGenOK1_df_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fig8DFAnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynChallSimDF_redOps ℓ C K Dh encPt encT decT lam qep q)

end GenF8DF

section GenCka

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [instInh : Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hWin : RAMWordWindow w)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)
include instInh hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q

/-- **3 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedCKAAuth`. -/
theorem dynFig8RedCKAAuth_gen_session (tL : Option ℕ) :
    DynSessRedGenOK (CkaG Pt) hWin C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) :=
  fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedCKAAuth_redOps ℓ C K Dh encPt encT decT lam qep q tL)

/-- **6 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedCKAPriv`. -/
theorem dynFig8RedCKAPriv_gen_session (tL : Option ℕ) (i : ℕ) :
    DynSessRedGenOK (CkaG Pt) hWin C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedCKAPriv_redOps ℓ C K Dh encPt encT decT lam qep q tL i)

/-- **7 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedCKAPrivU`. -/
theorem dynFig8RedCKAPrivU_gen_session (tL : Option ℕ) (i : ℕ) :
    DynSessRedGenOK (CkaG Pt) hWin C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedCKAPrivU_redOps ℓ C K Dh encPt encT decT lam qep q tL i)

/-- **4 / 9 `OuterDF` `RedGenOK1 35`**: `dynBCka`. -/
theorem dynBCka_gen_session (tL : Option ℕ) (t : ℕ) :
    DynSessRedGenOK (CkaG Pt) hWin C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynBCka_redOps ℓ C K Dh encPt encT decT lam qep q tL t)

/-- **7 / 9 `OuterDF` `RedGenOK1 35`**: `dynBCkaU`. -/
theorem dynBCkaU_gen_session (tL : Option ℕ) (par : Bool) :
    DynSessRedGenOK (CkaG Pt) hWin C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par) :=
  fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynBCkaU_redOps ℓ C K Dh encPt encT decT lam qep q tL par)

end GenCka

section GenPrng

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)
include hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q

/-- **4 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedPRNGAuth`. -/
theorem dynFig8RedPRNGAuth_gen_session (tL : Option ℕ) (t : ℕ) :
    DynSessRedGenOK (PrngG Pt) hWin C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (prngWireBij ℓ Pt) (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  fig8RedGenOK1_prng_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedPRNGAuth_redOps ℓ C K Dh encPt encT decT lam qep q tL t)

/-- **8 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedPRNGPriv`. -/
theorem dynFig8RedPRNGPriv_gen_session (tL : Option ℕ) (i : ℕ) :
    DynSessRedGenOK (PrngG Pt) hWin C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (prngWireBij ℓ Pt) (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  fig8RedGenOK1_prng_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedPRNGPriv_redOps ℓ C K Dh encPt encT decT lam qep q tL i)

/-- **5 / 9 `OuterDF` `RedGenOK1 35`**: `dynBPrng`. -/
theorem dynBPrng_gen_session (tL : Option ℕ) (t : ℕ) :
    DynSessRedGenOK (PrngG Pt) hWin C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (prngWireBij ℓ Pt) (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  fig8RedGenOK1_prng_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynBPrng_redOps ℓ C K Dh encPt encT decT lam qep q tL t)

/-- **8 / 9 `OuterDF` `RedGenOK1 35`**: `dynBPrngU`. -/
theorem dynBPrngU_gen_session (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DynSessRedGenOK (PrngG Pt) hWin C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (prngWireBij ℓ Pt) (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t) :=
  fig8RedGenOK1_prng_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (dynBPrngU_redOps ℓ C K Dh encPt encT decT lam qep q tL par t)

end GenPrng

section GenFs

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam

/-- **5 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedFSAuth`. -/
theorem dynFig8RedFSAuth_gen_session (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DynSessRedGenOK (FsG Pt ℓ) hWin C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n)
        fsCapNat)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  let _ : Inhabited MlKem := ⟨K⟩
  exact fig8RedGenOK1_fs_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fsAnsCap hWin hℓ hq32 hW) (fits_fsCapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedFSAuth_redOps ℓ C Dh encPt encT lam qep q stage la j tL t)

/-- **9 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedFSPriv`. -/
theorem dynFig8RedFSPriv_gen_session (i : ℕ) :
    DynSessRedGenOK (FsG Pt ℓ) hWin C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n)
        fsCapNat)
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  let _ : Inhabited MlKem := ⟨K⟩
  exact fig8RedGenOK1_fs_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fsAnsCap hWin hℓ hq32 hW) (fits_fsCapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedFSPriv_redOps ℓ C K Dh encPt encT decT lam qep q i)

/-- **10 / 10 `Fig8` `RedGenOK1 35`**: `dynFig8RedFSPrivCoin`. -/
theorem dynFig8RedFSPrivCoin_gen_session (i : ℕ) :
    DynSessRedGenOK (FsG Pt ℓ) hWin C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n)
        fsCapNat)
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  let _ : Inhabited MlKem := ⟨K⟩
  exact fig8RedGenOK1_fs_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fsAnsCap hWin hℓ hq32 hW) (fits_fsCapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynFig8RedFSPrivCoin_redOps ℓ C K Dh encPt encT decT lam qep q i)

/-- **6 / 9 `OuterDF` `RedGenOK1 35`**: `dynBFs`. -/
theorem dynBFs_gen_session (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DynSessRedGenOK (FsG Pt ℓ) hWin C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n)
        fsCapNat)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  let _ : Inhabited MlKem := ⟨K⟩
  exact fig8RedGenOK1_fs_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fsAnsCap hWin hℓ hq32 hW) (fits_fsCapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynBFs_redOps ℓ C Dh encPt encT lam qep q stage la j tL t)

/-- **9 / 9 `OuterDF` `RedGenOK1 35`**: `dynBFsU`. -/
theorem dynBFsU_gen_session (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DynSessRedGenOK (FsG Pt ℓ) hWin C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n)
        fsCapNat)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  let _ : Inhabited MlKem := ⟨K⟩
  exact fig8RedGenOK1_fs_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fsAnsCap hWin hℓ hq32 hW) (fits_fsCapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (dynBFsU_redOps ℓ C Dh encPt encT lam qep q stage la j tL par t)

end GenFs

/-! ### `(idA, idB)`-Independent `SessRedParams`, `dynSessionRAMReds`, & `dynSessionRAMFamily` -/

section MkDynRedParams

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)

/-- Generic `(idA, idB)`-independent `SessRedParams` for dynamic `Fig8G` reductions. -/
@[expose] def mkDynFig8RedParams
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ := dynFig8XS ℓ n q) :
    SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
  mkSessRedParams w hw0 qc
    (nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (sessBaseExtCodeC w hw0 qc)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF)

/-- Generic `(idA, idB)`-independent `SessRedParams` for dynamic `SessG ℓ` outer simulators. -/
@[expose] noncomputable def mkDynOuterSessRedParams
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
  let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let EC := sessBaseExtCodeC w hw0 qc
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  { B := 35, E := E_spqr, EC := EC
    rc := nativeRC E_spqr EC RL
      (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
        (outerSessTS ℓ))
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }

/-- Generic `(idA, idB)`-independent `SessRedParams` for dynamic `Fig8DFG` reductions. -/
@[expose] noncomputable def mkDynOuterDFRedParams
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
  mkSessRedParams w hw0 qc
    (nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (sessBaseExtCodeC w hw0 qc)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF)

end MkDynRedParams

/-- Compile any dynamic `Fig8G` reduction (`dynInTy .unit`) into an `OracleRAMTransducer`. -/
@[expose] def compileDynFig8Red {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ := dynFig8XS ℓ n q) : OracleRAMTransducer :=
  compileFig8Adv w (mkDynFig8RedParams C K Dh encPt encT decT lam I w hw0 n q qc R₀ xS) R₀

/-- Compile any dynamic `SessG ℓ` outer simulator (`dynInTy .unit`) into an `OracleRAMTransducer`. -/
@[expose] noncomputable def compileDynOuterSessRed {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : OracleRAMTransducer :=
  compileSessAdv w (mkDynOuterSessRedParams C K Dh encPt encT decT lam I w hw0 n q extraTbl qc R) R

/-- Compile any dynamic `Fig8DFG` reduction (`dynInTy .unit`) into an `OracleRAMTransducer`. -/
@[expose] noncomputable def compileDynOuterDFRed {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) : OracleRAMTransducer :=
  compileFig8Adv w (mkDynOuterDFRedParams C K Dh encPt encT decT lam I w hw0 n q qc R₀) R₀

/-- Complete `10 / 10` `(idA, idB)`-independent compiled `Fig8RAMReds` bundle. -/
@[expose] noncomputable def dynFig8CompiledReds (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) (xS : ℕ := dynFig8XS ℓ n q) : Fig8RAMReds :=
  let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
  let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
  let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  { challSim := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qcF8
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS
    privRedB i := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qcF8
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS
    redCKAAuth tL := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q
      qcCka (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) xS
    redPRNGAuth tL t := compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n q qcPrng (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) xS
    redFSAuth stage la j tL t := compileDynFig8Red C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS
    redCKAPriv tL i := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n q qcCka (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS
    redCKAPrivU tL i := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n q qcCka (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS
    redPRNGPriv tL i := compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n q qcPrng (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS
    redFSPriv i := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n q qcFs (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS
    redFSPrivCoin i := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n q qcFs (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS }

/-- Complete `9 / 9` `(idA, idB)`-independent compiled `OuterDFCompiled` bundle. -/
@[expose] noncomputable def dynOuterDFCompiled (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    OuterDFCompiled :=
  let qcSimF8 := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  let qcSimDF := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
    fig8CapNat
  let qcDF := dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let qcCka := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  let qcPrng := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  let qcFs := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  { simFig8 := compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q
      extraTbl qcSimF8 (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
    simDeliverForge := compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      w hw0 n q extraTbl qcSimDF
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
    challSimDF := compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q
      qcDF (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    B_cka tL t := compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q
      qcCka (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)
    B_prng tL t := compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q
      qcPrng (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)
    B_fs stage la j tL t := compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n q qcFs (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
    B_cka_u tL par := compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n q qcCka (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)
    B_prng_u tL par t := compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n q qcPrng (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)
    B_fs_u stage la j tL par t := compileDynOuterDFRed C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) }

/-- Complete `34 / 34` `(idA, idB)`-independent dynamic `SessionRAMReds` bundle. -/
@[expose] noncomputable def dynSessionRAMReds (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (xSFig8 : ℕ := dynFig8XS ℓ n q) : SessionRAMReds :=
  let dDF := dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl
  { spk := dynSpkCompiledReds ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl
      hop2PrgParams hop2PrfParams n qep q
    fig8 := dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q xSFig8
    fs := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    simFig8 := dDF.simFig8
    simDeliverForge := dDF.simDeliverForge
    epoch0Red := compileSessCoinBase w
      (mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
        (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    uniformStartRed := compileSessCoinBase w
      (mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
        (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    challSimDF := dDF.challSimDF
    B_cka := dDF.B_cka
    B_prng := dDF.B_prng
    B_fs := dDF.B_fs
    B_cka_u := dDF.B_cka_u
    B_prng_u := dDF.B_prng_u
    B_fs_u := dDF.B_fs_u }

/-- Complete `34 / 34` `SessionRAMFamily Pt` built by wrapping `dynSessionRAMReds`. -/
@[expose] noncomputable def dynSessionRAMFamily (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w hw0 extraTbl n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (xSFig8 : ℕ → ℕ := dynFig8XS ℓ n) : SessionRAMFamily Pt :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    wrapSessionRAMReds w idA idB
      (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl
        (hop2PrgParams C K Dh encPt encT decT lam qep q)
        (hop2PrfParams C K Dh encPt encT decT lam qep q)
        (xSFig8 q))

end Group3Fig8OuterDF

end Computational.Proofs.WordRAM.Session.DynIdsTransducers
