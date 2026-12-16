/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall appears in exported theorems
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import SampW / SampL appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynOuterCoinCompiledTight appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import QueryW / QueryL appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp  -- proof-setup: allow-public-import coinSmallTag, clampQueryCode, liftSessCoinBaseRed, spkCapOpB appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK  -- proof-setup: allow-public-import mkSpkSessBaseParamsTight and sessGameCodecCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import flatPtCodecCode, spkPureRestQueryCode, spkLeakRedUParams appear in exported theorems
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinCapsOps
import Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK
import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Unified `SessStaticOK` for `epoch0Red`, `spkLeakRed`, and `spkLeakRedU` (`SpkEpoch0SessStaticOK`)

**Not trusted.** Proof-side only. Collects static code caps (`SessStaticOK`) and supporting
codec/query/sampler caps for the outer-coin epoch-0, SPK leak, and `spkLeakRedU` reductions.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq orE)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open OracleComp OracleSpec
open ReductionDsl (BV256 Comp CostedReduction Expr PtT Ty atomicSessionOps atomicSig
  coinOnlyIface e2eSessionCodec extractPtPrfBaseIface)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal epoch0DistinguisherProgHalted_size_raw_le
  initEpoch0GsTrackC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal spkLeakRedRInProgHaltedReal_handle_size
  spkLeakRedRInProgHaltedReal_init_size)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkHaltedStTy
  spkInitHaltedC_size_le)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExtWOp RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extL compEMF_extR compEMF_extWOp_K)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryR QueryW SampL SampR SampW
  asmExtCodeC asmExtLC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L
  concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR_L
  atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.PqQuerySer (primW_codeQueryN sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (extractPtPrfChalSer regQ_ge13 tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynPatchInitOnlyRed
  dynSpkLeakRedTier1)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynOuterCoinCompiledTight)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq nativeRC_pcCaps navLen navStepsLen prefixedFlatSer_len_eq sLayPtDesLen_eq
  sLayPtPlainLen sp_flatSer sp_phaseDesCode sp_prefixedFlatSer sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extL sumInl_extR sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR liftSessBaseRed
  liftSessCoinBaseRed reSampEC sessBaseIface sessBaseReSampFn sessCoinBaseIface
  sessCoinBaseReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB
  reSamp_liftSessCoinBaseRed_opWK)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag ptSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryL sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (liftSessCoinBaseRed_queriesIn_small)
open Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
  (sessBasePtPrfQueryCodeTight_clamp_queryL_4225 sessBasePtPrfQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps (sessSpqrSplit_extL
  sessSpqrSplit_extR)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrSplit_extWOp_K)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv compileSessBaseAdv
  compileSessCoinBase extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode regLen_ge13
  sLayPtPhaseDesLen sessPureExtCode v1SessionRedsHaltedClamped_epoch0Red)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst (dynPatchInitOnlyRed_size_le)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK (hop2Prf_desLen_rIn_le
  liftSessBasePt_nodes_lit_bounds liftSessCoinBase_nodes_lit_bounds
  preReSampAtomicSampCodePt_R16 preReSampAtomicSampCode_R16' reSamp_liftSessBaseRedPt_opWK
  reSamp_liftSessBaseRedPt_queriesIn_small sessBasePtPrfQueryCodeTight_R16'
  sessBasePtPrf_clamp_extWLC sessCoinBaseQueryCodeTight_R16' sessCoinBase_clamp_extWLC
  spkSess_reSampClamp_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode liftRestRed_spkLeakU_eq
  spkLeakRedUParams spkLeakUCap spkLeakUPreReSampProg spkPhaseSlack spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (dynEpoch0Red_capOps
  spkLeak_widthCapOps)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessBaseParamsTight
  mkSpkSessCoinParamsTight sessBasePtPrfQueryCodeTight sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compReq_reSampC nativeRC_reSampR_eq
  spkSessDst spkSessFB spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK

/-! ## §1. Shared `ExtR 16` & `compReq ≤ 16 · compNodes` -/

private theorem extR16_sessSpqr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ExtR 16 (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  have h := sessSpqrSplit_extR C K Dh encPt encT decT lam hw64
  ⟨fun K ra rb => (h.findB K ra rb).trans (by omega),
   fun K ra rb => (h.anyB K ra rb).trans (by omega),
   fun K ra rb => (h.mapB K ra rb).trans (by omega),
   fun K ra rb rc => (h.foldrB K ra rb rc).trans (by omega),
   fun o ra => (h.op o ra).trans (by omega)⟩

theorem spkCoin_compReq_le_nodes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode))
      (reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0) cm) ≤
      16 * compNodes (reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0) cm) := by
  rw [compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16) (extR16_sessSpqr hw64 C K Dh encPt encT decT lam)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R16' w hw0)
      (sessCoinBaseQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16))) _

theorem spkLeakPt_compReq_le_nodes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode))
      (reSampC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0) cm) ≤
      16 * compNodes (reSampC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0) cm) := by
  rw [compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16) (extR16_sessSpqr hw64 C K Dh encPt encT decT lam)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCodePt_R16 w hw0)
      (sessBasePtPrfQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16))) _

/-! ## §2. Epoch-0 (`dynEpoch0Red`) & Generic Coin `SessStaticOK` -/

theorem epoch0_desLen_rIn_le {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen (dynInTy (.prod BV256 BV256)) ≤ 1500 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen (dynInTy (.prod BV256 BV256)) ≤ 1500
  have hb : adm ℓ Pt (dynInTy (.prod BV256 BV256)) = true := rfl
  dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen, BV256, aSortDesLen]; norm_num

theorem compileSessCoinBase_spk_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    compileSessCoinBase w (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) Rl
        (nativeRC E (reSampEC f EC₀) Rl cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
  intro E EC₀ f cc Rl; rw [nativeRC_reSampR_eq, compileRedB_reSampR]; rfl

theorem spkCoin_sessStaticOK_of {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    SessStaticOK (compileSessCoinBase w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let Rb := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let Rl := reSampR f Rb
  have hb := liftSessCoinBaseRed_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB hRO)
  have hU : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
        (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      (fun g => coinSmallTag g = true) Rl :=
    ⟨(queriesIn_reSampC f _ _).mpr hb.init, (queriesIn_reSampC f _ _).mpr hb.handle,
      (queriesIn_reSampC f _ _).mpr hb.finish⟩
  obtain ⟨hLN, hLL⟩ := liftSessCoinBase_nodes_lit_bounds hw0 R
  obtain ⟨hECW, hECL⟩ := sessCoinBase_clamp_extWLC hWin hw0 hQW hQL
  rw [compileSessCoinBase_spk_eq hw0 R]
  exact spkSess_reSampClamp_sessStaticOK_of hWin hn hℓ hPt hw0 f coinSmallTag
    (preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) Rl hU
    (fun hwN => sessSpqrSplit_extWOp_K C K Dh encPt encT decT lam hWin.1 (by omega) hwN)
    (sessSpqrSplit_extL C K Dh encPt encT decT lam hWin.1 le_rfl)
    hECW hECL hrIn (reSamp_liftSessCoinBaseRed_opWK hℓ f hRO)
    (by dsimp only [Rl, Rb, f] at hLN ⊢; omega) (by dsimp only [Rl, Rb, f] at hLL ⊢; omega)
    (spkCoin_compReq_le_nodes hWin.1 hw0 Rb.init)
    (spkCoin_compReq_le_nodes hWin.1 hw0 Rb.handle)
    (spkCoin_compReq_le_nodes hWin.1 hw0 Rb.finish)

theorem dynEpoch0Red_size_le_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).size ≤ 7758016 := by
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have hEq : R₀ = epoch0DistinguisherProgHalted (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) :=
    v1SessionRedsHaltedClamped_epoch0Red ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  have hEqR : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    rw [hEq]; unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  have hraw := epoch0DistinguisherProgHalted_size_raw_le (Pt := Pt)
    C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)
  rw [← hEq] at hraw
  have hInit : R₀.init.size ≤ 5200 := by
    rw [hEqR]
    exact initEpoch0GsTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  change (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).size ≤ _
  omega

theorem dynEpoch0Red_sessStaticOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  exact spkCoin_sessStaticOK_of hWin hn hℓ hPt hw0 _
    (dynEpoch0Red_capOps C K Dh encPt encT decT lam qep q)
    (dynEpoch0Red_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam)
    (epoch0_desLen_rIn_le hw0)
    (sessCoinBaseQueryCodeTight_clamp_queryW hw0 (by have := hWin.2; omega) (by omega)
      (by omega) (by omega) (by omega))
    (sessCoinBaseQueryCodeTight_clamp_queryL hw0 le_rfl)

/-! ## §3. SPK Leak (`dynSpkLeakRedTier1`) `SessStaticOK` -/

theorem dynSpkLeakRedTier1_size_le_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).size ≤ 1900000 := by
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q)
  have hEqT : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hI : R₀.init.size ≤ 6000 := by
    rw [hEqT, spkLeakRedRInProgHaltedReal_init_size]
    exact spkInitHaltedC_size_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam
  have hH : R₀.handle.size ≤ 1730000 + 130 * 76 + 76 + 18 * 76 + 9 * 76 := by
    rw [hEqT, spkLeakRedRInProgHaltedReal_handle_size]
    have := spkStepHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q)
    omega
  have hF : R₀.finish.size ≤ 100 := by
    rw [hEqT]
    change (Comp.ret (orE (boolEq (.fst (.snd (.snd (.fst .v0)))) .v1)
      (.fst (.snd (.snd (.snd (.fst .v0))))) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [spkHaltedStTy ℓ Pt, .bool]
        .bool)).size ≤ 100
    dsimp only [orE, boolEq, Comp.size, Expr.size, Expr.v0, Expr.v1]; decide
  have hR₀ : R₀.size = R₀.init.size + R₀.handle.size + R₀.finish.size := rfl
  dsimp only [dynSpkLeakRedTier1]; dsimp only [R₀] at hSz hI hH hF hR₀; omega

private theorem spkLeakPt_sessStaticOK_of {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512) (hw0 : 0 < w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7759816)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    SessStaticOK (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let qc := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode
    (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
    rfl w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) sc qc
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let Rb := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  let Rl := reSampR f Rb
  have hOpsL := reSamp_liftSessBaseRedPt_opWK hℓ f hRO
  obtain ⟨hLN, hLL⟩ := liftSessBasePt_nodes_lit_bounds hw0 R
  obtain ⟨hECW, hECL⟩ := sessBasePtPrf_clamp_extWLC hWin hw0 hQW hQL
  have hEq : compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) (reSampR f Rb)
        (nativeRC E (reSampEC f EC₀) (reSampR f Rb) cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
    rw [compileRedB_reSampR f 35 w E EC₀ Rb, nativeRC_reSampR_eq f E EC₀ Rb]; rfl
  rw [hEq]
  exact spkSess_reSampClamp_sessStaticOK_of hWin hn hℓ hPt hw0 f ptSmallTag sc qc E Rl
    (reSamp_liftSessBaseRedPt_queriesIn_small f hRO)
    (fun hwN => sessSpqrSplit_extWOp_K C K Dh encPt encT decT lam hWin.1 (by omega) hwN)
    (sessSpqrSplit_extL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hWin.1 le_rfl)
    hECW hECL hrIn ⟨hOpsL.1, hOpsL.2.1, hOpsL.2.2⟩
    (by dsimp only [Rl, Rb, f] at hLN ⊢; omega) (by dsimp only [Rl, Rb, f] at hLL ⊢; omega)
    (spkLeakPt_compReq_le_nodes hWin.1 hw0 Rb.init)
    (spkLeakPt_compReq_le_nodes hWin.1 hw0 Rb.handle)
    (spkLeakPt_compReq_le_nodes hWin.1 hw0 Rb.finish)

theorem spkLeak_sessStaticOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)) := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hWin.2)).trans (by omega)
  exact spkLeakPt_sessStaticOK_of hWin hn hℓ hPt hw0 _
    (spkLeak_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q)
    ((dynSpkLeakRedTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans (by norm_num))
    (hop2Prf_desLen_rIn_le hw0)
    (sessBasePtPrfQueryCodeTight_clamp_queryW hw0 hwN (by omega) (by omega) (by omega) (by omega))
    (sessBasePtPrfQueryCodeTight_clamp_queryL_4225 hw0)

/-! ## §4. `spkLeakRedU` Codec, Query, Sampler & `SessStaticOK` Caps -/

theorem flatPtCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (flatPtCodecCode ℓ Pt w hw0 tD tS) N := by
  have h1 : 1 ≤ N := by omega
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · dsimp only [flatPtCodecCode] at ho ⊢
    by_cases h : adm ℓ Pt t = true
    · simp only [h, ↓reduceDIte] at ho ⊢; unfold sLayPtPhaseDesLen at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN t (adm_noTbl t h) o
        (by simp only [Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesLen]; omega)
    · simp only [h]; trivial
  · dsimp only [flatPtCodecCode] at ho ⊢
    by_cases h : tyFlat t = true
    · simp only [h, ↓reduceDIte] at ho ⊢
      exact sp_nwSerCode _ regX o h1 hwN ho (sp_flatSer regLen_ge13 _ h [] _ (by omega))
    · simp only [h]; trivial

theorem flatPt_desLen_unit {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen .unit = 14 := by
  have hb : adm ℓ Pt Ty.unit = true := rfl
  dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, sLayPtPhaseDesLen, sLayPtDesLen_eq,
    sLayPtPlainLen]

theorem flatPt_desLen_PtT {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen (PtT (ℓ := ℓ) (Pt := Pt)) = 46 := by
  have hb : adm ℓ Pt (PtT (ℓ := ℓ) (Pt := Pt)) = true := rfl
  dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, sLayPtPhaseDesLen, sLayPtDesLen_eq,
    sLayPtPlainLen, PtT, aSortDesLen]

theorem flatPt_desLen_bool {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen .bool = 30 := by
  have hb : adm ℓ Pt Ty.bool = true := rfl
  dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, sLayPtPhaseDesLen, sLayPtDesLen_eq,
    sLayPtPlainLen]

theorem flatPt_serLen_bv256 {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen (BV256 (ℓ := ℓ) (Pt := Pt)) = 39 := by
  have hb : tyFlat (BV256 (ℓ := ℓ) (Pt := Pt)) = true := rfl
  dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, flatSer_len_eq, flatSerLen, navLen,
    navStepsLen, BV256]

theorem flatPt_serLen_bool {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen .bool = 23 := by
  have hb : tyFlat (Ty.bool (S := atomicSig ℓ Pt)) = true := rfl
  dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, flatSer_len_eq, flatSerLen, navLen,
    navStepsLen]

section SpkLeakU
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem preReSampAtomicSampCode_sessRest_W {N : ℕ} (hw0 : 0 < w) (hN1 : 1 ≤ N)
    (hcap : wordCap w ≤ N) (h512 : 512 ≤ N) :
    SampW N (preReSampAtomicSampCode
      (J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0) :=
  ⟨fun s => (atomicSampCodeR_W (I := { sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt)) with
    smp := Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) }) hw0 hN1 hcap h512).primW s⟩

theorem preReSampAtomicSampCode_sessRest_L {CL : ℕ} (hw0 : 0 < w) (hw : 35 ≤ w) (hC : 75 ≤ CL) :
    SampL CL (preReSampAtomicSampCode
      (J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0) :=
  ⟨fun s => (atomicSampCodeR_L (I := { sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt)) with
    smp := Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) }) hw hC).len_le s⟩

theorem spkPureRestQueryCode_queryW {N : ℕ} (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : spkLeakUCap ≤ N) :
    QueryW N (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap) where
  primW g := by
    by_cases hg : g = .inl (.inr (.inr ()))
    · subst hg
      exact primW_codeQueryN
        (fun o ho => ⟨nwSerCode_length _ regX o,
          sp_nwSerCode _ regX o (by omega) hwN ho (by
            dsimp only [extractPtPrfChalSer] at ho ⊢
            exact sp_prefixedFlatSer regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl (o + 5)
              (by omega))⟩)
        (fun _ ho => sp_pqLenGuardBlk hcap ho)
        (fun o ho => ⟨sLayPtDesCode_length w hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) trivial o,
          sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN (BV256 (ℓ := ℓ) (Pt := Pt)) trivial o ho⟩)
    · have h1 : (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap).gQ g =
          fun _ _ _ => [] := by dsimp only [spkPureRestQueryCode]; split; exact absurd rfl hg; rfl
      have h2 : (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap).lQ g = 0 := by
        dsimp only [spkPureRestQueryCode]; split; exact absurd rfl hg; rfl
      rw [h1, h2]; exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩

private theorem spkPureRestQueryCode_queryL {C_L : ℕ} (hC : 4225 ≤ C_L) (hw0 : 0 < w) :
    QueryL C_L (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap) where
  len_le g := by
    by_cases hg : g = .inl (.inr (.inr ()))
    · subst hg
      have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
          12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
        prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
      dsimp only [spkPureRestQueryCode]; erw [sLayPtDesLen_eq, hdom]
      exact le_trans (Nat.le_of_ble_eq_true rfl) hC
    · have h2 : (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap).lQ g = 0 := by
        dsimp only [spkPureRestQueryCode]; split; exact absurd rfl hg; rfl
      rw [h2]; omega

private def spkUOpW : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun o => 6922 + 2 * (ReductionDsl.atomicPureOps ℓ Pt).cost o) (fun _ => 0))
    (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

end SpkLeakU

theorem spkLeakRedU_sessStaticOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK (compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ)) := by
  have hw64 : 64 ≤ w := hWin.1
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have := Nat.lt_two_pow_self (n := w); omega
  have hcapW : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  have h512 : 512 ≤ 2 ^ 192 + 2 ^ 37 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hℓN : 8 * ℓ ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hcapU : spkLeakUCap ≤ 2 ^ 192 + 2 ^ 37 := by unfold spkLeakUCap; norm_num
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode
      (J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0)
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap)
    concreteCompMapCfmCode
  have hEL : ExtL 4225 E :=
    sumInl_extL (sumInl_extL (sumInl_extL (sumInl_extL (compEMF_extL ℓ Pt w hw64 le_rfl))))
  have hER : ExtR 7 E :=
    sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR (compEMF_extR ℓ Pt w hw64))))
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (spkUOpW (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) E :=
    sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp
      (compEMF_extWOp_K ℓ Pt w hw64 (by norm_num) hwN))))
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) EC :=
    asmExtWC _ _ _ (by norm_num) (preReSampAtomicSampCode_sessRest_W hw0 (by norm_num) hcapW h512)
      (spkPureRestQueryCode_queryW hw0 hwN h512 hPtN hℓN hcapU) (concreteCompMapCfmCode_W (by norm_num))
  have hECL : ExtLC 4225 EC :=
    asmExtLC _ _ _ (by decide) (preReSampAtomicSampCode_sessRest_L hw0 (by omega) (by decide))
      (spkPureRestQueryCode_queryL le_rfl hw0) (concreteCompMapCfmCode_L (by decide))
  have hERC : ExtRC 7 EC :=
    asmExtRC _ _ _ (by decide) ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩
      ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩ (concreteCompMapCfmCode_R le_rfl)
  have hRw := liftRestRed_spkLeakU_eq ℓ Pt C K Dh encPt encT decT lam
    (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT
      decT lam)
  let Rp := spkLeakUPreReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT
      decT lam)
  have kI := compLen_le_nodes E EC (by decide) hEL hECL Rp.init
  have kS := compLen_le_nodes E EC (by decide) hEL hECL Rp.handle
  have kF := compLen_le_nodes E EC (by decide) hEL hECL Rp.finish
  have dU := flatPt_desLen_unit (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dQ := flatPt_desLen_PtT (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dB := flatPt_desLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sR := flatPt_serLen_bv256 (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sB := flatPt_serLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  unfold compilePureRestAdv
  refine compileRedB_sessStaticOK_of (C := 4225) (cP := 1600) (D := 2) (Qr := 7) (Nn := 16)
    (Lw := 16) (Wop := 0) (opW := spkUOpW) E EC _ _ (by norm_num) (by norm_num) hwN
    (by decide) hEW hECW hEL hECL ?_ ⟨le_refl _, le_refl _, le_refl _⟩ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nativeRC_pcCaps (cP := 1600) (by norm_num) E EC _ _
      (flatPtCodecCode_small hw0 hwN h512 hPtN hℓN) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dU, sR]; norm_num) (by rw [dQ, sR]; norm_num) (by rw [dB, sB]; norm_num)
      (by rw [hRw, dU, sR]; have nI : compNodes Rp.init = 7 := rfl; dsimp only [Rp] at kI nI; omega)
      (by rw [hRw, dQ, sR]; have nS : compNodes Rp.handle = 7 := rfl; dsimp only [Rp] at kS nS; omega)
      (by rw [hRw, dB, sB]; have nF : compNodes Rp.finish = 2 := rfl; dsimp only [Rp] at kF nF; omega)
  · rw [hRw]; exact ⟨compReq_le_nodes E EC (by decide) hER hERC _,
      compReq_le_nodes E EC (by decide) hER hERC _, compReq_le_nodes E EC (by decide) hER hERC _⟩
  · rw [hRw]; exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩
  · rw [hRw]; exact Nat.le_of_ble_eq_true rfl
  · rw [hRw]; exact Nat.le_of_ble_eq_true rfl

end Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
