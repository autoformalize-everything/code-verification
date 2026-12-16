/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall and wideSum appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessCoinCapsLib  -- proof-setup: allow-public-import compNodes, compLitW, and reSampR appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessCoinCapsOps  -- proof-setup: allow-public-import spkCapOpB, sessSpqrOpWK, and liftSessBaseRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp  -- proof-setup: allow-public-import coinSmallTag, ptSmallTag, clampQueryCode, liftSessCoinBaseRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK  -- proof-setup: allow-public-import sessSpqrOpWK appears in exported ExtWOp signatures
public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst  -- proof-setup: allow-public-import dynHop2PrgRedKTier1, dynHop2PrfRedKTier1, and mkSpkSessBaseParamsTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkSessCodec  -- proof-setup: allow-public-import sessGameCodecCode, nativeRC, and CodecCode appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Shared SPK Phase-Code, PtPrf-Lift, and Hop-2 Static Caps (`Session/DynSpkRegimeStaticOK`)

**Not trusted.** Consolidates `SpkSessPcCaps`, `SpkPtPrfLiftCaps`, `SpkHop2PrgSessStaticCaps`,
`SpkHop2PrgSessStaticOK`, and `SpkHop2PrfSessStaticOK` into one compact shared static-cap module:

1. **`§1` `sessGameCodecCode` `CodecSmall` & `spkSess_nativeRC_pcCaps`** (`cP = 1600`);
2. **`§2` PtPrf-lift node/literal-width/query/operator caps** (`compNodes ≤ 32×`, `compLitW ≤ 3×`,
   `ptSmallTag`, `sessSpqrOpWK ≤ 155922`);
3. **`§3` `hop2ExtCode_extWOp_K`, `compLitW_unqueryPtEqC_eq`, & unified tight Hop-2 size bounds**;
4. **`§4` Unified clamped-`reSamp` `SessStaticOK` engine & Hop-2 PRG/PRF instances** (`#22`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 Comp CostedReduction Expr GameCodec GhostStT Iface Ops Sig Ty
  atomicSessionOps atomicSig bits coinOnlyIface e2eSessionCodec extractPtPrfBaseIface recvResultT)
open SessionPrim (sessPrimSpec)

open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  size_hop2StepTrackC spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC hop2StepTrackC hstBase size_hop2InitBodyTrackC_le size_hop2InitPrfTrackC_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxBad hop2ChallTy
  prfOracleMode prgCoinMode stAux)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExtWOp RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW SampCode
  SampR asmExtCodeC asmExtLC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L
  concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC
  queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC queriesIn_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (genW_blobEq)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerPost nwSerPre)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer spqrOpFlat tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  dynPatchInitOnlyRed)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq nativeRC_pcCaps navLen navStepsLen phaseDesLen sLayPtDesLen_eq sLayPtPlainLen
  sessSmallHmacOpB sp_flatSer sp_phaseDesCode sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt
  liftSessBaseRed liftSessCoinBaseRed noSamp noSamplePt_sessPt_liftC ptStbl reSampEC sessBaseIface
  sessBaseReSampFn sessCoinBaseIface sessCoinBaseReSampFn sessPtIface withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_dropSamplePtC compLitW_le_four_size
  compLitW_liftC_le compLitW_liftSessCoinBase_finish_le compLitW_liftSessCoinBase_handle_le
  compLitW_liftSessCoinBase_init_le compLitW_reSampC compNodes_liftSessCoinBase_finish_le
  compNodes_liftSessCoinBase_handle_le compNodes_liftSessCoinBase_init_le sessTbl_post_exprNodes
  sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (reSamp_liftSessCoinBaseRed_opWK
  redOps_sessSmallHmacOpB_of_spkCapOpB sessSpqrOpWK_le_of_sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag ptSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryL sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq hop2Coin_redQueriesIn_small
  queriesIn_unqueryPtEqC_of)
open Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
  (sessBasePtPrfQueryCodeTight_clamp_queryL_4225 sessBasePtPrfQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK
  sessSpqrSplit_extWOp_K)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessBaseAdv compileSessCoinBase
  extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  reSampEC_sessBase_eq reSampEC_sessCoinBase_eq regLen_ge13 sLayPtPhaseDesLen sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst (dynPatchInitOnlyRed_size_le)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (PtEqTagWit compNodes_unqueryPtEqC_le
  compOps_unqueryPtEqC compileSessBaseAdv_hop2_eq compileSessCoinBase_hop2_eq hop2ExtCode
  hop2ExtCode_extL hop2ExtCode_extR16 mkHop2CoinParamsTight mkHop2PtPrfParamsTight mkPtEqRet oPtEq
  ptEqTagBase? ptEqTagCoin? reSampC_unqueryPtEqC_eq unqueryPtEqC unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (compOps_dropSamplePtC_coin_cap
  hop2Prf_widthCapOps hop2Prg_widthCapOps)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assoc5Code assocSumCode assocSumInlArm
  assocSumInlInrArm assocSumInrArm serSumStepCode serSumStepCode_length sessGameCodecCode smQ0 smQ1
  smQ23 smQDesCode smQDesLen smQL smRArm0Code smRArm0Code_length smRArm0Len smRArm1Code
  smRArm1Code_length smRArm1Len smRArm2Code smRArm2Code_length smRArm2Len smRBodyCode smRBodyLen
  smRSerCode smRSerLen sumL5)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (isPtEqOp sessBasePtPrfQueryCodeTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_le_size compNodes_liftC_le compReq_reSampC spkSessDst spkSessFB spkSessHB spkSessTD
  spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB spkPureCapB
  spkPureCapB_cost_le)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK

/-! ## §1. `sessGameCodecCode` `CodecSmall` & `spkSess_nativeRC_pcCaps` -/

section PcCaps

private theorem sp_iteC' {N o lE lT : Nat} {cnd : MainSecurity.RAMCond numRegs}
    {E T : Nat → List (MainSecurity.RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N) (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

private theorem sp_nwSerCode' {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode; simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega

private theorem sp_assocSumCode' {N o : Nat} (h1 : 1 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (assocSumCode o) := by
  unfold assocSumCode; rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_iteC' (lE := 5) (lT := 16) rfl (by simp [assocSumInlArm, assocSumInlInrArm, iteC])
    (by omega) (by simp [assocSumInrArm, SmallP, SmallF]) ?_
  unfold assocSumInlArm; rw [smallP_append]
  exact ⟨by simp [SmallP, SmallF],
    sp_iteC' (lE := 11) (lT := 0) rfl rfl (by omega)
      (by simp [assocSumInlInrArm, SmallP, SmallF]) trivial⟩

private theorem sp_serSumStepCode {N lA lB : Nat} {serA serB : Nat → List (MainSecurity.RAMInstr numRegs)}
    (hAl : ∀ o, (serA o).length = lA) (hBl : ∀ o, (serB o).length = lB)
    (hA : ∀ o, o + lA ≤ N → SmallP N (serA o)) (hB : ∀ o, o + lB ≤ N → SmallP N (serB o))
    (h1 : 1 ≤ N) (o : Nat) (ho : o + (7 + lA + lB) ≤ N) :
    SmallP N (serSumStepCode serA serB o) := by
  unfold serSumStepCode; rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_iteC' (lE := 2 + lB) (lT := lA)
    (by simp only [List.length_append, List.length_cons, List.length_nil, hBl])
    (hAl _) (by omega) ?_ (hA _ (by omega))
  rw [smallP_append]; exact ⟨by simp [SmallP, SmallF], hB _ (by omega)⟩

private theorem sp_smRBodyCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (h1 : 1 ≤ N) (hwN : w ≤ N)
    (o : Nat) (ho : o + smRBodyLen ℓ Pt w ≤ N) : SmallP N (smRBodyCode ℓ Pt w o) := by
  have a0 : ∀ o, o + smRArm0Len ℓ Pt w ≤ N → SmallP N (smRArm0Code ℓ Pt w o) := fun o ho => by
    unfold smRArm0Code; rw [smallP_append]; unfold smRArm0Len at ho
    exact ⟨by simp [SmallP, SmallF], sp_nwSerCode' _ regX (o + 1) h1 hwN (by omega)
      (sp_flatSer regLen_ge13 _ rfl [] _ (by omega))⟩
  have a1 : ∀ o, o + smRArm1Len ℓ Pt w ≤ N → SmallP N (smRArm1Code ℓ Pt w o) := fun o ho => by
    unfold smRArm1Code; rw [smallP_append]; unfold smRArm1Len at ho
    exact ⟨by simp [SmallP, SmallF]; omega, sp_nwSerCode' _ regX (o + 4) h1 hwN (by omega)
      (sp_flatSer regLen_ge13 _ rfl [] _ (by omega))⟩
  have a2 : ∀ o, o + smRArm2Len ℓ Pt w ≤ N → SmallP N (smRArm2Code ℓ Pt w o) := fun o ho => by
    unfold smRArm2Code; rw [smallP_append]; unfold smRArm2Len at ho
    exact ⟨by simp [SmallP, SmallF]; omega, sp_nwSerCode' _ regX (o + 5) h1 hwN (by omega)
      (sp_flatSer regLen_ge13 _ rfl [] _ (by omega))⟩
  have l0 := smRArm0Code_length ℓ Pt w
  have l1 := smRArm1Code_length ℓ Pt w
  have l2 := smRArm2Code_length ℓ Pt w
  have s3 := sp_serSumStepCode l1 l2 a1 a2 h1
  have l3 := serSumStepCode_length _ _ _ _ l1 l2
  have s2 := sp_serSumStepCode l1 l3 a1 (fun o ho => s3 o ho) h1
  have l4 := serSumStepCode_length _ _ _ _ l1 l3
  have s1 := sp_serSumStepCode l0 l4 a0 (fun o ho => s2 o ho) h1
  have l5 := serSumStepCode_length _ _ _ _ l0 l4
  have s0 := sp_serSumStepCode l0 l5 a0 (fun o ho => s1 o ho) h1
  unfold smRBodyCode; unfold smRBodyLen at ho; exact s0 o (by omega)

/-- **`CodecSmall N` for `sessGameCodecCode`**. -/
theorem sessGameCodecCode_small {ℓ FB w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : FB + 1 ≤ N) :
    CodecSmall (sessGameCodecCode ℓ Pt FB w hw0 tD tS) N := by
  have h1 : 1 ≤ N := by omega
  have hDes : ∀ t o, o + (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen t ≤ N →
      SmallP N ((flatPtCodecCode ℓ Pt w hw0 tD tS).des t o) := fun t o ho => by
    dsimp only [flatPtCodecCode] at ho ⊢
    by_cases h : adm ℓ Pt t = true
    · simp only [h, ↓reduceDIte] at ho ⊢; unfold sLayPtPhaseDesLen at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN t (adm_noTbl t h) o
        (by simp only [phaseDesLen]; omega)
    · simp only [h]; trivial
  have hSer : ∀ t o, o + (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen t ≤ N →
      SmallP N ((flatPtCodecCode ℓ Pt w hw0 tD tS).ser t o) := fun t o ho => by
    dsimp only [flatPtCodecCode] at ho ⊢
    by_cases h : tyFlat t = true
    · simp only [h, ↓reduceDIte] at ho ⊢
      exact sp_nwSerCode' _ regX o h1 hwN ho (sp_flatSer regLen_ge13 _ h [] _ (by omega))
    · simp only [h]; trivial
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · cases t with
    | sum _ _ =>
      change SmallP N (smQDesCode ℓ Pt w hw0 o)
      change o + smQDesLen ℓ Pt w hw0 ≤ N at ho
      unfold smQDesCode; unfold smQDesLen at ho; simp only [smallP_append]
      exact ⟨by simp [Computational.Proofs.WordRAM.Compile.Codec.desPrologue, SmallP, SmallF]; omega,
        by simp [SmallP, SmallF], sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ (o + 4) (by omega),
        by unfold assoc5Code; simp only [smallP_append];
           exact ⟨sp_assocSumCode' h1 (by omega), sp_assocSumCode' h1 (by omega),
             sp_assocSumCode' h1 (by omega)⟩⟩
    | unit => exact hDes .unit o ho
    | bool => exact hDes .bool o ho
    | nat => exact hDes .nat o ho
    | base x => exact hDes (.base x) o ho
    | opt x => exact hDes (.opt x) o ho
    | prod x y => exact hDes (.prod x y) o ho
    | list x => exact hDes (.list x) o ho
    | tbl x => exact hDes (.tbl x) o ho
  · cases t with
    | prod _ _ =>
      change SmallP N (smRSerCode ℓ Pt FB w o)
      change o + smRSerLen ℓ Pt w ≤ N at ho
      unfold smRSerCode; unfold smRSerLen at ho; rw [smallP_append]
      exact ⟨by simp [SmallP, SmallF]; omega, sp_smRBodyCode h1 hwN (o + 2) (by omega)⟩
    | unit => exact hSer .unit o ho
    | bool => exact hSer .bool o ho
    | nat => exact hSer .nat o ho
    | base x => exact hSer (.base x) o ho
    | opt x => exact hSer (.opt x) o ho
    | sum x y => exact hSer (.sum x y) o ho
    | list x => exact hSer (.list x) o ho
    | tbl x => exact hSer (.tbl x) o ho

/-- **Phase-code caps for any `SessG ℓ` reduction compiled with `sessGameCodecCode`**
(`cP = 1600`; the `compileRedB_sessStaticOK_of` `hpc` premise). -/
theorem spkSess_nativeRC_pcCaps {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn : Ty (atomicSig ℓ Pt)} {N FB w tD tS HB dst xI xS xF : ℕ}
    (hw0 : 0 < w) (hN15 : 15 ≤ N) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N)
    (hℓN : 8 * ℓ ≤ N) (hFB : FB + 1 ≤ N) (hHB : HB ≤ N) (hdst : dst ≤ N)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I _ (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hrIn : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen rIn ≤ 1500)
    (hLI : compLen E EC R.init + 1600 ≤ N) (hLS : compLen E EC R.handle + 1600 ≤ N)
    (hLF : compLen E EC R.finish + 1600 ≤ N) :
    let rc := nativeRC E EC R (sessGameCodecCode ℓ Pt FB w hw0 tD tS) FB HB dst xI xS xF
    ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ 1600 ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N := by
  have dQ : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen (e2eSessionCodec ℓ Pt).Q = 754 := by
    change smQDesLen ℓ Pt w hw0 = 754
    simp only [smQDesLen, sLayPtDesLen_eq, smQL, sLayPtPlainLen, aSortDesLen, smQ0, smQ1, smQ23,
      sumL5]
  have sR : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen (e2eSessionCodec ℓ Pt).R = 752 := by
    change smRSerLen ℓ Pt w = 752
    have h0 : (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []).len = 57 :=
      (flatSer_len_eq regLen_ge13 _ _ []).trans rfl
    have h1 : (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) rfl []).len = 243 :=
      (flatSer_len_eq regLen_ge13 _ _ []).trans rfl
    have h2 : (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) rfl []).len = 57 :=
      (flatSer_len_eq regLen_ge13 _ _ []).trans rfl
    simp only [smRSerLen, smRBodyLen, smRArm0Len, smRArm1Len, smRArm2Len]; omega
  have dB : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen .bool = 30 := by
    change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen .bool = 30
    have hb : adm ℓ Pt Ty.bool = true := rfl
    dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, sLayPtPhaseDesLen, sLayPtDesLen_eq,
      sLayPtPlainLen]
  have sU : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen .unit = 10 := by
    change (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen .unit = 10
    have hb : tyFlat (Ty.unit (S := atomicSig ℓ Pt)) = true := rfl
    dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, flatSer_len_eq, flatSerLen]
  have sB : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen .bool = 23 := by
    change (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen .bool = 23
    have hb : tyFlat (Ty.bool (S := atomicSig ℓ Pt)) = true := rfl
    dsimp only [flatPtCodecCode]; simp only [hb, ↓reduceDIte, flatSer_len_eq, flatSerLen, navLen,
      navStepsLen]
  exact nativeRC_pcCaps (cP := 1600) (FB := FB) (HB := HB) (dst := dst) (xI := xI) (xS := xS)
    (xF := xF) hN15 E EC R _ (sessGameCodecCode_small hw0 hwN h512 hPtN hℓN hFB)
    (by omega) hHB hdst (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end PcCaps

/-! ## §2. PtPrf-Lift Node, Literal-Width, Query & Operator Caps -/

section PtPrfLiftCaps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

theorem compNodes_reSamp_liftPt_le
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    compNodes (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
      (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I cm))) ≤ 32 * compNodes cm :=
  ((compNodes_reSampC_eq f _).le.trans
    (compNodes_dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _).le).trans
    (compNodes_liftC_le _ _ _ _ (sessTbl_post_exprNodes _ C K Dh encPt encT decT lam) cm)

theorem compLitW_reSamp_liftPt_le
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    compLitW (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
      (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I cm))) ≤ 3 * compLitW cm :=
  ((compLitW_reSampC f _).le.trans
    (compLitW_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _).le).trans
    (compLitW_liftC_le _ _ _ _ (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) cm)

theorem compNodes_liftSessBasePt_le
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    compNodes (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).init ≤
        32 * compNodes R.init ∧
      compNodes (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).handle ≤
        32 * compNodes R.handle ∧
      compNodes (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).finish ≤
        32 * compNodes R.finish :=
  ⟨compNodes_reSamp_liftPt_le f R.init, compNodes_reSamp_liftPt_le f R.handle,
    compNodes_reSamp_liftPt_le f R.finish⟩

theorem compLitW_liftSessBasePt_le
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    compLitW (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).init ≤
        3 * compLitW R.init ∧
      compLitW (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).handle ≤
        3 * compLitW R.handle ∧
      compLitW (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).finish ≤
        3 * compLitW R.finish :=
  ⟨compLitW_reSamp_liftPt_le f R.init, compLitW_reSamp_liftPt_le f R.handle,
    compLitW_reSamp_liftPt_le f R.finish⟩

private theorem queriesIn_all_pt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {U : J.Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t), QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_all_pt hU c, queriesIn_all_pt hU k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_all_pt hU b

private theorem queriesIn_dropSamplePtC_pt {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm → QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC_pt c _ h.1, queriesIn_dropSamplePtC_pt k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_pt b _ h

theorem reSamp_liftSessBaseRedPt_queriesIn_small
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => ptSmallTag g = true)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  have hs := redOps_sessSmallHmacOpB_of_spkCapOpB h
  have hQU : ∀ o, sessSmallHmacOpB (K := K) (decT := decT) o = true →
      ∀ (ho : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true),
      ptSmallTag (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) (Sum.inl ⟨o, ho⟩) = true := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) hQ _ <;> first | rfl | (cases o <;> exact hQ)
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    queriesIn_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (U := fun g => ptSmallTag (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) g = true)
      (fun _ _ => rfl) c (CompOps.mono hQU c hc) (queriesIn_all_pt (fun _ => rfl) c)
  have hb : RedQueriesIn (fun g => ptSmallTag g = true)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨queriesIn_dropSamplePtC_pt (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ (hlift R.init hs.1),
      queriesIn_dropSamplePtC_pt (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ (hlift R.handle hs.2.1),
      queriesIn_dropSamplePtC_pt (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ (hlift R.finish hs.2.2)⟩
  exact ⟨(queriesIn_reSampC f _ _).mpr hb.init, (queriesIn_reSampC f _ _).mpr hb.handle,
    (queriesIn_reSampC f _ _).mpr hb.finish⟩

theorem reSamp_liftSessBaseRedPt_opWK (hℓ : ℓ < 10 ^ 6)
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => spkPureCapB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) ho
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, spkCapOpB o = true →
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    rintro ((((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _) hQ
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    compOps_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.finish h.2.2)⟩
  have h' : RedOps P_pure (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) :=
    ⟨(compOps_reSampC f P_pure _).mpr hb.1, (compOps_reSampC f P_pure _).mpr hb.2.1,
      (compOps_reSampC f P_pure _).mpr hb.2.2⟩
  have hm : ∀ o, P_pure o → sessSpqrOpWK ℓ Pt o ≤ 155922 := fun o ho =>
    sessSpqrOpWK_le_of_sessLiftOpPred (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B := 74500)
      (fun _ hp => spkPureCapB_cost_le (Pt := Pt) hℓ hp) o ho
  exact ⟨CompOps.mono hm _ h'.1, CompOps.mono hm _ h'.2.1, CompOps.mono hm _ h'.2.2⟩

end PtPrfLiftCaps

/-! ## §3. `hop2ExtCode_extWOp_K`, `compLitW_unqueryPtEqC_eq`, & Tight Hop-2 Sizes -/

section Hop2Caps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem hop2ExtCode_extWOp_K {w N : ℕ} [BitCodec Pt] (hw64 : 64 ≤ w) (hwN : w ≤ N) :
    ExtWOp N (sessSpqrOpWK ℓ Pt)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have hN15 : 15 ≤ N := by omega
  have h0 : ExtWOp N (sessSpqrOpWK ℓ Pt)
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    sessSpqrSplit_extWOp_K C K Dh encPt encT decT lam hw64 hN15 hwN
  refine { findB := h0.findB, anyB := h0.anyB, mapB := h0.mapB, foldrB := h0.foldrB, op := fun o ga la ra La hA => ?_ }
  dsimp only [hop2ExtCode]
  by_cases hpt : isPtEqOp o = true
  · simp only [hpt, ↓reduceIte]
    have hW0 : sessSpqrOpWK ℓ Pt o = 0 := by
      rcases o with ((((p | _) | o') | _) | _) <;> first | rfl | exact Bool.noConfusion hpt
    rw [hW0, Nat.zero_add]; exact genW_blobEq hN15 hwN ga la ra La hA
  · simp only [hpt, Bool.false_eq_true, ↓reduceIte]; exact h0.op o ga la ra La hA

private theorem compLitW_mkPtEqRet {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)} (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    compLitW (mkPtEqRet (J := J) hp e) = exprLitW e := by
  rcases hp with ⟨rfl, rfl⟩; rfl

theorem compLitW_unqueryPtEqC_eq {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    compLitW (unqueryPtEqC ptEqTag? cm) = compLitW cm := by
  induction cm with
  | ret _ | sample _ _ => rfl
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => rfl
    | some hp => exact compLitW_mkPtEqRet hp e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, compLitW]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, compLitW]; rw [ih]

private theorem hop2Real_size_le {w n qep q k initB : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k < spkSwapHybridCount)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hInit : R₀.init.size ≤ initB) (hB : initB ≤ 6100)
    (hStep : R₀.handle.size ≤
      7540000 + 450 * bits q + 2 * bits (q + 1) + 36 * bits (qepClamp qep q) +
        45 * bits (qepClamp qep q + 1) + 6 * bits k)
    (hFin : R₀.finish.size ≤ 20) :
    (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).size ≤
      7650000 + 18 * initB + 16 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hR₀ : R₀.size = R₀.init.size + R₀.handle.size + R₀.finish.size := rfl
  omega

theorem dynHop2PrgRedKTier1_size_le_tight {w n qep q : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).size ≤ 7758016 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hEq : spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k =
    spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k := by
    unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  dsimp only [dynHop2PrgRedKTier1]; rw [hEq]
  let R₀ := spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hI : R₀.init = prgCoinMode.embedCoin (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k) := rfl
  have hS : R₀.handle = hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k := rfl
  exact hop2Real_size_le (initB := 6000) hWin hW hk R₀
    (by rw [hI]; exact size_hop2InitBodyTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)
    (by decide)
    (by rw [hS]; exact size_hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k)
    (by change (Comp.ret _).size ≤ 20
        dsimp only [auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]; decide)

theorem dynHop2PrfRedKTier1_size_le_tight {w n qep q : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).size ≤ 7759816 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hEq : spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k =
    spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k := by
    unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  dsimp only [dynHop2PrfRedKTier1]; rw [hEq]
  let R₀ := spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hI : R₀.init = hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k := rfl
  have hS : R₀.handle = hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k := rfl
  exact hop2Real_size_le (initB := 6100) hWin hW hk R₀
    (by rw [hI]; exact size_hop2InitPrfTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)
    (by decide)
    (by rw [hS]; exact size_hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k)
    (by change (Comp.ret _).size ≤ 20
        dsimp only [auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]; decide)

theorem unqueryPtEqR_nodes_lit_bounds {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd
      rIn aIn aOut out) :
    compNodes (unqueryPtEqR (J := J) ptEqTag? R).init +
        compNodes (unqueryPtEqR (J := J) ptEqTag? R).handle +
        compNodes (unqueryPtEqR (J := J) ptEqTag? R).finish ≤
      2 * (compNodes R.init + compNodes R.handle + compNodes R.finish) ∧
    compLitW (unqueryPtEqR (J := J) ptEqTag? R).init +
        compLitW (unqueryPtEqR (J := J) ptEqTag? R).handle +
        compLitW (unqueryPtEqR (J := J) ptEqTag? R).finish =
      compLitW R.init + compLitW R.handle + compLitW R.finish := by
  have nI := compNodes_unqueryPtEqC_le (J := J) ptEqTag? R.init
  have nS := compNodes_unqueryPtEqC_le (J := J) ptEqTag? R.handle
  have nF := compNodes_unqueryPtEqC_le (J := J) ptEqTag? R.finish
  have eI := compLitW_unqueryPtEqC_eq (J := J) ptEqTag? R.init
  have eS := compLitW_unqueryPtEqC_eq (J := J) ptEqTag? R.handle
  have eF := compLitW_unqueryPtEqC_eq (J := J) ptEqTag? R.finish
  change compNodes (unqueryPtEqC (J := J) ptEqTag? R.init) +
      compNodes (unqueryPtEqC (J := J) ptEqTag? R.handle) +
      compNodes (unqueryPtEqC (J := J) ptEqTag? R.finish) ≤ _ ∧
    compLitW (unqueryPtEqC (J := J) ptEqTag? R.init) +
      compLitW (unqueryPtEqC (J := J) ptEqTag? R.handle) +
      compLitW (unqueryPtEqC (J := J) ptEqTag? R.finish) = _
  omega

private theorem nodes_lit_sum_of_phase {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} {J : Iface (atomicSig ℓ Pt) T'} {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I (SessG ℓ)
      (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Rl : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J (SessG ℓ)
      (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hN : compNodes Rl.init ≤ 32 * compNodes R.init ∧ compNodes Rl.handle ≤ 32 * compNodes R.handle ∧
      compNodes Rl.finish ≤ 32 * compNodes R.finish)
    (hL : compLitW Rl.init ≤ 3 * compLitW R.init ∧ compLitW Rl.handle ≤ 3 * compLitW R.handle ∧
      compLitW Rl.finish ≤ 3 * compLitW R.finish) :
    compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 32 * R.size ∧
    compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 12 * R.size := by
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have sI := compNodes_le_size R.init; have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish; have zI := compLitW_le_four_size R.init
  have zS := compLitW_le_four_size R.handle; have zF := compLitW_le_four_size R.finish
  omega

end Hop2Caps

/-! ## §4. Shared Clamped-`reSamp` `SessStaticOK` Engine & Hop-2 PRG/PRF Instances -/

theorem hop2Prg_desLen_rIn_le {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen
      (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) ≤ 1500 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) ≤ 1500
  have hb : adm ℓ Pt (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte, sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen, BV256, aSortDesLen]
  norm_num

theorem hop2Prf_desLen_rIn_le {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen (dynInTy BV256) ≤ 1500 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen (dynInTy BV256) ≤ 1500
  have hb : adm ℓ Pt (dynInTy BV256) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte, sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen, BV256, aSortDesLen]
  norm_num

section StaticOKEngine

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem preReSampAtomicSampCode_R16' [SampleableType Pt] (w : ℕ) (hw0 : 0 < w) :
    SampR 16 (preReSampAtomicSampCode
      (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0) :=
  ⟨fun _ => by change 1 + 2 ≤ 16; decide⟩

theorem preReSampAtomicSampCodePt_R16 [SampleableType Pt] (w : ℕ) (hw0 : 0 < w) :
    SampR 16 (preReSampAtomicSampCode
      (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      rfl w hw0) :=
  ⟨fun _ => by change 1 + 2 ≤ 16; decide⟩

theorem sessCoinBaseQueryCodeTight_R16' (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessCoinBaseQueryCodeTight]
      by_cases ho : spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · change 1 + 2 ≤ 16; decide
    · exact nomatch g₀

theorem sessBasePtPrfQueryCodeTight_R16' (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessBasePtPrfQueryCodeTight]
      by_cases ho : spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide

theorem hop2Coin_compReq_le_nodes {w : ℕ} [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? (reSampC f cm)) ≤
      16 * compNodes (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? (reSampC f cm)) := by
  dsimp only; rw [← reSampC_unqueryPtEqC_eq, compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16) (hop2ExtCode_extR16 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R16' w hw0)
      (sessCoinBaseQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16))) _

theorem hop2PtPrf_compReq_le_nodes {w : ℕ} [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      Γ t) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTagBase? (reSampC f cm)) ≤
      16 * compNodes (unqueryPtEqC (J := reSampI _ f) ptEqTagBase? (reSampC f cm)) := by
  dsimp only; rw [← reSampC_unqueryPtEqC_eq, compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16) (hop2ExtCode_extR16 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCodePt_R16 w hw0)
      (sessBasePtPrfQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16))) _

theorem spkSess_reSampClamp_sessStaticOK_of {w n q : ℕ}
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w) {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (Rp : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI J f) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hU : RedQueriesIn (I := reSampI J f) (fun g => U g = true) Rp)
    (hEW : w ≤ 2 ^ 192 + 2 ^ 37 → ExtWOp (2 ^ 192 + 2 ^ 37) (sessSpqrOpWK ℓ Pt) E)
    (hEL : ExtL 4225 E)
    (hECW : ExtWC (2 ^ 192 + 2 ^ 37)
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode)))
    (hECL : ExtLC 4225
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode)))
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hOps : CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rp.init ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rp.handle ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rp.finish)
    (hNodes : compNodes Rp.init + compNodes Rp.handle + compNodes Rp.finish ≤ 496628224)
    (hLit : compLitW Rp.init + compLitW Rp.handle + compLitW Rp.finish ≤ 93117792)
    (hReqI : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rp.init ≤
      16 * compNodes Rp.init)
    (hReqS : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rp.handle ≤
      16 * compNodes Rp.handle)
    (hReqF : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rp.finish ≤
      16 * compNodes Rp.finish) :
    SessStaticOK (compileRedB 35 w E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rp
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rp
        (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
        spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
        (spkSessXF ℓ q n))) := by
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have cI := (compileComp_reSampAsm_clamp_eq w f U sc qc concreteCompMapCfmCode E Rp.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f U sc qc concreteCompMapCfmCode E Rp.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f U sc qc concreteCompMapCfmCode E Rp.finish hU.finish).1
  have kI := compLen_le_nodes E _ (by decide) hEL hECL Rp.init
  have kS := compLen_le_nodes E _ (by decide) hEL hECL Rp.handle
  have kF := compLen_le_nodes E _ (by decide) hEL hECL Rp.finish
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rp hrIn
    (by rw [cI]; omega) (by rw [cS]; omega) (by rw [cF]; omega)
  rw [compileRedB_reSampAsm_clamp_eq 35 w f U sc qc concreteCompMapCfmCode E Rp _ hU]
  refine compileRedB_sessStaticOK_of (C := 4225) (cP := 1600) (D := 2) (Qr := 16)
    (Nn := 496628224) (Lw := 93117792) (Wop := 155922) (opW := sessSpqrOpWK ℓ Pt)
    E _ Rp _ (by omega) (by omega) hwN (by decide) (hEW hwN) hECW hEL hECL
    hpc ⟨le_refl _, le_refl _, le_refl _⟩ ?_ hOps hNodes hLit (by omega) (by omega)
    (by norm_num) (by norm_num)
  exact ⟨by rw [← compReq_reSampAsm_clamp_eq]; exact hReqI,
    by rw [← compReq_reSampAsm_clamp_eq]; exact hReqS,
    by rw [← compReq_reSampAsm_clamp_eq]; exact hReqF⟩

private theorem clamp_extWLC_core {w : ℕ} [SampleableType Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (hsmp : (reSampI J f).smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0))
    (hRe : reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) =
      asmExtCodeC (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR
          (I := reSampI J f) w hw0 hsmp)
        (Computational.Proofs.WordRAM.Session.Fig8ExtCode.reSampQC f (clampQueryCode U qc))
        concreteCompMapCfmCode)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode U qc))
    (hQL : QueryL 4225 (clampQueryCode U qc)) :
    ExtWC (2 ^ 192 + 2 ^ 37) (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
      (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode)) ∧
    ExtLC 4225 (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
      (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode)) := by
  have hw64 : 64 ≤ w := hWin.1
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  rw [hRe]
  exact ⟨asmExtWC _ _ _ (by omega) (atomicSampCodeR_W (hI := hsmp) hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega)),
    asmExtLC _ _ _ (by decide) (atomicSampCodeR_L (hI := hsmp) (by omega) (by decide))
      ⟨hQL.len_le⟩ (concreteCompMapCfmCode_L (by decide))⟩

theorem sessCoinBase_clamp_extWLC {w : ℕ} [SampleableType Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let sc := preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      rfl w hw0
    let qc := clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    ExtWC (2 ^ 192 + 2 ^ 37) (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
      (asmExtCodeC sc qc concreteCompMapCfmCode)) ∧
    ExtLC 4225 (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
      (asmExtCodeC sc qc concreteCompMapCfmCode)) :=
  clamp_extWLC_core hWin hw0 _ coinSmallTag _ _ rfl (reSampEC_sessCoinBase_eq w hw0 _) hQW hQL

theorem sessBasePtPrf_clamp_extWLC {w : ℕ} [SampleableType Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let sc := preReSampAtomicSampCode
      (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      rfl w hw0
    let qc := clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    ExtWC (2 ^ 192 + 2 ^ 37) (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
      (asmExtCodeC sc qc concreteCompMapCfmCode)) ∧
    ExtLC 4225 (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
      (asmExtCodeC sc qc concreteCompMapCfmCode)) :=
  clamp_extWLC_core hWin hw0 _ ptSmallTag _ _ rfl (reSampEC_sessBase_eq w hw0 _) hQW hQL

theorem liftSessCoinBase_nodes_lit_bounds {w : ℕ} [SampleableType Pt] (hw0 : 0 < w)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let Rl := reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 32 * R.size ∧
    compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 12 * R.size :=
  nodes_lit_sum_of_phase R _
    ⟨compNodes_liftSessCoinBase_init_le _ R, compNodes_liftSessCoinBase_handle_le _ R,
      compNodes_liftSessCoinBase_finish_le _ R⟩
    ⟨compLitW_liftSessCoinBase_init_le _ R, compLitW_liftSessCoinBase_handle_le _ R,
      compLitW_liftSessCoinBase_finish_le _ R⟩

theorem liftSessBasePt_nodes_lit_bounds {w : ℕ} [SampleableType Pt] (hw0 : 0 < w)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    let Rl := reSampR
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
      (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)
    compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 32 * R.size ∧
    compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 12 * R.size :=
  nodes_lit_sum_of_phase R _ (compNodes_liftSessBasePt_le _ R) (compLitW_liftSessBasePt_le _ R)

private theorem hop2_sessStaticOK_core {w n q : ℕ}
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w) {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (ptEqTag? : (g : (reSampI J f).Tag) →
      Option (PtEqTagWit ((reSampI J f).dom g) ((reSampI J f).cod g)))
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (Rl : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI J f) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hU : RedQueriesIn (I := reSampI J f) (fun g => U g = true) (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl))
    (hWLC : ExtWC (2 ^ 192 + 2 ^ 37) (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode)) ∧
      ExtLC 4225 (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode)))
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hOpsL : RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rl)
    (hNL : compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 248314112 ∧
      compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 93117792)
    (hReqI : compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
        (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode))
        (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl).init ≤
      16 * compNodes (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl).init)
    (hReqS : compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
        (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode))
        (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl).handle ≤
      16 * compNodes (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl).handle)
    (hReqF : compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
        (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode))
        (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl).finish ≤
      16 * compNodes (unqueryPtEqR (J := reSampI J f) ptEqTag? Rl).finish) :
    let Ruq := unqueryPtEqR (J := reSampI J f) ptEqTag? Rl
    SessStaticOK (compileRedB 35 w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
      (nativeRC (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
        (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
        (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
        spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
        (spkSessXF ℓ q n))) := by
  have hPtW : sessSpqrOpWK ℓ Pt (oPtEq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)) ≤ 155922 := Nat.zero_le _
  obtain ⟨hUN, hUL⟩ := unqueryPtEqR_nodes_lit_bounds (J := reSampI J f) ptEqTag? Rl
  exact spkSess_reSampClamp_sessStaticOK_of hWin hn hℓ hPt hw0 f U sc qc
    (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) _ hU
    (fun hwN' => hop2ExtCode_extWOp_K hWin.1 hwN') (hop2ExtCode_extL hWin.1 le_rfl)
    hWLC.1 hWLC.2 hrIn
    ⟨compOps_unqueryPtEqC (J := reSampI J f) ptEqTag? hPtW hOpsL.1,
      compOps_unqueryPtEqC (J := reSampI J f) ptEqTag? hPtW hOpsL.2.1,
      compOps_unqueryPtEqC (J := reSampI J f) ptEqTag? hPtW hOpsL.2.2⟩
    (by omega) (by omega) hReqI hReqS hReqF

private theorem hop2Coin_sessStaticOK_of {w n q : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w) {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500) :
    SessStaticOK (compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
  obtain ⟨hLN, hLL⟩ := liftSessCoinBase_nodes_lit_bounds hw0 R
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have := hWin.2; omega
  have hWLC := sessCoinBase_clamp_extWLC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hWin hw0
    (sessCoinBaseQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt) (N := 2 ^ 192 + 2 ^ 37)
      hw0 hwN (by omega) (by omega) (by omega) (by omega))
    (sessCoinBaseQueryCodeTight_clamp_queryL hw0 le_rfl)
  rw [compileSessCoinBase_hop2_eq hw0 R]
  exact hop2_sessStaticOK_core hWin hn hℓ hPt hw0 f coinSmallTag
    (preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) ptEqTagCoin? Rl
    (hop2Coin_redQueriesIn_small f ptEqTagCoin? hRO) hWLC hrIn
    (reSamp_liftSessCoinBaseRed_opWK hℓ f hRO) ⟨by dsimp only [Rl, f] at hLN ⊢; omega, by dsimp only [Rl, f] at hLL ⊢; omega⟩
    (hop2Coin_compReq_le_nodes hWin.1 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).init)
    (hop2Coin_compReq_le_nodes hWin.1 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).handle)
    (hop2Coin_compReq_le_nodes hWin.1 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).finish)

private theorem hop2PtPrf_sessStaticOK_of {w n q : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w) {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7759816)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500) :
    SessStaticOK (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let Rb := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  let Rl := reSampR f Rb
  obtain ⟨hLN, hLL⟩ := liftSessBasePt_nodes_lit_bounds hw0 R
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have := hWin.2; omega
  have hWLC := sessBasePtPrf_clamp_extWLC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hWin hw0
    (sessBasePtPrfQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt) (N := 2 ^ 192 + 2 ^ 37)
      hw0 hwN (by omega) (by omega) (by omega) (by omega))
    (sessBasePtPrfQueryCodeTight_clamp_queryL_4225 hw0)
  have hU0 := reSamp_liftSessBaseRedPt_queriesIn_small f hRO
  rw [compileSessBaseAdv_hop2_eq hw0 R]
  exact hop2_sessStaticOK_core hWin hn hℓ hPt hw0 f ptSmallTag
    (preReSampAtomicSampCode
      (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      rfl w hw0)
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) ptEqTagBase? Rl
    ⟨queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.init,
      queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.handle,
      queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.finish⟩
    hWLC hrIn (reSamp_liftSessBaseRedPt_opWK hℓ f hRO)
    ⟨by dsimp only [Rl, Rb, f] at hLN ⊢; omega, by dsimp only [Rl, Rb, f] at hLL ⊢; omega⟩
    (hop2PtPrf_compReq_le_nodes hWin.1 hw0 Rb.init)
    (hop2PtPrf_compReq_le_nodes hWin.1 hw0 Rb.handle)
    (hop2PtPrf_compReq_le_nodes hWin.1 hw0 Rb.finish)

/-- **`SessStaticOK` for the Hop-2 PRG coin reduction** (`j < spkSwapHybridCount`). -/
theorem hop2PrgK_sessStaticOK {w n qep q j : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    SessStaticOK (compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)) :=
  hop2Coin_sessStaticOK_of hWin
    ((wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2))
    hℓ hPt hw0 _ (hop2Prg_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrgRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prg_desLen_rIn_le hw0)

/-- **`SessStaticOK` for the Hop-2 PtPrf reduction** (`j < spkSwapHybridCount`). -/
theorem hop2PrfK_sessStaticOK {w n qep q j : ℕ} [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    SessStaticOK (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)) :=
  hop2PtPrf_sessStaticOK_of hWin
    ((wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2))
    hℓ hPt hw0 _ (hop2Prf_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrfRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prf_desLen_rIn_le hw0)

end StaticOKEngine

end Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK
